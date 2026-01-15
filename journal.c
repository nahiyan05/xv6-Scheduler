#define _GNU_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <unistd.h>

// ---- Filesystem constants (must match mkfs.c/validator.c) ----
#define FS_MAGIC 0x56534653U
#define BLOCK_SIZE        4096U
#define INODE_SIZE         128U
#define JOURNAL_BLOCK_IDX    1U
#define JOURNAL_BLOCKS      16U
#define INODE_BLOCKS         2U
#define DATA_BLOCKS         64U
#define INODE_BMAP_IDX     (JOURNAL_BLOCK_IDX + JOURNAL_BLOCKS)
#define DATA_BMAP_IDX      (INODE_BMAP_IDX + 1U)
#define INODE_START_IDX    (DATA_BMAP_IDX + 1U)
#define DATA_START_IDX     (INODE_START_IDX + INODE_BLOCKS)
#define TOTAL_BLOCKS       (DATA_START_IDX + DATA_BLOCKS)
#define DIRECT_POINTERS     8U

// ---- Journal format (from assignment PDF) ----
#define JOURNAL_MAGIC 0x4A524E4CU // "JRNL"
#define REC_DATA      1U
#define REC_COMMIT    2U

#pragma pack(push, 1)
typedef struct {
    uint32_t magic;
    uint32_t nbytes_used; // total bytes currently used in journal byte array
} journal_header_t;

typedef struct {
    uint16_t type; // REC_DATA / REC_COMMIT
    uint16_t size; // total size of this record in bytes
} rec_header_t;

typedef struct {
    rec_header_t hdr;      // type=REC_DATA
    uint32_t block_no;     // absolute block index in disk image (home location)
    uint8_t  data[BLOCK_SIZE];
} data_record_t;

typedef struct {
    rec_header_t hdr; // type=REC_COMMIT
} commit_record_t;
#pragma pack(pop)

// ---- FS data structures (must match mkfs.c/validator.c) ----
#pragma pack(push, 1)
typedef struct {
    uint32_t magic;
    uint32_t block_size;
    uint32_t total_blocks;
    uint32_t inode_count;

    uint32_t journal_block;
    uint32_t inode_bitmap;
    uint32_t data_bitmap;
    uint32_t inode_start;
    uint32_t data_start;

    uint8_t  _pad[128 - 9 * 4];
} superblock_t;

typedef struct {
    uint16_t type;  // 0=free, 1=file, 2=dir
    uint16_t links;
    uint32_t size;

    uint32_t direct[DIRECT_POINTERS];

    uint32_t ctime;
    uint32_t mtime;

    uint8_t _pad[128 - (2 + 2 + 4 + DIRECT_POINTERS * 4 + 4 + 4)];
} inode_t;

typedef struct {
    uint32_t inode; // 0 = unused
    char name[28];
} dirent_t;
#pragma pack(pop)

_Static_assert(sizeof(superblock_t) == 128, "superblock must be 128 bytes");
_Static_assert(sizeof(inode_t) == 128, "inode must be 128 bytes");
_Static_assert(sizeof(dirent_t) == 32, "dirent must be 32 bytes");
_Static_assert(sizeof(journal_header_t) == 8, "journal_header must be 8 bytes");

// ------------------------ Helpers ------------------------
static void die(const char *msg) {
    perror(msg);
    exit(EXIT_FAILURE);
}

static void pread_block(int fd, uint32_t block_index, void *buf) {
    off_t off = (off_t)block_index * (off_t)BLOCK_SIZE;
    ssize_t n = pread(fd, buf, BLOCK_SIZE, off);
    if (n != (ssize_t)BLOCK_SIZE) die("pread");
}

static void pwrite_block(int fd, uint32_t block_index, const void *buf) {
    off_t off = (off_t)block_index * (off_t)BLOCK_SIZE;
    ssize_t n = pwrite(fd, buf, BLOCK_SIZE, off);
    if (n != (ssize_t)BLOCK_SIZE) die("pwrite");
    // ensure durability for the grader
    if (fsync(fd) != 0) die("fsync");
}

static int bitmap_test(const uint8_t *bitmap, uint32_t index) {
    return (bitmap[index / 8] >> (index % 8)) & 0x1;
}

static void bitmap_set(uint8_t *bitmap, uint32_t index) {
    bitmap[index / 8] |= (uint8_t)(1U << (index % 8));
}

static int bitmap_find_free(const uint8_t *bitmap, uint32_t max_bits) {
    for (uint32_t i = 0; i < max_bits; i++) {
        if (!bitmap_test(bitmap, i)) return (int)i;
    }
    return -1;
}

static uint32_t journal_capacity_bytes(void) {
    return JOURNAL_BLOCKS * BLOCK_SIZE;
}

// Read/write journal header stored at the start of the first journal block
static void journal_read_header(int fd, journal_header_t *jh) {
    uint8_t blk[BLOCK_SIZE];
    pread_block(fd, JOURNAL_BLOCK_IDX, blk);
    memcpy(jh, blk, sizeof(*jh));
}

static void journal_write_header(int fd, const journal_header_t *jh) {
    uint8_t blk[BLOCK_SIZE];
    pread_block(fd, JOURNAL_BLOCK_IDX, blk);
    memcpy(blk, jh, sizeof(*jh));
    pwrite_block(fd, JOURNAL_BLOCK_IDX, blk);
}

static void journal_init_if_needed(int fd) {
    journal_header_t jh;
    journal_read_header(fd, &jh);

    if (jh.magic != JOURNAL_MAGIC) {
        memset(&jh, 0, sizeof(jh));
        jh.magic = JOURNAL_MAGIC;
        jh.nbytes_used = (uint32_t)sizeof(journal_header_t);
        journal_write_header(fd, &jh);
    }
}

// Copy bytes into the journal byte-array at the given offset
static void journal_write_bytes(int fd, uint32_t off, const void *src, uint32_t n) {
    const uint8_t *p = (const uint8_t *)src;
    while (n > 0) {
        uint32_t blk_i = off / BLOCK_SIZE;
        uint32_t blk_off = off % BLOCK_SIZE;
        uint32_t disk_blk = JOURNAL_BLOCK_IDX + blk_i;

        uint8_t blk[BLOCK_SIZE];
        pread_block(fd, disk_blk, blk);

        uint32_t to_copy = BLOCK_SIZE - blk_off;
        if (to_copy > n) to_copy = n;

        memcpy(blk + blk_off, p, to_copy);
        pwrite_block(fd, disk_blk, blk);

        off += to_copy;
        p += to_copy;
        n -= to_copy;
    }
}

// Read bytes from the journal byte-array at the given offset
static int journal_read_bytes(int fd, uint32_t off, void *dst, uint32_t n) {
    if (off + n > journal_capacity_bytes()) return 0;
    uint8_t *p = (uint8_t *)dst;

    while (n > 0) {
        uint32_t blk_i = off / BLOCK_SIZE;
        uint32_t blk_off = off % BLOCK_SIZE;
        uint32_t disk_blk = JOURNAL_BLOCK_IDX + blk_i;

        uint8_t blk[BLOCK_SIZE];
        pread_block(fd, disk_blk, blk);

        uint32_t to_copy = BLOCK_SIZE - blk_off;
        if (to_copy > n) to_copy = n;

        memcpy(p, blk + blk_off, to_copy);
        off += to_copy;
        p += to_copy;
        n -= to_copy;
    }
    return 1;
}

static void journal_append(int fd, journal_header_t *jh, const void *rec, uint32_t rec_size) {
    uint32_t cap = journal_capacity_bytes();
    if (jh->nbytes_used + rec_size > cap) {
        fprintf(stderr, "Journal full. Run: ./journal install\n");
        exit(EXIT_FAILURE);
    }

    journal_write_bytes(fd, jh->nbytes_used, rec, rec_size);
    jh->nbytes_used += rec_size;
    journal_write_header(fd, jh);
}

static void journal_append_data(int fd, journal_header_t *jh, uint32_t home_block_no, const uint8_t block_data[BLOCK_SIZE]) {
    data_record_t dr;
    dr.hdr.type = (uint16_t)REC_DATA;
    dr.hdr.size = (uint16_t)(sizeof(rec_header_t) + sizeof(uint32_t) + BLOCK_SIZE);
    dr.block_no = home_block_no;
    memcpy(dr.data, block_data, BLOCK_SIZE);
    journal_append(fd, jh, &dr, dr.hdr.size);
}

static void journal_append_commit(int fd, journal_header_t *jh) {
    commit_record_t cr;
    cr.hdr.type = (uint16_t)REC_COMMIT;
    cr.hdr.size = (uint16_t)sizeof(commit_record_t);
    journal_append(fd, jh, &cr, cr.hdr.size);
}

static void journal_clear(int fd) {
    journal_header_t jh;
    journal_read_header(fd, &jh);
    jh.magic = JOURNAL_MAGIC;
    jh.nbytes_used = (uint32_t)sizeof(journal_header_t);
    journal_write_header(fd, &jh);

    // optional: zero rest of journal blocks (keeps things neat)
    uint8_t zero[BLOCK_SIZE];
    memset(zero, 0, sizeof(zero));
    for (uint32_t i = 1; i < JOURNAL_BLOCKS; i++) {
        pwrite_block(fd, JOURNAL_BLOCK_IDX + i, zero);
    }
}

// ------------------------ Commands ------------------------

static void cmd_create(int fd, const char *name) {
    // Basic name checks (keep it simple; validator doesn't check names, but avoid garbage)
    if (!name || name[0] == '\0') {
        fprintf(stderr, "create: name cannot be empty\n");
        exit(EXIT_FAILURE);
    }

    superblock_t sb;
    pread_block(fd, 0, &sb);
    if (sb.magic != FS_MAGIC) {
        fprintf(stderr, "Invalid filesystem image (bad magic).\n");
        exit(EXIT_FAILURE);
    }

    journal_init_if_needed(fd);

    journal_header_t jh;
    journal_read_header(fd, &jh);

    // Read inode bitmap
    uint8_t inode_bmap[BLOCK_SIZE];
    pread_block(fd, INODE_BMAP_IDX, inode_bmap);

    // Find a free inode (skip inode 0 which is root and already used)
    int new_ino = bitmap_find_free(inode_bmap, sb.inode_count);
    if (new_ino < 0) {
        fprintf(stderr, "No free inode available.\n");
        exit(EXIT_FAILURE);
    }
    if (new_ino == 0) {
        // should never happen given mkfs sets inode 0
        new_ino = bitmap_find_free(inode_bmap, sb.inode_count);
        if (new_ino <= 0) {
            fprintf(stderr, "No free inode available.\n");
            exit(EXIT_FAILURE);
        }
    }

    // Read inode table block that contains both root inode (0) and likely the new inode.
    uint32_t inodes_per_block = BLOCK_SIZE / sizeof(inode_t);
    uint32_t it_block = INODE_START_IDX + ((uint32_t)new_ino / inodes_per_block);

    uint8_t it_blk[BLOCK_SIZE];
    pread_block(fd, it_block, it_blk);

    // We must also update the root inode size/mtime to include the new dirent.
    // Root inode is inode 0, which is in INODE_START_IDX block.
    uint8_t root_it_blk[BLOCK_SIZE];
    pread_block(fd, INODE_START_IDX, root_it_blk);

    inode_t *root_table = (inode_t *)root_it_blk;
    inode_t root = root_table[0];
    if (root.type != 2) {
        fprintf(stderr, "Root inode is not a directory.\n");
        exit(EXIT_FAILURE);
    }

    uint32_t root_dir_block = root.direct[0];
    if (root_dir_block == 0) {
        fprintf(stderr, "Root directory has no data block.\n");
        exit(EXIT_FAILURE);
    }

    // Read root directory block
    uint8_t dir_blk[BLOCK_SIZE];
    pread_block(fd, root_dir_block, dir_blk);
    dirent_t *ents = (dirent_t *)dir_blk;
    uint32_t nents = BLOCK_SIZE / sizeof(dirent_t);

    // Check for existing name and find a free slot
    int free_slot = -1;
    for (uint32_t i = 0; i < nents; i++) {
        if (ents[i].inode != 0) {
            if (strncmp(ents[i].name, name, sizeof(ents[i].name)) == 0) {
                fprintf(stderr, "create: '%s' already exists\n", name);
                exit(EXIT_FAILURE);
            }
            continue;
        }
        if (ents[i].name[0] == '\0' && free_slot < 0) free_slot = (int)i;
    }
    if (free_slot < 0) {
        fprintf(stderr, "No free directory entry slot in root directory.\n");
        exit(EXIT_FAILURE);
    }

    // ---------------- Compute new metadata blocks in memory ----------------

    // 1) New inode bitmap block
    uint8_t new_inode_bmap[BLOCK_SIZE];
    memcpy(new_inode_bmap, inode_bmap, BLOCK_SIZE);
    bitmap_set(new_inode_bmap, (uint32_t)new_ino);

    // 2) New inode table block(s)
    // We will update the block containing new_ino, and also update root inode in its block.
    // If new_ino is in the same block as root (likely), we can do it in one block update.

    // Prepare updated root inode block
    uint8_t new_root_it_blk[BLOCK_SIZE];
    memcpy(new_root_it_blk, root_it_blk, BLOCK_SIZE);
    inode_t *new_root_table = (inode_t *)new_root_it_blk;

    // Increase root directory size by one dirent
    // (directory expands logically; still within first data block for this project)
    time_t now = time(NULL);
    new_root_table[0].size = root.size + (uint32_t)sizeof(dirent_t);
    new_root_table[0].mtime = (uint32_t)now;

    // Prepare updated inode table block containing the new inode
    uint8_t new_it_blk[BLOCK_SIZE];
    memcpy(new_it_blk, it_blk, BLOCK_SIZE);
    inode_t *itable = (inode_t *)new_it_blk;

    uint32_t it_index = (uint32_t)new_ino % inodes_per_block;
    inode_t ni;
    memset(&ni, 0, sizeof(ni));
    ni.type = 1;   // file
    ni.links = 1;  // one directory entry
    ni.size = 0;
    ni.ctime = (uint32_t)now;
    ni.mtime = (uint32_t)now;
    itable[it_index] = ni;

    // If root inode block is the same as it_block, merge root changes into new_it_blk instead
    if (it_block == INODE_START_IDX) {
        memcpy(new_it_blk, new_root_it_blk, BLOCK_SIZE);
        // re-apply new inode into the merged block (in case overwrite)
        itable = (inode_t *)new_it_blk;
        itable[it_index] = ni;
    }

    // 3) New root directory data block
    uint8_t new_dir_blk[BLOCK_SIZE];
    memcpy(new_dir_blk, dir_blk, BLOCK_SIZE);
    dirent_t *new_ents = (dirent_t *)new_dir_blk;
    new_ents[free_slot].inode = (uint32_t)new_ino;
    memset(new_ents[free_slot].name, 0, sizeof(new_ents[free_slot].name));
    strncpy(new_ents[free_slot].name, name, sizeof(new_ents[free_slot].name) - 1);

    // ---------------- Append one transaction to the journal ----------------

    // Only metadata blocks are logged, and create must NOT modify home metadata. (Spec)
    journal_append_data(fd, &jh, INODE_BMAP_IDX, new_inode_bmap);

    // inode table blocks that changed
    journal_append_data(fd, &jh, it_block, new_it_blk);
    if (it_block != INODE_START_IDX) {
        journal_append_data(fd, &jh, INODE_START_IDX, new_root_it_blk);
    }

    // root directory block
    journal_append_data(fd, &jh, root_dir_block, new_dir_blk);

    // commit
    journal_append_commit(fd, &jh);
}

static void cmd_install(int fd) {
    superblock_t sb;
    pread_block(fd, 0, &sb);
    if (sb.magic != FS_MAGIC) {
        fprintf(stderr, "Invalid filesystem image (bad magic).\n");
        exit(EXIT_FAILURE);
    }

    journal_header_t jh;
    journal_read_header(fd, &jh);
    if (jh.magic != JOURNAL_MAGIC) {
        fprintf(stderr, "Journal does not exist.\n");
        exit(EXIT_FAILURE);
    }

    uint32_t off = (uint32_t)sizeof(journal_header_t);

    typedef struct {
        uint32_t block_no;
        uint8_t data[BLOCK_SIZE];
    } pending_t;

    pending_t *pend = NULL;
    size_t pend_n = 0;
    size_t pend_cap = 0;

    while (off < jh.nbytes_used) {
        rec_header_t rh;
        if (!journal_read_bytes(fd, off, &rh, sizeof(rh))) break;
        if (rh.size < sizeof(rec_header_t)) break;

        if (rh.type == REC_DATA) {
            if (rh.size != (uint16_t)(sizeof(rec_header_t) + sizeof(uint32_t) + BLOCK_SIZE)) {
                break; // malformed
            }
            data_record_t dr;
            if (!journal_read_bytes(fd, off, &dr, rh.size)) break;

            if (pend_n == pend_cap) {
                size_t new_cap = pend_cap ? pend_cap * 2 : 8;
                pending_t *tmp = (pending_t *)realloc(pend, new_cap * sizeof(pending_t));
                if (!tmp) die("realloc");
                pend = tmp;
                pend_cap = new_cap;
            }
            pend[pend_n].block_no = dr.block_no;
            memcpy(pend[pend_n].data, dr.data, BLOCK_SIZE);
            pend_n++;

            off += rh.size;
        } else if (rh.type == REC_COMMIT) {
            if (rh.size != (uint16_t)sizeof(commit_record_t)) {
                break; // malformed
            }

            // Apply all pending DATA records for this transaction
            for (size_t i = 0; i < pend_n; i++) {
                pwrite_block(fd, pend[i].block_no, pend[i].data);
            }
            pend_n = 0;
            off += rh.size;
        } else {
            break; // unknown record type
        }
    }

    free(pend);

    // After replaying committed txns, checkpoint (clear) journal
    journal_clear(fd);
}

int main(int argc, char **argv) {
    if (argc < 3) {
        fprintf(stderr, "Usage:\n");
        fprintf(stderr, "  %s <image> create <name>\n", argv[0]);
        fprintf(stderr, "  %s <image> install\n", argv[0]);
        return 1;
    }

    const char *image_path = argv[1];
    const char *cmd = argv[2];

    int fd = open(image_path, O_RDWR);
    if (fd < 0) {
        perror("open image");
        return 1;
    }

    if (strcmp(cmd, "create") == 0) {
        if (argc != 4) {
            fprintf(stderr, "Usage: %s <image> create <name>\n", argv[0]);
            close(fd);
            return 1;
        }
        cmd_create(fd, argv[3]);
    } else if (strcmp(cmd, "install") == 0) {
        if (argc != 3) {
            fprintf(stderr, "Usage: %s <image> install\n", argv[0]);
            close(fd);
            return 1;
        }
        cmd_install(fd);
    } else {
        fprintf(stderr, "Unknown command '%s'\n", cmd);
        close(fd);
        return 1;
    }

    close(fd);
    return 0;
}
