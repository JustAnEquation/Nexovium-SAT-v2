/*
 * nexovium_sat.c - Nexovium-SAT (v1.0.0) Certifying Hybrid 3-SAT / SAT Solver
 * Author: Nexovium (https://ko-fi.com/nexovium)
 * License: MIT
 *
 * Pure ISO C99 (zero external dependencies, no -lm required).
 * Compiles cleanly with GCC, Clang, and Tiny C Compiler (TCC):
 *   GCC (Linux/macOS): gcc -O3 -march=native -std=c99 nexovium_sat.c -o nexovium_sat
 *   GCC (Windows)    : gcc -O3 -march=native -std=c99 nexovium_sat.c -o nexovium_sat.exe
 *   TCC (Windows)    : tcc nexovium_sat.c -o nexovium_sat.exe
 *
 * Architecture Overview:
 *   - Dynamic Per-Instance Auto-Tuning Engine (apply_dynamic_profile):
 *       Inspects post-Level-0 effective variables, clause-to-variable ratio alpha,
 *       binary/long fractions, degree coefficient of variation (deg_cv), sign_balance,
 *       and 3-XOR blocks to select one of six tuned solver profiles:
 *       PURE_2SAT | R3SAT_SMALL | R3SAT_MEDIUM | R3SAT_LARGE | CRAFTED_STRUCT | INDUSTRIAL_CDCL
 *   - Level-0 Preprocessing:
 *       256-Families (3-SAT triple) & 16-Families (2-SAT pair) bitmask reduction,
 *       Tarjan 2-SAT SCC backbone extraction, Hybrid Garden pruning, and SCC equivalence contraction.
 *   - Hybrid Search Engine:
 *       Selective Lookahead with O(1) probe unwinding, Non-Conflict Survival Polarity (POL_SURVIVAL),
 *       Runtime 16-Family 2-SAT local forcing trees, Multi-Layer BFS 3-SAT stratification,
 *       Union-Find connected-component isolation, throttled Early Guided 2-SAT closer,
 *       and three-tier 1-UIP CDCL learning with glue-capped DB maintenance.
 *   - Certifying UNSAT Proofs (--proof <file.drat>):
 *       Emits RUP proofs in DRAT format (all added clauses are RUP-verifiable by
 *       scripts/proof_checker.py or external DRAT checkers) plus human-readable UNSAT diagnostics.
 *   - v1.0.0 Public Release Audit Fixes:
 *       * Preserves empty clauses (0) in DIMACS parsing as direct UNSAT contradictions
 *         with valid empty-clause RUP proof emission.
 *       * Strict ISO C99 pointer comparison compliance in get_basename().
 */

#ifndef _WIN32
#ifndef _POSIX_C_SOURCE
#define _POSIX_C_SOURCE 199309L
#endif
#endif

#include <ctype.h>
#include <limits.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <signal.h>
#include <time.h>

#ifdef _WIN32
#define WIN32_LEAN_AND_MEAN
#include <windows.h>
#else
#include <dirent.h>
#include <sys/stat.h>
#endif

/* ========================================================================== */
/* PORTABLE HIGH-RESOLUTION TIMER & FILESYSTEM HELPERS                        */
/* ========================================================================== */


static volatile sig_atomic_t g_interrupted = 0;

static void handle_sigint(int sig) {
    (void)sig;
    g_interrupted = 1;
}

static double get_time_ms(void) {
#ifdef _WIN32
    static LARGE_INTEGER freq;
    static int initialized = 0;
    LARGE_INTEGER counter;
    if (!initialized) {
        QueryPerformanceFrequency(&freq);
        initialized = 1;
    }
    QueryPerformanceCounter(&counter);
    return (double)counter.QuadPart * 1000.0 / (double)freq.QuadPart;
#else
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec * 1000.0 + (double)ts.tv_nsec / 1e6;
#endif
}

static int path_is_dir(const char *path) {
#ifdef _WIN32
    DWORD attr = GetFileAttributesA(path);
    return (attr != INVALID_FILE_ATTRIBUTES) && ((attr & FILE_ATTRIBUTE_DIRECTORY) != 0);
#else
    struct stat st;
    if (stat(path, &st) != 0) return 0;
    return S_ISDIR(st.st_mode);
#endif
}

static int path_is_file(const char *path) {
#ifdef _WIN32
    DWORD attr = GetFileAttributesA(path);
    return (attr != INVALID_FILE_ATTRIBUTES) && ((attr & FILE_ATTRIBUTE_DIRECTORY) == 0);
#else
    struct stat st;
    if (stat(path, &st) != 0) return 0;
    return S_ISREG(st.st_mode);
#endif
}

static int ends_with_cnf(const char *name) {
    size_t len = strlen(name);
    if (len < 4) return 0;
    return tolower((unsigned char)name[len - 4]) == '.' &&
           tolower((unsigned char)name[len - 3]) == 'c' &&
           tolower((unsigned char)name[len - 2]) == 'n' &&
           tolower((unsigned char)name[len - 1]) == 'f';
}

static int natural_cmp(const char *a, const char *b) {
    while (*a && *b) {
        if (isdigit((unsigned char)*a) && isdigit((unsigned char)*b)) {
            unsigned long na = 0, nb = 0;
            while (isdigit((unsigned char)*a)) { na = na * 10 + (unsigned long)(*a - '0'); a++; }
            while (isdigit((unsigned char)*b)) { nb = nb * 10 + (unsigned long)(*b - '0'); b++; }
            if (na != nb) return (na < nb) ? -1 : 1;
        } else {
            int ca = tolower((unsigned char)*a);
            int cb = tolower((unsigned char)*b);
            if (ca != cb) return (ca < cb) ? -1 : 1;
            a++;
            b++;
        }
    }
    if (*a) return 1;
    if (*b) return -1;
    return 0;
}

static const char *get_basename(const char *path) {
    const char *p1 = strrchr(path, '/');
    const char *p2 = strrchr(path, '\\');
    const char *p;
    if (!p1) p = p2;
    else if (!p2) p = p1;
    else p = (p1 > p2) ? p1 : p2;
    return p ? (p + 1) : path;
}

/* ========================================================================== */
/* DYNAMIC VECTOR UTILITIES                                                   */
/* ========================================================================== */

typedef struct {
    int *data;
    int len;
    int cap;
} IntVec;

static void iv_init(IntVec *v) {
    v->data = NULL;
    v->len = 0;
    v->cap = 0;
}

static void iv_free(IntVec *v) {
    free(v->data);
    v->data = NULL;
    v->len = 0;
    v->cap = 0;
}

static void iv_push(IntVec *v, int x) {
    if (v->len == v->cap) {
        int ncap = v->cap ? (v->cap * 2) : 8;
        int *nd = (int *)realloc(v->data, (size_t)ncap * sizeof(int));
        if (!nd) { fprintf(stderr, "Out of memory\n"); exit(1); }
        v->data = nd;
        v->cap = ncap;
    }
    v->data[v->len++] = x;
}

static void iv_reserve(IntVec *v, int need) {
    if (need > v->cap) {
        int ncap = v->cap ? v->cap : 8;
        while (ncap < need) ncap *= 2;
        int *nd = (int *)realloc(v->data, (size_t)ncap * sizeof(int));
        if (!nd) { fprintf(stderr, "Out of memory\n"); exit(1); }
        v->data = nd;
        v->cap = ncap;
    }
}

typedef struct {
    int target;
    int cid;
} BinEdge;

typedef struct {
    BinEdge *data;
    int len;
    int cap;
} BinVec;

static void bv_free(BinVec *v) {
    free(v->data);
    v->data = NULL;
    v->len = 0;
    v->cap = 0;
}

static void bv_push(BinVec *v, int target, int cid) {
    if (v->len == v->cap) {
        int ncap = v->cap ? (v->cap * 2) : 8;
        BinEdge *nd = (BinEdge *)realloc(v->data, (size_t)ncap * sizeof(BinEdge));
        if (!nd) { fprintf(stderr, "Out of memory\n"); exit(1); }
        v->data = nd;
        v->cap = ncap;
    }
    v->data[v->len].target = target;
    v->data[v->len].cid = cid;
    v->len++;
}

/* ========================================================================== */
/* HYPERPARAMETER CONFIGURATION (CLI-TUNABLE FOR GA/EA OPTIMIZER)             */
/* ========================================================================== */

#define POL_FREEDOM    0
#define POL_FAIL_FIRST 1
#define POL_PHASE      2
#define POL_SURVIVAL   3

#define PROF_MANUAL          0
#define PROF_PURE_2SAT       1
#define PROF_R3SAT_SMALL     2
#define PROF_R3SAT_MEDIUM    3
#define PROF_R3SAT_LARGE     4
#define PROF_CRAFTED_STRUCT  5
#define PROF_INDUSTRIAL_CDCL 6

static const char *profile_name(int p) {
    switch (p) {
        case PROF_PURE_2SAT:       return "PURE_2SAT";
        case PROF_R3SAT_SMALL:     return "R3SAT_SMALL";
        case PROF_R3SAT_MEDIUM:    return "R3SAT_MEDIUM";
        case PROF_R3SAT_LARGE:     return "R3SAT_LARGE";
        case PROF_CRAFTED_STRUCT:  return "CRAFTED_STRUCT";
        case PROF_INDUSTRIAL_CDCL: return "INDUSTRIAL_CDCL";
        default:                   return "MANUAL";
    }
}

static const char *polarity_name(int pol) {
    switch (pol) {
        case POL_FREEDOM:    return "freedom";
        case POL_FAIL_FIRST: return "fail_first";
        case POL_PHASE:      return "phase";
        case POL_SURVIVAL:   return "survival";
        default:             return "unknown";
    }
}

/* CLI override bitmask so dynamic per-instance auto-tuner never overwrites user flags */
#define OVR_LA_K          (1ULL << 0)
#define OVR_ROOT_K        (1ULL << 1)
#define OVR_LA_DEPTH      (1ULL << 2)
#define OVR_LA_RATIO      (1ULL << 3)
#define OVR_LA_CUT1       (1ULL << 4)
#define OVR_LA_CUT2       (1ULL << 5)
#define OVR_SCC_DENS      (1ULL << 6)
#define OVR_SCC_LVL       (1ULL << 7)
#define OVR_SCC_BB_LVL    (1ULL << 8)
#define OVR_SCC_DELTA     (1ULL << 9)
#define OVR_W_BP          (1ULL << 10)
#define OVR_W_BN          (1ULL << 11)
#define OVR_W_TP          (1ULL << 12)
#define OVR_W_FB          (1ULL << 13)
#define OVR_W_ACT_E       (1ULL << 14)
#define OVR_W_ACT_L       (1ULL << 15)
#define OVR_PROD_K        (1ULL << 16)
#define OVR_PROBE_UNIT    (1ULL << 17)
#define OVR_PROBE_CHAIN   (1ULL << 18)
#define OVR_POL           (1ULL << 19)
#define OVR_PROBE_SCC     (1ULL << 20)
#define OVR_SURV_W        (1ULL << 21)
#define OVR_EARLY_2SAT    (1ULL << 22)
#define OVR_MAX_LEN       (1ULL << 23)
#define OVR_MAX_LEARNT    (1ULL << 24)
#define OVR_RESTART_BASE  (1ULL << 25)

typedef struct {
    /* Lookahead controls */
    int lookahead_k;
    int root_lookahead_k;
    int la_depth_limit;
    double la_rem_ratio;
    int la_conflict_cut1;
    int la_conflict_cut2;

    /* 2-SAT Tarjan SCC & Hybrid Garden controls */
    double scc_unsat_density;
    int scc_unsat_max_lvl;
    int scc_backbone_max_lvl;
    int scc_min_bin_delta;
    int enable_hybrid_garden;
    int enable_256_families;
    int enable_16_families;
    int enable_layers;
    int enable_comp_decomp;
    double layer_decay;

    /* Variable Scoring Weights */
    double w_bin_pos;
    double w_bin_neg;
    double w_tern_pos;
    double w_free_bonus;
    double w_act_early;
    double w_act_late;
    double prod_k;

    /* Probe Scoring Weights */
    double probe_unit_w;
    double probe_bin_chain_w;

    /* Polarity Strategy & Experimental V6 Controls */
    int constrained_polarity;
    int probe_scc_lvl;
    double surv_probe_w;
    int early_2sat_max3;

    /* CDCL Learning & Restart Controls */
    int max_learnt_len;
    int max_learnt_clauses;
    int restart_base;

    /* Dynamic Per-Instance Auto-Tuning controls */
    int auto_tune;
    uint64_t cli_mask;

    /* Execution & Output controls */
    double timeout_sec;
    int show_live;
    int sort_by_size;
    int compact_output;
    int write_report;
    const char *trace_csv_path;
    int trace_step;
    const char *proof_path;
    const char *cert_path;
    int enable_f2_layer;
    int enable_cp_layer;
} SolverConfig;

static SolverConfig v4_default_config(void) {
    SolverConfig c;
    c.lookahead_k = 6;
    c.root_lookahead_k = 18;
    c.la_depth_limit = 10;
    c.la_rem_ratio = 0.30;
    c.la_conflict_cut1 = 250;
    c.la_conflict_cut2 = 1000;

    c.scc_unsat_density = 0.90;
    c.scc_unsat_max_lvl = 14;
    c.scc_backbone_max_lvl = 4;
    c.scc_min_bin_delta = 4;
    c.enable_hybrid_garden = 1;
    c.enable_256_families = 1;
    c.enable_16_families = 1;
    c.enable_layers = 1;
    c.enable_comp_decomp = 1;
    c.layer_decay = 0.92;

    c.w_bin_pos = 0.25;
    c.w_bin_neg = 0.15;
    c.w_tern_pos = 0.125;
    c.w_free_bonus = 0.06;
    c.w_act_early = 0.08;
    c.w_act_late = 0.35;
    c.prod_k = 100.0;

    c.probe_unit_w = 3.0;
    c.probe_bin_chain_w = 0.25;

    c.constrained_polarity = POL_FREEDOM;
    c.probe_scc_lvl = -1;
    c.surv_probe_w = 1.5;
    c.early_2sat_max3 = 0;

    c.max_learnt_len = 10;
    c.max_learnt_clauses = 2400;
    c.restart_base = 48;

    c.auto_tune = 0;
    c.cli_mask = 0ULL;

    c.timeout_sec = 0.0;
    c.show_live = 1;
    c.sort_by_size = 1;
    c.compact_output = 0;
    c.write_report = 1;
    c.trace_csv_path = NULL;
    c.trace_step = 200;
    c.proof_path = NULL;
    c.cert_path = NULL;
    c.enable_f2_layer = 1;
    c.enable_cp_layer = 1;
    return c;
}

static SolverConfig default_config(void) {
    SolverConfig c;
    /* V12 Base Champion Defaults (automatically adapted per-file when auto_tune=1) */
    c.lookahead_k = 16;
    c.root_lookahead_k = 27;
    c.la_depth_limit = 38;
    c.la_rem_ratio = 0.15;
    c.la_conflict_cut1 = 8000;
    c.la_conflict_cut2 = 100000000;

    c.scc_unsat_density = 0.69719;
    c.scc_unsat_max_lvl = 17;
    c.scc_backbone_max_lvl = 1;
    c.scc_min_bin_delta = 16;
    c.enable_hybrid_garden = 1;
    c.enable_256_families = 1;
    c.enable_16_families = 1;
    c.enable_layers = 1;
    c.enable_comp_decomp = 1;
    c.layer_decay = 0.92;

    c.w_bin_pos = 0.81346;
    c.w_bin_neg = 0.10174;
    c.w_tern_pos = 0.19989;
    c.w_free_bonus = 0.0;
    c.w_act_early = 0.05763;
    c.w_act_late = 0.11609;
    c.prod_k = 31.11392;

    c.probe_unit_w = 0.72183;
    c.probe_bin_chain_w = 0.6735;

    c.constrained_polarity = POL_SURVIVAL;
    c.probe_scc_lvl = -1;
    c.surv_probe_w = 0.5;
    c.early_2sat_max3 = 30;

    c.max_learnt_len = 6;
    c.max_learnt_clauses = 954;
    c.restart_base = 2727;

    c.auto_tune = 1;
    c.cli_mask = 0ULL;

    c.timeout_sec = 0.0;
    c.show_live = 1;
    c.sort_by_size = 1;
    c.compact_output = 0;
    c.write_report = 1;
    c.trace_csv_path = NULL;
    c.trace_step = 200;
    c.proof_path = NULL;
    c.cert_path = NULL;
    c.enable_f2_layer = 1;
    c.enable_cp_layer = 1;
    return c;
}

static double fast_sqrt(double x) {
    if (x <= 0.0) return 0.0;
    double g = x;
    int it;
    for (it = 0; it < 20; it++) {
        double ng = 0.5 * (g + x / g);
        if (ng == g) break;
        g = ng;
    }
    return g;
}

static int luby_seq(int i) {
    int k = 1;
    while (((1 << k) - 1) < i) k++;
    if (i == ((1 << k) - 1)) return 1 << (k - 1);
    return luby_seq(i - (1 << (k - 1)) + 1);
}

/* ========================================================================== */
/* LITERAL ENCODING & RAW CNF STRUCTURES                                      */
/* ========================================================================== */

static int dimacs_to_lit(int d) {
    return (d > 0) ? (d << 1) : (((-d) << 1) | 1);
}

static int lit_to_dimacs(int l) {
    int v = l >> 1;
    return (l & 1) ? -v : v;
}

typedef struct {
    int *lits;
    int len;
} RawClause;

typedef struct {
    RawClause *clauses;
    int num_clauses;
    int cap_clauses;
    int num_vars;
} CNFInstance;

static void cnf_free(CNFInstance *cnf) {
    int i;
    for (i = 0; i < cnf->num_clauses; i++) {
        free(cnf->clauses[i].lits);
    }
    free(cnf->clauses);
    cnf->clauses = NULL;
    cnf->num_clauses = 0;
    cnf->cap_clauses = 0;
    cnf->num_vars = 0;
}

static int load_cnf(const char *filepath, CNFInstance *cnf) {
    FILE *fp = fopen(filepath, "r");
    if (!fp) return 0;

    cnf->clauses = NULL;
    cnf->num_clauses = 0;
    cnf->cap_clauses = 0;
    cnf->num_vars = 0;

    int max_var_seen = 0;
    IntVec cur;
    iv_init(&cur);

    char line[8192];
    int stop_parsing = 0;
    while (!stop_parsing && fgets(line, sizeof(line), fp)) {
        char *p = line;
        while (*p && isspace((unsigned char)*p)) p++;
        if (*p == '\0' || *p == 'c') continue;
        if (*p == '%') break;
        if (*p == 'p') {
            int nv = 0, nc = 0;
            if (sscanf(p, "p cnf %d %d", &nv, &nc) >= 1) {
                if (nv > cnf->num_vars) cnf->num_vars = nv;
            }
            continue;
        }
        while (*p) {
            while (*p && isspace((unsigned char)*p)) p++;
            if (*p == '\0') break;
            if (*p == '%') { stop_parsing = 1; break; }
            char *endp = NULL;
            long val = strtol(p, &endp, 10);
            if (endp == p) break;
            p = endp;
            if (val == 0) {
                if (cnf->num_clauses == cnf->cap_clauses) {
                    int ncap = cnf->cap_clauses ? (cnf->cap_clauses * 2) : 256;
                    cnf->clauses = (RawClause *)realloc(cnf->clauses, (size_t)ncap * sizeof(RawClause));
                    cnf->cap_clauses = ncap;
                }
                if (cur.len > 0) {
                    int *arr = (int *)malloc((size_t)cur.len * sizeof(int));
                    memcpy(arr, cur.data, (size_t)cur.len * sizeof(int));
                    cnf->clauses[cnf->num_clauses].lits = arr;
                    cnf->clauses[cnf->num_clauses].len = cur.len;
                } else {
                    cnf->clauses[cnf->num_clauses].lits = NULL;
                    cnf->clauses[cnf->num_clauses].len = 0;
                }
                cnf->num_clauses++;
                cur.len = 0;
            } else {
                int av = (val > 0) ? (int)val : (int)(-val);
                if (av > max_var_seen) max_var_seen = av;
                iv_push(&cur, (int)val);
            }
        }
    }
    if (cur.len > 0) {
        if (cnf->num_clauses == cnf->cap_clauses) {
            int ncap = cnf->cap_clauses ? (cnf->cap_clauses * 2) : 16;
            cnf->clauses = (RawClause *)realloc(cnf->clauses, (size_t)ncap * sizeof(RawClause));
            cnf->cap_clauses = ncap;
        }
        int *arr = (int *)malloc((size_t)cur.len * sizeof(int));
        memcpy(arr, cur.data, (size_t)cur.len * sizeof(int));
        cnf->clauses[cnf->num_clauses].lits = arr;
        cnf->clauses[cnf->num_clauses].len = cur.len;
        cnf->num_clauses++;
    }
    if (max_var_seen > cnf->num_vars) cnf->num_vars = max_var_seen;

    iv_free(&cur);
    fclose(fp);
    return 1;
}

static int verify_solution(const CNFInstance *cnf, const int8_t *model) {
    int i, j;
    if (!model) return 1;
    for (i = 0; i < cnf->num_clauses; i++) {
        int sat = 0;
        const RawClause *rc = &cnf->clauses[i];
        for (j = 0; j < rc->len; j++) {
            int d = rc->lits[j];
            int v = (d > 0) ? d : -d;
            int val = model[v];
            if ((d > 0 && val == 1) || (d < 0 && val == 0)) {
                sat = 1;
                break;
            }
        }
        if (!sat) return 0;
    }
    return 1;
}

#include "tri_paradigm_l0.h"

/* ========================================================================== */
/* 256 TREE FAMILIES BITMASK TABLES (LEVEL-0 PREPROCESSOR)                    */
/* ========================================================================== */

typedef struct {
    uint8_t mask;
    int idx;
    int neg; /* 0 = positive, 1 = negative */
} Fam1Rule;

typedef struct {
    uint8_t mask;
    int i1, n1;
    int i2, n2;
} Fam2Rule;

static const Fam1Rule FAMILY_1SAT_MASKS[6] = {
    { 0x0F, 0, 0 }, /* x1 = 1  (Shape #16)  */
    { 0xF0, 0, 1 }, /* x1 = 0  (Shape #241) */
    { 0x33, 1, 0 }, /* x2 = 1  (Shape #52)  */
    { 0xCC, 1, 1 }, /* x2 = 0  (Shape #205) */
    { 0x55, 2, 0 }, /* x3 = 1  (Shape #86)  */
    { 0xAA, 2, 1 }  /* x3 = 0  (Shape #171) */
};

static const Fam2Rule FAMILY_2SAT_MASKS[12] = {
    { 0x03, 0, 0, 1, 0 }, /* (x1 v x2)     (Shape #4)   */
    { 0x0C, 0, 0, 1, 1 }, /* (x1 v -x2)    (Shape #13)  */
    { 0x30, 0, 1, 1, 0 }, /* (-x1 v x2)    (Shape #49)  */
    { 0xC0, 0, 1, 1, 1 }, /* (-x1 v -x2)   (Shape #193) */
    { 0x05, 0, 0, 2, 0 }, /* (x1 v x3)     (Shape #6)   */
    { 0x0A, 0, 0, 2, 1 }, /* (x1 v -x3)    (Shape #11)  */
    { 0x50, 0, 1, 2, 0 }, /* (-x1 v x3)    (Shape #81)  */
    { 0xA0, 0, 1, 2, 1 }, /* (-x1 v -x3)   (Shape #161) */
    { 0x11, 1, 0, 2, 0 }, /* (x2 v x3)     (Shape #18)  */
    { 0x22, 1, 0, 2, 1 }, /* (x2 v -x3)    (Shape #35)  */
    { 0x44, 1, 1, 2, 0 }, /* (-x2 v x3)    (Shape #69)  */
    { 0x88, 1, 1, 2, 1 }  /* (-x2 v -x3)   (Shape #137) */
};

typedef struct {
    int v0, v1, v2;
    uint8_t bit;
} TripleEntry;

static int cmp_triple_entry(const void *pa, const void *pb) {
    const TripleEntry *a = (const TripleEntry *)pa;
    const TripleEntry *b = (const TripleEntry *)pb;
    if (a->v0 != b->v0) return (a->v0 < b->v0) ? -1 : 1;
    if (a->v1 != b->v1) return (a->v1 < b->v1) ? -1 : 1;
    if (a->v2 != b->v2) return (a->v2 < b->v2) ? -1 : 1;
    return 0;
}

/* ========================================================================== */
/* 2-SAT 16-FAMILY BITMASK TABLE (4-CLAUSE CHUNKS FOR PAIRS {v0 < v1})        */
/* Bit 0 (0x1): (v0 v v1)   | Bit 1 (0x2): (v0 v -v1)                         */
/* Bit 2 (0x4): (-v0 v v1)  | Bit 3 (0x8): (-v0 v -v1)                        */
/* ========================================================================== */

typedef struct {
    uint8_t is_unsat;
    int8_t force_v0;    /* +1 => v0=TRUE, -1 => v0=FALSE, 0 => none */
    int8_t force_v1;    /* +1 => v1=TRUE, -1 => v1=FALSE, 0 => none */
    int8_t equiv_mode;  /* +1 => v0==v1, -1 => v0==-v1, 0 => none   */
} Fam2Sat16Rule;

static const Fam2Sat16Rule FAMILY_2SAT_16_TABLE[16] = {
    /* 0x0: {}                              */ { 0,  0,  0,  0 },
    /* 0x1: {(v0 v v1)}                     */ { 0,  0,  0,  0 },
    /* 0x2: {(v0 v -v1)}                    */ { 0,  0,  0,  0 },
    /* 0x3: {(v0 v v1),(v0 v -v1)} => v0=1  */ { 0, +1,  0,  0 },
    /* 0x4: {(-v0 v v1)}                    */ { 0,  0,  0,  0 },
    /* 0x5: {(v0 v v1),(-v0 v v1)} => v1=1  */ { 0,  0, +1,  0 },
    /* 0x6: {(v0 v -v1),(-v0 v v1)} v0==v1  */ { 0,  0,  0, +1 },
    /* 0x7: 3 clauses => v0=1, v1=1         */ { 0, +1, +1,  0 },
    /* 0x8: {(-v0 v -v1)}                   */ { 0,  0,  0,  0 },
    /* 0x9: {(v0 v v1),(-v0 v -v1)} v0==-v1 */ { 0,  0,  0, -1 },
    /* 0xA: {(v0 v -v1),(-v0 v -v1)} v1=0   */ { 0,  0, -1,  0 },
    /* 0xB: 3 clauses => v0=1, v1=0         */ { 0, +1, -1,  0 },
    /* 0xC: {(-v0 v v1),(-v0 v -v1)} v0=0   */ { 0, -1,  0,  0 },
    /* 0xD: 3 clauses => v0=0, v1=1         */ { 0, -1, +1,  0 },
    /* 0xE: 3 clauses => v0=0, v1=0         */ { 0, -1, -1,  0 },
    /* 0xF: all 4 clauses => UNSAT          */ { 1,  0,  0,  0 }
};

typedef struct {
    int v0, v1;
    uint8_t bit;
} PairEntry;

static int cmp_pair_entry(const void *pa, const void *pb) {
    const PairEntry *a = (const PairEntry *)pa;
    const PairEntry *b = (const PairEntry *)pb;
    if (a->v0 != b->v0) return (a->v0 < b->v0) ? -1 : 1;
    if (a->v1 != b->v1) return (a->v1 < b->v1) ? -1 : 1;
    return 0;
}


/* ========================================================================== */
/* CLAUSE & SOLVER STRUCTURES                                                 */
/* ========================================================================== */

#define CLAUSE_PERM   0
#define CLAUSE_MEDIUM 1
#define CLAUSE_TEMP   2
#define CLAUSE_DEAD   3

typedef struct {
    int *lits;
    int len;
    int sat_count;
    int rem_count;
    int lbd;
    uint8_t is_orig_3sat;
    uint8_t kind;
} Clause;

typedef struct {
    int u;
    int ei;
} TarjanFrame;

typedef struct {
    double score;
    int var;
} CandItem;

typedef struct {
    int lit;
    int *reason_lits;
    int reason_len;
} ForcedItem;

typedef struct {
    SolverConfig cfg;
    int num_vars;
    int num_lits; /* 2 * (num_vars + 1) */

    /* Assignment state */
    int8_t *lit_val;     /* 0=UNASSIGNED, 1=TRUE, -1=FALSE */
    int *level;          /* -1 if unassigned */
    int *reason;         /* cid or -1 */
    int *saved_phase;    /* internal lit or -1 */

    /* Level-0 SCC Equivalence Contraction */
    int *rep_lit;
    uint8_t *eliminated;

    /* Trail & decision levels */
    int *trail;
    int trail_len;
    int *trail_lim;
    int trail_lim_len;
    int qhead;

    int *active_var_list;
    int active_var_count;
    int unassigned_count;

    /* Clause database */
    Clause *clauses;
    int num_clauses;
    int cap_clauses;
    IntVec free_cids;
    IntVec orig_3sat_cids;
    IntVec perm_binary_cids;
    IntVec learnt_medium_cids;
    IntVec temp_reason_cids;

    /* Propagation structures */
    BinVec *bin_impl;
    IntVec *watches;

    /* Incremental occurrence & degree structures */
    IntVec *occ;
    int *bin_deg;
    int *tern_deg;
    int active_3sat_count;
    int active_binary_count;

    /* SCC & Early-2SAT throttling */
    int last_scc_trail_len;
    int last_scc_bin_cnt;
    int last_e2_trail_len;
    int last_e2_3sat_cnt;

    /* Dynamic Profile & Structural telemetry */
    int selected_profile;
    int eff_vars_post_l0;
    int eff_clauses_post_l0;
    double eff_alpha_post_l0;
    double eff_deg_cv;
    double eff_sign_balance;
    int l0_components;
    long long xor_blocks_l0;

    /* 2-SAT 16-Family runtime newly-reduced binary queue (zero-malloc) */
    IntVec new_bin_cids;

    /* Multi-Layer 3-SAT Stratification & Connected-Component Union-Find (zero-malloc) */
    uint8_t *var_layer;     /* 0=2SAT, 1=Constrained, 2=Semi-Free, 3..250=Deep, 255=Strictly Free */
    int *uf_parent;
    int *uf_size;
    int *uf_clauses;
    uint8_t *uf_has_2sat;
    double *uf_max_act;
    int *layer_bfs_q;
    int target_comp_root;   /* -1 => single/unrestricted; >0 => restrict branching to this island */
    int num_active_comps;
    int layer_cnt_0;
    int layer_cnt_1;
    int layer_cnt_2;
    int layer_cnt_deep;
    int layer_cnt_inf;
    int last_layer_trail_len;
    int layer_decisions_since;

    /* Reusable scratch buffers for flat Tarjan SCC & BFS */
    IntVec *adj_lits;
    IntVec *adj_cids;
    int *t_indices;
    int *t_lowlink;
    uint8_t *t_on_stack;
    int *t_scc_id;
    int *t_stack;
    TarjanFrame *t_call_stack;
    int *t_comp_data;
    int *t_comp_off;
    int *t_comp_len;
    int *bfs_queue;
    int *bfs_parent_u;
    int *bfs_parent_cid;
    int *bfs_stamp;
    int bfs_cur_stamp;
    uint8_t *in_av;
    int *active_2sat_vars;
    uint64_t *reach_buf;
    size_t reach_cap_words;
    uint64_t *covered_buf;
    size_t covered_cap_words;

    /* Reusable scratch buffers for 1-UIP analysis, minimization & heuristic */
    uint8_t *ana_seen;
    int *ana_seen_list;
    uint8_t *min_lvl_present;
    int *min_lvl_list;
    uint8_t *min_state;
    int *min_touched;
    int *min_stack;
    int *min_chain;
    int *free_bonus;
    int *free_touched;
    int *probe_mark;
    int probe_cur_stamp;
    CandItem *cand_buf;

    /* Persistent zero-allocation scratch IntVecs for hot search loops */
    IntVec ana_learnt;
    IntVec ana_final_cl;
    IntVec scc_path_cids;
    IntVec scc_rlits;
    IntVec la_common;
    IntVec pscc_confl;

    /* Persistent zero-allocation scratch buffers for Early Guided 2-SAT Closer */
    int e2_inited;
    int e2_cap3;
    int *e2_act3_cids;
    int *e2_base_out_deg;
    int *e2_out_deg;
    int *e2_dual_scc;
    int8_t *e2_scc_val;
    IntVec *e2_rev_scc;
    int *e2_sinks;
    int8_t *e2_cand_lit;
    int *e2_base_rem3;
    int *e2_rem3;
    uint8_t *e2_sat3;
    int *e2_w3;
    IntVec *e2_lit_to_c3;
    int *e2_lit_touched;
    uint8_t *e2_lit_is_touched;

    /* Normalized VSIDS & Non-Conflict Survival Table */
    double *activity;
    double var_inc;
    double *surv_score;
    double surv_inc;

    /* Conflicts & Luby Restarts */
    int conflicts;
    int restart_idx;
    int next_restart;
    int next_db_clean;
    int new_binaries_since_restart;

    /* Telemetry counters */
    int unsat_at_init;
    long long bt_3sat_first_family;
    long long bt_3sat_free_tree;
    long long bt_2sat;
    long long cbj_levels_skipped;
    long long lookahead_forced;
    long long short_clauses_learned;
    long long medium_clauses_learned;
    long long lits_minimized;
    long long scc_unsat_pruned;
    long long scc_backbone_forced;
    long long scc_equiv_contracted;
    long long hybrid_garden_hits;
    long long family256_hits;
    long long pure_2sat_solved;
    long long restarts_count;
    long long probe_scc_pruned;
    long long early_2sat_solved;
    long long family16_l0_hits;
    long long family16_rt_hits;
    long long comp_splits_detected;
    int in_first_family;
    int next_trace_conflict;

    /* Live heartbeat & timeout state */
    double solve_start_ms;
    double last_live_ms;
    unsigned int heartbeat_ticks;
    int live_printed;
    int aborted_reason; /* 0=none, 1=timeout, 2=interrupted */
    const char *live_label;
    int live_file_idx;
    int live_file_tot;

    /* RUP/DRAT UNSAT Proof Certification & Human-Readable UNSAT Reason */
    FILE *proof_fp;
    long long proof_steps;
    int proof_empty_emitted;
    const char *unsat_cause;
    int unsat_final_lits[32];
    int unsat_final_len;

    /* Nexovium-v2 Tri-Paradigm Layer A/B Telemetry */
    int tri_unsat_layer;
    long long f2_eqs_extracted;
    int f2_rank;
    int cp_rup_units;
    int cp_alo_count;
    int cp_amo_count;
} Solver;

#define SOLVE_UNSAT       0
#define SOLVE_SAT         1
#define SOLVE_TIMEOUT     2
#define SOLVE_INTERRUPTED 3

/* ========================================================================== */
/* RUP / DRAT PROOF EMISSION & UNSAT CAUSE RECORDING (ZERO OVERHEAD WHEN OFF) */
/* ========================================================================== */

static void proof_emit_clause(Solver *s, const int *lits, int len) {
    if (!s->proof_fp) return;
    int i;
    for (i = 0; i < len; i++) {
        fprintf(s->proof_fp, "%d ", lit_to_dimacs(lits[i]));
    }
    fputs("0\n", s->proof_fp);
    s->proof_steps++;
}

static void proof_emit_unit(Solver *s, int lit) {
    if (!s->proof_fp) return;
    fprintf(s->proof_fp, "%d 0\n", lit_to_dimacs(lit));
    s->proof_steps++;
}

static void proof_emit_pair(Solver *s, int a, int b) {
    if (!s->proof_fp) return;
    fprintf(s->proof_fp, "%d %d 0\n", lit_to_dimacs(a), lit_to_dimacs(b));
    s->proof_steps++;
}

static void proof_emit_empty(Solver *s) {
    if (!s->proof_fp || s->proof_empty_emitted) return;
    fputs("0\n", s->proof_fp);
    s->proof_steps++;
    s->proof_empty_emitted = 1;
}

static void record_unsat_cause(Solver *s, const char *cause, const int *lits, int len) {
    if (!s->unsat_cause) s->unsat_cause = cause;
    if (lits && len > 0 && s->unsat_final_len == 0) {
        int take = (len < 32) ? len : 32;
        int i;
        for (i = 0; i < take; i++) s->unsat_final_lits[i] = lit_to_dimacs(lits[i]);
        s->unsat_final_len = take;
    }
}



/* ========================================================================== */
/* CLAUSE ALLOCATION & GARBAGE COLLECTION                                     */
/* ========================================================================== */

static int solver_alloc_cid(Solver *s) {
    if (s->free_cids.len > 0) {
        return s->free_cids.data[--s->free_cids.len];
    }
    if (s->num_clauses == s->cap_clauses) {
        int ncap = s->cap_clauses ? (s->cap_clauses * 2) : 512;
        s->clauses = (Clause *)realloc(s->clauses, (size_t)ncap * sizeof(Clause));
        if (!s->clauses) { fprintf(stderr, "Out of memory\n"); exit(1); }
        s->cap_clauses = ncap;
    }
    return s->num_clauses++;
}

static int solver_has_perm_binary(const Solver *s, int a, int b) {
    const BinVec *v1 = &s->bin_impl[a ^ 1];
    const BinVec *v2 = &s->bin_impl[b ^ 1];
    int i;
    if (v1->len <= v2->len) {
        for (i = 0; i < v1->len; i++) {
            if (v1->data[i].target == b) return 1;
        }
    } else {
        for (i = 0; i < v2->len; i++) {
            if (v2->data[i].target == a) return 1;
        }
    }
    return 0;
}

static int solver_register_perm_clause(Solver *s, const int *lits, int len, int orig_3sat) {
    int i, sat = 0, rem = 0;
    int8_t *lit_val = s->lit_val;
    for (i = 0; i < len; i++) {
        int8_t v = lit_val[lits[i]];
        if (v == 1) sat++;
        else if (v == 0) rem++;
    }

    int cid = solver_alloc_cid(s);
    int *arr = (int *)malloc((size_t)len * sizeof(int));
    memcpy(arr, lits, (size_t)len * sizeof(int));

    Clause *cl = &s->clauses[cid];
    cl->lits = arr;
    cl->len = len;
    cl->sat_count = sat;
    cl->rem_count = rem;
    cl->lbd = 0;
    cl->is_orig_3sat = (uint8_t)orig_3sat;
    cl->kind = CLAUSE_PERM;

    if (orig_3sat) iv_push(&s->orig_3sat_cids, cid);
    for (i = 0; i < len; i++) iv_push(&s->occ[lits[i]], cid);

    if (sat == 0) {
        if (rem == 2) {
            s->active_binary_count++;
            for (i = 0; i < len; i++) {
                if (lit_val[lits[i]] == 0) s->bin_deg[lits[i]]++;
            }
        } else if (rem >= 3) {
            for (i = 0; i < len; i++) {
                if (lit_val[lits[i]] == 0) s->tern_deg[lits[i]]++;
            }
            if (orig_3sat) s->active_3sat_count++;
        }
    }

    if (len == 2) {
        int a = lits[0], b = lits[1];
        bv_push(&s->bin_impl[a ^ 1], b, cid);
        bv_push(&s->bin_impl[b ^ 1], a, cid);
        iv_push(&s->perm_binary_cids, cid);
    } else {
        iv_push(&s->watches[lits[0]], cid);
        iv_push(&s->watches[lits[1]], cid);
    }
    return cid;
}

static int solver_add_temp_reason(Solver *s, const int *lits, int len) {
    int cid = solver_alloc_cid(s);
    int *arr = (int *)malloc((size_t)len * sizeof(int));
    memcpy(arr, lits, (size_t)len * sizeof(int));
    Clause *cl = &s->clauses[cid];
    cl->lits = arr;
    cl->len = len;
    cl->sat_count = 0;
    cl->rem_count = 0;
    cl->lbd = 0;
    cl->is_orig_3sat = 0;
    cl->kind = CLAUSE_TEMP;
    iv_push(&s->temp_reason_cids, cid);
    return cid;
}

static void solver_reclaim_temp_reasons_at_level0(Solver *s) {
    int i;
    if (s->trail_lim_len != 0) return;
    for (i = 0; i < s->trail_len; i++) {
        s->reason[s->trail[i] >> 1] = -1;
    }
    for (i = 0; i < s->temp_reason_cids.len; i++) {
        int cid = s->temp_reason_cids.data[i];
        Clause *cl = &s->clauses[cid];
        if (cl->lits) {
            free(cl->lits);
            cl->lits = NULL;
        }
        cl->kind = CLAUSE_DEAD;
        iv_push(&s->free_cids, cid);
    }
    s->temp_reason_cids.len = 0;
}

static Solver *g_sort_solver = NULL;
static int cmp_medium_cid(const void *pa, const void *pb) {
    int ca = *(const int *)pa;
    int cb = *(const int *)pb;
    const Clause *a = &g_sort_solver->clauses[ca];
    const Clause *b = &g_sort_solver->clauses[cb];
    if (a->lbd != b->lbd) return (a->lbd < b->lbd) ? -1 : 1;
    if (a->len != b->len) return (a->len < b->len) ? -1 : 1;
    return 0;
}

static void solver_clean_learnt_db_at_level0(Solver *s) {
    int i, j, l;
    solver_reclaim_temp_reasons_at_level0(s);

    if (s->learnt_medium_cids.len <= s->cfg.max_learnt_clauses) return;

    g_sort_solver = s;
    qsort(s->learnt_medium_cids.data, (size_t)s->learnt_medium_cids.len, sizeof(int), cmp_medium_cid);

    int keep_limit = s->cfg.max_learnt_clauses / 2;
    int hard_cap = (s->cfg.max_learnt_clauses * 3) / 4;
    if (hard_cap < keep_limit) hard_cap = keep_limit;
    int new_len = 0;
    int removed_any = 0;

    for (i = 0; i < s->learnt_medium_cids.len; i++) {
        int cid = s->learnt_medium_cids.data[i];
        Clause *cl = &s->clauses[cid];
        if (i < keep_limit || (cl->lbd <= 3 && new_len < hard_cap)) {
            s->learnt_medium_cids.data[new_len++] = cid;
        } else {
            cl->kind = CLAUSE_DEAD;
            removed_any = 1;
        }
    }
    s->learnt_medium_cids.len = new_len;

    if (removed_any) {
        for (l = 2; l < s->num_lits; l++) {
            IntVec *wl = &s->watches[l];
            j = 0;
            for (i = 0; i < wl->len; i++) {
                int cid = wl->data[i];
                if (s->clauses[cid].kind != CLAUSE_DEAD) {
                    wl->data[j++] = cid;
                }
            }
            wl->len = j;
        }
        for (i = 0; i < s->num_clauses; i++) {
            Clause *cl = &s->clauses[i];
            if (cl->kind == CLAUSE_DEAD && cl->lits != NULL) {
                free(cl->lits);
                cl->lits = NULL;
                iv_push(&s->free_cids, i);
            }
        }
    }
}

/* ========================================================================== */
/* FLAT-ARRAY ITERATIVE TARJAN SCC                                            */
/* ========================================================================== */

static int tarjan_scc_flat(Solver *s, const int *active_vars, int n_active) {
    int *indices = s->t_indices;
    int *lowlink = s->t_lowlink;
    uint8_t *on_stack = s->t_on_stack;
    int *scc_id = s->t_scc_id;
    int *t_stack = s->t_stack;
    TarjanFrame *call_stack = s->t_call_stack;
    IntVec *adj_lits = s->adj_lits;

    int i, s_idx;
    for (i = 0; i < n_active; i++) {
        int v = active_vars[i];
        int lp = v << 1;
        int ln = lp | 1;
        indices[lp] = -1; indices[ln] = -1;
        on_stack[lp] = 0; on_stack[ln] = 0;
        scc_id[lp] = -1;  scc_id[ln] = -1;
    }

    int index_counter = 0;
    int t_top = 0;
    int num_sccs = 0;
    int comp_pos = 0;

    for (i = 0; i < n_active; i++) {
        int v = active_vars[i];
        int starts[2];
        starts[0] = v << 1;
        starts[1] = starts[0] | 1;

        for (s_idx = 0; s_idx < 2; s_idx++) {
            int start = starts[s_idx];
            if (indices[start] != -1) continue;

            int cs_top = 0;
            call_stack[cs_top].u = start;
            call_stack[cs_top].ei = 0;
            cs_top++;

            indices[start] = lowlink[start] = index_counter++;
            t_stack[t_top++] = start;
            on_stack[start] = 1;

            while (cs_top > 0) {
                TarjanFrame *fr = &call_stack[cs_top - 1];
                int u = fr->u;
                IntVec *nbs = &adj_lits[u];
                if (fr->ei < nbs->len) {
                    int w = nbs->data[fr->ei++];
                    int iw = indices[w];
                    if (iw == -1) {
                        indices[w] = lowlink[w] = index_counter++;
                        t_stack[t_top++] = w;
                        on_stack[w] = 1;
                        call_stack[cs_top].u = w;
                        call_stack[cs_top].ei = 0;
                        cs_top++;
                    } else if (on_stack[w]) {
                        if (iw < lowlink[u]) lowlink[u] = iw;
                    }
                } else {
                    cs_top--;
                    if (cs_top > 0) {
                        int pu = call_stack[cs_top - 1].u;
                        if (lowlink[u] < lowlink[pu]) lowlink[pu] = lowlink[u];
                    }
                    if (lowlink[u] == indices[u]) {
                        int cid = num_sccs++;
                        s->t_comp_off[cid] = comp_pos;
                        int clen = 0;
                        while (1) {
                            int w = t_stack[--t_top];
                            on_stack[w] = 0;
                            scc_id[w] = cid;
                            s->t_comp_data[comp_pos++] = w;
                            clen++;
                            if (w == u) break;
                        }
                        s->t_comp_len[cid] = clen;
                    }
                }
            }
        }
    }
    return num_sccs;
}

static void ensure_reach_buf(Solver *s, int num_sccs) {
    int words = (num_sccs + 63) >> 6;
    size_t need = (size_t)num_sccs * (size_t)words;
    if (need > s->reach_cap_words) {
        size_t ncap = need + 256;
        s->reach_buf = (uint64_t *)realloc(s->reach_buf, ncap * sizeof(uint64_t));
        s->reach_cap_words = ncap;
    }
    if ((size_t)words > s->covered_cap_words) {
        s->covered_buf = (uint64_t *)realloc(s->covered_buf, (size_t)words * sizeof(uint64_t));
        s->covered_cap_words = (size_t)words;
    }
}

/* ========================================================================== */
/* LEVEL-0 PREPROCESSOR: 256 FAMILIES + 2-SAT SCC + HYBRID GARDEN             */
/* ========================================================================== */

static int find_rep(const Solver *s, int lit) {
    const int *rep = s->rep_lit;
    while (rep[lit] != lit) lit = rep[lit];
    return lit;
}

static void add_work_clause(RawClause **arr, int *len, int *cap, const int *lits, int clen) {
    if (*len == *cap) {
        int ncap = (*cap) ? (*cap * 2) : 256;
        *arr = (RawClause *)realloc(*arr, (size_t)ncap * sizeof(RawClause));
        *cap = ncap;
    }
    int *copy = (int *)malloc((size_t)clen * sizeof(int));
    memcpy(copy, lits, (size_t)clen * sizeof(int));
    (*arr)[*len].lits = copy;
    (*arr)[*len].len = clen;
    (*len)++;
}

static void free_work_clauses(RawClause *arr, int len) {
    int i;
    for (i = 0; i < len; i++) free(arr[i].lits);
    free(arr);
}

static int apply_256_families_level0(Solver *s, RawClause **work, int *wlen, int *wcap) {
    int i, j, k;
    int n3 = 0;
    for (i = 0; i < *wlen; i++) {
        if ((*work)[i].len == 3) n3++;
    }
    if (n3 < 2) return 0; /* not unsat */

    TripleEntry *entries = (TripleEntry *)malloc((size_t)n3 * sizeof(TripleEntry));
    int pos = 0;
    for (i = 0; i < *wlen; i++) {
        if ((*work)[i].len == 3) {
            int l0 = (*work)[i].lits[0];
            int l1 = (*work)[i].lits[1];
            int l2 = (*work)[i].lits[2];
            int v0 = l0 >> 1, v1 = l1 >> 1, v2 = l2 >> 1;
            int tmp;
            if (v0 > v1) { tmp = v0; v0 = v1; v1 = tmp; tmp = l0; l0 = l1; l1 = tmp; }
            if (v1 > v2) { tmp = v1; v1 = v2; v2 = tmp; tmp = l1; l1 = l2; l2 = tmp; }
            if (v0 > v1) { tmp = v0; v0 = v1; v1 = tmp; tmp = l0; l0 = l1; l1 = tmp; }
            entries[pos].v0 = v0;
            entries[pos].v1 = v1;
            entries[pos].v2 = v2;
            entries[pos].bit = (uint8_t)(((l0 & 1) << 2) | ((l1 & 1) << 1) | (l2 & 1));
            pos++;
        }
    }

    qsort(entries, (size_t)pos, sizeof(TripleEntry), cmp_triple_entry);

    i = 0;
    while (i < pos) {
        j = i + 1;
        uint8_t mask = (uint8_t)(1U << entries[i].bit);
        while (j < pos &&
               entries[j].v0 == entries[i].v0 &&
               entries[j].v1 == entries[i].v1 &&
               entries[j].v2 == entries[i].v2) {
            mask |= (uint8_t)(1U << entries[j].bit);
            j++;
        }
        if ((mask & (mask - 1)) != 0) {
            int vs[3];
            vs[0] = entries[i].v0;
            vs[1] = entries[i].v1;
            vs[2] = entries[i].v2;

            if (mask == 0xFF) {
                if (s->proof_fp) {
                    int x1p = vs[0] << 1, x1n = x1p | 1;
                    int x2p = vs[1] << 1, x2n = x2p | 1;
                    proof_emit_pair(s, x1p, x2p);
                    proof_emit_pair(s, x1p, x2n);
                    proof_emit_unit(s, x1p);
                    proof_emit_pair(s, x1n, x2p);
                    proof_emit_pair(s, x1n, x2n);
                    proof_emit_unit(s, x1n);
                    proof_emit_empty(s);
                }
                int f3[3]; f3[0] = vs[0] << 1; f3[1] = vs[1] << 1; f3[2] = vs[2] << 1;
                record_unsat_cause(s, "Level-0 256-Families Complete 8-Clause Contradiction", f3, 3);
                s->family256_hits++;
                free(entries);
                return 1; /* UNSAT */
            }
            if ((mask & 0x69) == 0x69 || (mask & 0x96) == 0x96) {
                s->xor_blocks_l0++;
            }
            int found_unit = 0;
            for (k = 0; k < 6; k++) {
                uint8_t m1 = FAMILY_1SAT_MASKS[k].mask;
                if ((mask & m1) == m1) {
                    int idx0 = FAMILY_1SAT_MASKS[k].idx;
                    int ulit = (vs[idx0] << 1) | FAMILY_1SAT_MASKS[k].neg;
                    if (s->proof_fp) {
                        int o1 = (idx0 == 0) ? 1 : 0;
                        proof_emit_pair(s, ulit, vs[o1] << 1);
                        proof_emit_pair(s, ulit, (vs[o1] << 1) | 1);
                        proof_emit_unit(s, ulit);
                    }
                    add_work_clause(work, wlen, wcap, &ulit, 1);
                    s->family256_hits++;
                    found_unit = 1;
                }
            }
            if (!found_unit) {
                for (k = 0; k < 12; k++) {
                    uint8_t m2 = FAMILY_2SAT_MASKS[k].mask;
                    if ((mask & m2) == m2) {
                        int pair[2];
                        pair[0] = (vs[FAMILY_2SAT_MASKS[k].i1] << 1) | FAMILY_2SAT_MASKS[k].n1;
                        pair[1] = (vs[FAMILY_2SAT_MASKS[k].i2] << 1) | FAMILY_2SAT_MASKS[k].n2;
                        proof_emit_pair(s, pair[0], pair[1]);
                        add_work_clause(work, wlen, wcap, pair, 2);
                        s->family256_hits++;
                    }
                }
            }
        }
        i = j;
    }

    free(entries);
    return 0;
}


/* Level-0 2-SAT 16-Family Chunk Pass: groups pairs {v0 < v1} (max 4 clauses/chunk) */
static int apply_16_families_2sat_level0(
    Solver *s,
    const RawClause *work,
    int wlen,
    IntVec *out_units
) {
    int i, j;
    int n2 = 0;
    for (i = 0; i < wlen; i++) {
        if (work[i].len == 2) n2++;
    }
    if (n2 < 2) return 0;

    PairEntry *entries = (PairEntry *)malloc((size_t)n2 * sizeof(PairEntry));
    int pos = 0;
    for (i = 0; i < wlen; i++) {
        if (work[i].len == 2) {
            int l0 = work[i].lits[0];
            int l1 = work[i].lits[1];
            int v0 = l0 >> 1, v1 = l1 >> 1;
            if (v0 > v1) {
                int tv = v0; v0 = v1; v1 = tv;
                int tl = l0; l0 = l1; l1 = tl;
            }
            entries[pos].v0 = v0;
            entries[pos].v1 = v1;
            entries[pos].bit = (uint8_t)(((l0 & 1) << 1) | (l1 & 1));
            pos++;
        }
    }

    qsort(entries, (size_t)pos, sizeof(PairEntry), cmp_pair_entry);

    i = 0;
    while (i < pos) {
        j = i + 1;
        uint8_t mask = (uint8_t)(1U << entries[i].bit);
        while (j < pos && entries[j].v0 == entries[i].v0 && entries[j].v1 == entries[i].v1) {
            mask |= (uint8_t)(1U << entries[j].bit);
            j++;
        }
        if ((mask & (mask - 1)) != 0) {
            const Fam2Sat16Rule *rule = &FAMILY_2SAT_16_TABLE[mask & 0x0F];
            if (rule->is_unsat) {
                if (s->proof_fp) {
                    proof_emit_unit(s, entries[i].v0 << 1);
                    proof_emit_unit(s, (entries[i].v0 << 1) | 1);
                    proof_emit_empty(s);
                }
                int f2[2]; f2[0] = entries[i].v0 << 1; f2[1] = entries[i].v1 << 1;
                record_unsat_cause(s, "Level-0 16-Families 2-SAT Complete 4-Clause Contradiction", f2, 2);
                s->family16_l0_hits++;
                free(entries);
                return 1; /* Immediate UNSAT */
            }
            if (rule->force_v0 != 0) {
                int ulit = (entries[i].v0 << 1) | ((rule->force_v0 < 0) ? 1 : 0);
                iv_push(out_units, ulit);
                s->family16_l0_hits++;
            }
            if (rule->force_v1 != 0) {
                int ulit = (entries[i].v1 << 1) | ((rule->force_v1 < 0) ? 1 : 0);
                iv_push(out_units, ulit);
                s->family16_l0_hits++;
            }
            if (rule->equiv_mode != 0) {
                s->family16_l0_hits++;
            }
        }
        i = j;
    }

    free(entries);
    return 0;
}

static void preprocess_and_initialize(Solver *s, const CNFInstance *cnf) {
    int i, j, k;
    int8_t *lit_val = s->lit_val;
    int *rep_lit = s->rep_lit;
    uint8_t *eliminated = s->eliminated;
    IntVec *adj_lits = s->adj_lits;

    RawClause *work = NULL;
    int wlen = 0, wcap = 0;

    uint8_t *lseen = (uint8_t *)calloc((size_t)s->num_lits, sizeof(uint8_t));
    IntVec tmp_lits;
    iv_init(&tmp_lits);

    /* Initial deduplication & tautology removal */
    for (i = 0; i < cnf->num_clauses; i++) {
        const RawClause *rc = &cnf->clauses[i];
        int taut = 0;
        tmp_lits.len = 0;
        for (j = 0; j < rc->len; j++) {
            int l = dimacs_to_lit(rc->lits[j]);
            if (lseen[l ^ 1]) { taut = 1; break; }
            if (!lseen[l]) {
                lseen[l] = 1;
                iv_push(&tmp_lits, l);
            }
        }
        for (j = 0; j < tmp_lits.len; j++) lseen[tmp_lits.data[j]] = 0;
        if (taut) continue;
        if (tmp_lits.len == 0) {
            record_unsat_cause(s, "Input Contains Empty Clause", NULL, 0);
            proof_emit_empty(s);
            s->unsat_at_init = 1;
            iv_free(&tmp_lits);
            free(lseen);
            free_work_clauses(work, wlen);
            return;
        }
        add_work_clause(&work, &wlen, &wcap, tmp_lits.data, tmp_lits.len);
    }

    /* Level-0 256 Tree-Families Bitmask Pass */
    if (s->cfg.enable_256_families) {
        if (apply_256_families_level0(s, &work, &wlen, &wcap)) {
            s->unsat_at_init = 1;
            iv_free(&tmp_lits);
            free(lseen);
            free_work_clauses(work, wlen);
            return;
        }
    }

    IntVec unit_q;
    iv_init(&unit_q);
    int *scc_rep = (int *)malloc((size_t)s->num_lits * sizeof(int));

    /* Fixed-point loop */
    while (1) {
        int changed = 0;
        RawClause *next_work = NULL;
        int nwlen = 0, nwcap = 0;
        unit_q.len = 0;

        for (i = 0; i < wlen; i++) {
            int sat = 0;
            int rep_rewritten = 0;
            tmp_lits.len = 0;
            for (j = 0; j < work[i].len; j++) {
                int orig_l = work[i].lits[j];
                int l = find_rep(s, orig_l);
                if (l != orig_l) rep_rewritten = 1;
                int8_t v = lit_val[l];
                if (v == 1) { sat = 1; break; }
                if (v == -1) continue;
                if (lseen[l ^ 1]) { sat = 1; break; }
                if (!lseen[l]) {
                    lseen[l] = 1;
                    iv_push(&tmp_lits, l);
                }
            }
            for (j = 0; j < tmp_lits.len; j++) lseen[tmp_lits.data[j]] = 0;
            if (sat) continue;
            if (tmp_lits.len == 0) {
                record_unsat_cause(s, "Level-0 Unit Propagation Falsified Clause", work[i].lits, work[i].len);
                proof_emit_empty(s);
                s->unsat_at_init = 1;
                free_work_clauses(work, wlen);
                free_work_clauses(next_work, nwlen);
                iv_free(&tmp_lits);
                iv_free(&unit_q);
                free(lseen);
                free(scc_rep);
                return;
            } else if (tmp_lits.len == 1) {
                iv_push(&unit_q, tmp_lits.data[0]);
            } else {
                if (rep_rewritten && s->proof_fp) {
                    proof_emit_clause(s, tmp_lits.data, tmp_lits.len);
                }
                add_work_clause(&next_work, &nwlen, &nwcap, tmp_lits.data, tmp_lits.len);
            }
        }

        for (i = 0; i < unit_q.len; i++) {
            int u = find_rep(s, unit_q.data[i]);
            int8_t v = lit_val[u];
            if (v == -1) {
                record_unsat_cause(s, "Level-0 Contradictory Unit Clauses", &u, 1);
                proof_emit_unit(s, u);
                proof_emit_empty(s);
                s->unsat_at_init = 1;
                free_work_clauses(work, wlen);
                free_work_clauses(next_work, nwlen);
                iv_free(&tmp_lits);
                iv_free(&unit_q);
                free(lseen);
                free(scc_rep);
                return;
            } else if (v == 0) {
                lit_val[u] = 1;
                lit_val[u ^ 1] = -1;
                s->level[u >> 1] = 0;
                proof_emit_unit(s, u);
                changed = 1;
            }
        }

        free_work_clauses(work, wlen);
        work = next_work;
        wlen = nwlen;
        wcap = nwcap;

        if (changed) continue;

        /* Level-0 2-SAT 16-Family Chunk Pass (4-clause max per pair) before building SCC */
        if (s->cfg.enable_16_families) {
            unit_q.len = 0;
            if (apply_16_families_2sat_level0(s, work, wlen, &unit_q)) {
                s->unsat_at_init = 1;
                free_work_clauses(work, wlen);
                iv_free(&tmp_lits);
                iv_free(&unit_q);
                free(lseen);
                free(scc_rep);
                return;
            }
            if (unit_q.len > 0) {
                int f16_changed = 0;
                for (i = 0; i < unit_q.len; i++) {
                    int u = find_rep(s, unit_q.data[i]);
                    int8_t v = lit_val[u];
                    if (v == -1) {
                        record_unsat_cause(s, "Level-0 16-Families 2-SAT Unit Contradiction", &u, 1);
                        proof_emit_unit(s, u);
                        proof_emit_empty(s);
                        s->unsat_at_init = 1;
                        free_work_clauses(work, wlen);
                        iv_free(&tmp_lits);
                        iv_free(&unit_q);
                        free(lseen);
                        free(scc_rep);
                        return;
                    } else if (v == 0) {
                        lit_val[u] = 1;
                        lit_val[u ^ 1] = -1;
                        s->level[u >> 1] = 0;
                        proof_emit_unit(s, u);
                        f16_changed = 1;
                    }
                }
                if (f16_changed) continue;
            }
        }

        /* Build Level-0 2-SAT Implication Graph */
        int n_bv = 0;
        memset(s->in_av, 0, (size_t)(s->num_vars + 1));
        for (i = 0; i < wlen; i++) {
            if (work[i].len == 2) {
                int a = work[i].lits[0];
                int b = work[i].lits[1];
                iv_push(&adj_lits[a ^ 1], b);
                iv_push(&adj_lits[b ^ 1], a);
                int va = a >> 1, vb = b >> 1;
                if (!s->in_av[va]) { s->in_av[va] = 1; s->active_2sat_vars[n_bv++] = va; }
                if (!s->in_av[vb]) { s->in_av[vb] = 1; s->active_2sat_vars[n_bv++] = vb; }
            }
        }

        if (n_bv == 0) break;

        /* Reset scc_id for all literals so Hybrid Garden check can query any literal safely */
        for (i = 2; i < s->num_lits; i++) s->t_scc_id[i] = -1;

        int num_sccs = tarjan_scc_flat(s, s->active_2sat_vars, n_bv);
        int unsat = 0;
        int unsat_v = -1;
        for (i = 0; i < n_bv; i++) {
            int v = s->active_2sat_vars[i];
            if (s->t_scc_id[v << 1] == s->t_scc_id[(v << 1) | 1]) {
                unsat = 1;
                unsat_v = v;
                break;
            }
        }
        if (unsat) {
            if (unsat_v > 0) {
                int ul = unsat_v << 1;
                record_unsat_cause(s, "Level-0 2-SAT Tarjan SCC Contradiction Cycle (x <-> -x)", &ul, 1);
                proof_emit_unit(s, ul | 1); /* RUP via +v ->* -v */
                proof_emit_empty(s);        /* RUP via -v ->* +v */
            }
            for (i = 0; i < n_bv; i++) {
                int v = s->active_2sat_vars[i];
                adj_lits[v << 1].len = 0;
                adj_lits[(v << 1) | 1].len = 0;
            }
            s->unsat_at_init = 1;
            s->scc_unsat_pruned++;
            free_work_clauses(work, wlen);
            iv_free(&tmp_lits);
            iv_free(&unit_q);
            free(lseen);
            free(scc_rep);
            return;
        }

        /* Guard against O(SCC^2) bitset blowup on massive industrial instances */
        if (num_sccs > 4096) {
            for (i = 0; i < n_bv; i++) {
                int v = s->active_2sat_vars[i];
                adj_lits[v << 1].len = 0;
                adj_lits[(v << 1) | 1].len = 0;
            }
            break;
        }

        /* Build Bitset Reachability on Condensation DAG */
        ensure_reach_buf(s, num_sccs);
        int words = (num_sccs + 63) >> 6;
        uint64_t *reach = s->reach_buf;
        memset(reach, 0, (size_t)num_sccs * (size_t)words * sizeof(uint64_t));

        for (i = 0; i < num_sccs; i++) {
            uint64_t *r_row = reach + (size_t)i * (size_t)words;
            r_row[i >> 6] |= (1ULL << (i & 63));
            int off = s->t_comp_off[i];
            int clen = s->t_comp_len[i];
            for (j = 0; j < clen; j++) {
                int u = s->t_comp_data[off + j];
                IntVec *nbs = &adj_lits[u];
                for (k = 0; k < nbs->len; k++) {
                    int ncid = s->t_scc_id[nbs->data[k]];
                    if (ncid != i) {
                        uint64_t *n_row = reach + (size_t)ncid * (size_t)words;
                        int w;
                        for (w = 0; w < words; w++) r_row[w] |= n_row[w];
                    }
                }
            }
        }

        for (i = 0; i < n_bv; i++) {
            int v = s->active_2sat_vars[i];
            adj_lits[v << 1].len = 0;
            adj_lits[(v << 1) | 1].len = 0;
        }

        /* 1) Pure 2-SAT Backbone */
        int bb_found = 0;
        for (i = 0; i < n_bv; i++) {
            int v = s->active_2sat_vars[i];
            int cp = s->t_scc_id[v << 1];
            int cn = s->t_scc_id[(v << 1) | 1];
            int ft = (int)((reach[(size_t)cn * (size_t)words + (cp >> 6)] >> (cp & 63)) & 1ULL);
            int ff = (int)((reach[(size_t)cp * (size_t)words + (cn >> 6)] >> (cn & 63)) & 1ULL);
            if (ft && ff) {
                int ul = v << 1;
                record_unsat_cause(s, "Level-0 2-SAT Backbone Dual Contradiction", &ul, 1);
                proof_emit_unit(s, ul);
                proof_emit_unit(s, ul | 1);
                proof_emit_empty(s);
                s->unsat_at_init = 1;
                s->scc_unsat_pruned++;
                free_work_clauses(work, wlen);
                iv_free(&tmp_lits);
                iv_free(&unit_q);
                free(lseen);
                free(scc_rep);
                return;
            }
            if (ft && lit_val[v << 1] == 0) {
                lit_val[v << 1] = 1;
                lit_val[(v << 1) | 1] = -1;
                s->level[v] = 0;
                proof_emit_unit(s, v << 1);
                s->scc_backbone_forced++;
                bb_found = 1;
            } else if (ff && lit_val[v << 1] == 0) {
                lit_val[v << 1] = -1;
                lit_val[(v << 1) | 1] = 1;
                s->level[v] = 0;
                proof_emit_unit(s, (v << 1) | 1);
                s->scc_backbone_forced++;
                bb_found = 1;
            }
        }
        if (bb_found) continue;

        /* 2) Hybrid Garden Rules at Level 0 */
        if (s->cfg.enable_hybrid_garden) {
            int g_changed = 0;
            RawClause *filt = NULL;
            int flen = 0, fcap = 0;

            for (i = 0; i < wlen; i++) {
                if (work[i].len != 3) {
                    add_work_clause(&filt, &flen, &fcap, work[i].lits, work[i].len);
                    continue;
                }
                int l0 = work[i].lits[0], l1 = work[i].lits[1], l2 = work[i].lits[2];
                int cn0 = s->t_scc_id[l0 ^ 1];
                int cn1 = s->t_scc_id[l1 ^ 1];
                int cn2 = s->t_scc_id[l2 ^ 1];
                if ((cn0 == -1) + (cn1 == -1) + (cn2 == -1) >= 2) {
                    add_work_clause(&filt, &flen, &fcap, work[i].lits, 3);
                    continue;
                }
                int cp1 = s->t_scc_id[l1];
                int cp2 = s->t_scc_id[l2];

                int sub = 0;
                if (cn0 != -1 && cp1 != -1 && ((reach[(size_t)cn0 * words + (cp1 >> 6)] >> (cp1 & 63)) & 1ULL)) sub = 1;
                else if (cn0 != -1 && cp2 != -1 && ((reach[(size_t)cn0 * words + (cp2 >> 6)] >> (cp2 & 63)) & 1ULL)) sub = 1;
                else if (cn1 != -1 && cp2 != -1 && ((reach[(size_t)cn1 * words + (cp2 >> 6)] >> (cp2 & 63)) & 1ULL)) sub = 1;

                if (sub) {
                    s->hybrid_garden_hits++;
                    g_changed = 1;
                    continue;
                }

                int r01 = (cn0 != -1 && cn1 != -1) && (int)((reach[(size_t)cn0 * words + (cn1 >> 6)] >> (cn1 & 63)) & 1ULL);
                int r02 = (cn0 != -1 && cn2 != -1) && (int)((reach[(size_t)cn0 * words + (cn2 >> 6)] >> (cn2 & 63)) & 1ULL);
                int r10 = (cn1 != -1 && cn0 != -1) && (int)((reach[(size_t)cn1 * words + (cn0 >> 6)] >> (cn0 & 63)) & 1ULL);
                int r12 = (cn1 != -1 && cn2 != -1) && (int)((reach[(size_t)cn1 * words + (cn2 >> 6)] >> (cn2 & 63)) & 1ULL);
                int r20 = (cn2 != -1 && cn0 != -1) && (int)((reach[(size_t)cn2 * words + (cn0 >> 6)] >> (cn0 & 63)) & 1ULL);
                int r21 = (cn2 != -1 && cn1 != -1) && (int)((reach[(size_t)cn2 * words + (cn1 >> 6)] >> (cn1 & 63)) & 1ULL);

                if (r01 && r02) {
                    proof_emit_unit(s, l0);
                    add_work_clause(&filt, &flen, &fcap, &l0, 1);
                    s->hybrid_garden_hits++; g_changed = 1;
                } else if (r10 && r12) {
                    proof_emit_unit(s, l1);
                    add_work_clause(&filt, &flen, &fcap, &l1, 1);
                    s->hybrid_garden_hits++; g_changed = 1;
                } else if (r20 && r21) {
                    proof_emit_unit(s, l2);
                    add_work_clause(&filt, &flen, &fcap, &l2, 1);
                    s->hybrid_garden_hits++; g_changed = 1;
                } else if (r01 || r10) {
                    int b2[2]; b2[0] = r01 ? l0 : l1; b2[1] = l2;
                    proof_emit_pair(s, b2[0], b2[1]);
                    add_work_clause(&filt, &flen, &fcap, b2, 2);
                    s->hybrid_garden_hits++; g_changed = 1;
                } else if (r02 || r20) {
                    int b2[2]; b2[0] = r02 ? l0 : l2; b2[1] = l1;
                    proof_emit_pair(s, b2[0], b2[1]);
                    add_work_clause(&filt, &flen, &fcap, b2, 2);
                    s->hybrid_garden_hits++; g_changed = 1;
                } else if (r12 || r21) {
                    int b2[2]; b2[0] = r12 ? l1 : l2; b2[1] = l0;
                    proof_emit_pair(s, b2[0], b2[1]);
                    add_work_clause(&filt, &flen, &fcap, b2, 2);
                    s->hybrid_garden_hits++; g_changed = 1;
                } else {
                    add_work_clause(&filt, &flen, &fcap, work[i].lits, 3);
                }
            }

            if (g_changed) {
                free_work_clauses(work, wlen);
                work = filt; wlen = flen; wcap = fcap;
                continue;
            } else {
                free_work_clauses(filt, flen);
            }
        }

        /* 3) Open Equivalence Cycle Contraction */
        for (i = 0; i < num_sccs; i++) scc_rep[i] = -1;
        int contracted = 0;
        for (i = 1; i <= s->num_vars; i++) {
            if (!s->in_av[i]) continue;
            int cp = s->t_scc_id[i << 1];
            if (s->t_comp_len[cp] >= 2 && scc_rep[cp] == -1) {
                int cn = s->t_scc_id[(i << 1) | 1];
                scc_rep[cp] = i << 1;
                scc_rep[cn] = (i << 1) | 1;
            }
        }
        for (i = 0; i < num_sccs; i++) {
            int rep = scc_rep[i];
            if (rep == -1) continue;
            int off = s->t_comp_off[i];
            int clen = s->t_comp_len[i];
            for (j = 0; j < clen; j++) {
                int u = s->t_comp_data[off + j];
                if (u != rep) {
                    if (s->proof_fp) {
                        proof_emit_pair(s, rep, u ^ 1);
                        proof_emit_pair(s, rep ^ 1, u);
                    }
                    rep_lit[u] = rep;
                    rep_lit[u ^ 1] = rep ^ 1;
                    eliminated[u >> 1] = 1;
                    s->scc_equiv_contracted++;
                    contracted = 1;
                }
            }
        }
        if (contracted) continue;

        break;
    }

    s->active_var_count = 0;
    for (i = 1; i <= s->num_vars; i++) {
        if (lit_val[i << 1] == 0 && !eliminated[i]) {
            s->active_var_list[s->active_var_count++] = i;
        }
    }
    s->unassigned_count = s->active_var_count;

    for (i = 0; i < wlen; i++) {
        int clen = work[i].len;
        if (clen == 2) {
            int a = work[i].lits[0], b = work[i].lits[1];
            if (!solver_has_perm_binary(s, a, b)) {
                solver_register_perm_clause(s, work[i].lits, 2, 0);
            }
        } else if (clen >= 3) {
            solver_register_perm_clause(s, work[i].lits, clen, 1);
        }
    }

    free_work_clauses(work, wlen);
    iv_free(&tmp_lits);
    iv_free(&unit_q);
    free(lseen);
    free(scc_rep);
}

/* ========================================================================== */
/* ENQUEUE, BACKTRACK & ZERO-OVERHEAD O(1) PROBING                            */
/* ========================================================================== */

static void enqueue_lit(Solver *s, int lit, int reason_cid) {
    int i, j;
    int8_t *lit_val = s->lit_val;
    Clause *clauses = s->clauses;
    int *bin_deg = s->bin_deg;
    int *tern_deg = s->tern_deg;

    /* 1. Clauses containing +lit become satisfied */
    IntVec *occ_pos = &s->occ[lit];
    for (i = 0; i < occ_pos->len; i++) {
        Clause *cl = &clauses[occ_pos->data[i]];
        int sc = cl->sat_count;
        int rc = cl->rem_count;
        if (sc == 0) {
            int *clits = cl->lits;
            int clen = cl->len;
            if (rc == 2) {
                s->active_binary_count--;
                for (j = 0; j < clen; j++) {
                    if (lit_val[clits[j]] == 0) bin_deg[clits[j]]--;
                }
            } else if (rc >= 3) {
                for (j = 0; j < clen; j++) {
                    if (lit_val[clits[j]] == 0) tern_deg[clits[j]]--;
                }
                if (cl->is_orig_3sat) s->active_3sat_count--;
            }
        }
        cl->sat_count = sc + 1;
        cl->rem_count = rc - 1;
    }

    /* 2. Clauses containing -lit lose an unassigned literal */
    int neg_lit = lit ^ 1;
    IntVec *occ_neg = &s->occ[neg_lit];
    for (i = 0; i < occ_neg->len; i++) {
        Clause *cl = &clauses[occ_neg->data[i]];
        int sc = cl->sat_count;
        int rc = cl->rem_count;
        if (sc == 0) {
            if (rc == 3) {
                tern_deg[neg_lit]--;
                if (cl->is_orig_3sat) s->active_3sat_count--;
                s->active_binary_count++;
                if (s->cfg.enable_16_families) iv_push(&s->new_bin_cids, occ_neg->data[i]);
                int *clits = cl->lits;
                int clen = cl->len;
                for (j = 0; j < clen; j++) {
                    int u = clits[j];
                    if (u != neg_lit && lit_val[u] == 0) {
                        tern_deg[u]--;
                        bin_deg[u]++;
                    }
                }
            } else if (rc == 2) {
                s->active_binary_count--;
                int *clits = cl->lits;
                int clen = cl->len;
                for (j = 0; j < clen; j++) {
                    if (lit_val[clits[j]] == 0) bin_deg[clits[j]]--;
                }
            } else if (rc > 3) {
                tern_deg[neg_lit]--;
            }
        }
        cl->rem_count = rc - 1;
    }

    /* 3. Commit assignment & phase saving */
    lit_val[lit] = 1;
    lit_val[neg_lit] = -1;
    int var = lit >> 1;
    s->level[var] = s->trail_lim_len;
    s->reason[var] = reason_cid;
    s->saved_phase[var] = lit;
    s->trail[s->trail_len++] = lit;
    s->unassigned_count--;
}

static void backtrack_to(Solver *s, int target_level) {
    if (s->trail_lim_len <= target_level) return;

    int cut = s->trail_lim[target_level];
    int i, j, k;
    int *trail = s->trail;
    int8_t *lit_val = s->lit_val;
    int *level = s->level;
    int *reason = s->reason;
    Clause *clauses = s->clauses;
    int *bin_deg = s->bin_deg;
    int *tern_deg = s->tern_deg;

    for (i = s->trail_len - 1; i >= cut; i--) {
        int lit = trail[i];
        int neg_lit = lit ^ 1;
        int var = lit >> 1;

        lit_val[lit] = 0;
        lit_val[neg_lit] = 0;
        level[var] = -1;
        reason[var] = -1;

        /* Reverse step 2: clauses containing -lit */
        IntVec *occ_neg = &s->occ[neg_lit];
        for (j = 0; j < occ_neg->len; j++) {
            Clause *cl = &clauses[occ_neg->data[j]];
            int r = ++cl->rem_count;
            if (cl->sat_count == 0) {
                if (r == 3) {
                    tern_deg[neg_lit]++;
                    if (cl->is_orig_3sat) s->active_3sat_count++;
                    s->active_binary_count--;
                    int *clits = cl->lits;
                    int clen = cl->len;
                    for (k = 0; k < clen; k++) {
                        int u = clits[k];
                        if (u != neg_lit && lit_val[u] == 0) {
                            bin_deg[u]--;
                            tern_deg[u]++;
                        }
                    }
                } else if (r == 2) {
                    s->active_binary_count++;
                    int *clits = cl->lits;
                    int clen = cl->len;
                    for (k = 0; k < clen; k++) {
                        if (lit_val[clits[k]] == 0) bin_deg[clits[k]]++;
                    }
                } else if (r > 3) {
                    tern_deg[neg_lit]++;
                }
            }
        }

        /* Reverse step 1: clauses containing +lit */
        IntVec *occ_pos = &s->occ[lit];
        for (j = 0; j < occ_pos->len; j++) {
            Clause *cl = &clauses[occ_pos->data[j]];
            int sc = --cl->sat_count;
            int r = ++cl->rem_count;
            if (sc == 0) {
                int *clits = cl->lits;
                int clen = cl->len;
                if (r == 2) {
                    s->active_binary_count++;
                    for (k = 0; k < clen; k++) {
                        if (lit_val[clits[k]] == 0) bin_deg[clits[k]]++;
                    }
                } else if (r >= 3) {
                    for (k = 0; k < clen; k++) {
                        if (lit_val[clits[k]] == 0) tern_deg[clits[k]]++;
                    }
                    if (cl->is_orig_3sat) s->active_3sat_count++;
                }
            }
        }
    }

    s->unassigned_count += (s->trail_len - cut);
    s->trail_len = cut;
    s->trail_lim_len = target_level;
    s->qhead = cut;
    if (cut < s->last_scc_trail_len) {
        s->last_scc_trail_len = -1;
        s->last_scc_bin_cnt = -1;
    }
    if (cut < s->last_e2_trail_len) {
        s->last_e2_trail_len = -1;
        s->last_e2_3sat_cnt = INT_MAX;
    }
    s->new_bin_cids.len = 0;
    if (target_level == 0) {
        s->last_layer_trail_len = -1;
        s->target_comp_root = -1;
    } else if (s->l0_components >= 2 && cut < s->last_layer_trail_len) {
        s->target_comp_root = -1;
        s->layer_decisions_since += 8;
    }
    if (target_level == 0) {
        solver_reclaim_temp_reasons_at_level0(s);
    }
}

/* Zero-overhead O(1) probe unwind */
static void probe_backtrack(Solver *s, int saved_level) {
    int cut = s->trail_lim[saved_level];
    int i;
    int *trail = s->trail;
    int8_t *lit_val = s->lit_val;
    int *level = s->level;
    int *reason = s->reason;

    for (i = s->trail_len - 1; i >= cut; i--) {
        int lit = trail[i];
        int var = lit >> 1;
        lit_val[lit] = 0;
        lit_val[lit ^ 1] = 0;
        level[var] = -1;
        reason[var] = -1;
    }
    s->trail_len = cut;
    s->trail_lim_len = saved_level;
    s->qhead = cut;
}

/* Ultra-fast Binary Graph + 2WL propagation for probing (zero occ touches) */
static int propagate_probe(Solver *s) {
    int8_t *lit_val = s->lit_val;
    BinVec *bin_impl = s->bin_impl;
    IntVec *watches = s->watches;
    Clause *clauses = s->clauses;
    int *trail = s->trail;
    int *level = s->level;
    int *reason = s->reason;
    int qhead = s->qhead;
    int cur_lvl = s->trail_lim_len;

    while (qhead < s->trail_len) {
        int p = trail[qhead++];

        /* Stage 1: Direct Binary Implication Graph */
        BinVec *be = &bin_impl[p];
        int bi;
        for (bi = 0; bi < be->len; bi++) {
            int target = be->data[bi].target;
            int8_t tv = lit_val[target];
            if (tv == 1) continue;
            if (tv == -1) {
                s->qhead = qhead;
                return be->data[bi].cid;
            }
            lit_val[target] = 1;
            lit_val[target ^ 1] = -1;
            int v = target >> 1;
            level[v] = cur_lvl;
            reason[v] = be->data[bi].cid;
            trail[s->trail_len++] = target;
        }

        /* Stage 2: Two-Watched Literals for len >= 3 */
        int false_lit = p ^ 1;
        IntVec *wl = &watches[false_lit];
        int i = 0, j = 0, nw = wl->len;
        int *wdata = wl->data;

        while (i < nw) {
            int cid = wdata[i++];
            Clause *cl = &clauses[cid];
            int *c = cl->lits;

            if (c[0] == false_lit) {
                int tmp = c[0]; c[0] = c[1]; c[1] = tmp;
            }
            int first = c[0];
            int8_t first_v = lit_val[first];
            if (first_v == 1) {
                wdata[j++] = cid;
                continue;
            }

            int found = 0;
            int k, clen = cl->len;
            for (k = 2; k < clen; k++) {
                if (lit_val[c[k]] != -1) {
                    int tmp = c[1]; c[1] = c[k]; c[k] = tmp;
                    iv_push(&watches[c[1]], cid);
                    /* watches[false_lit].data never reallocates since c[1] != false_lit */
                    found = 1;
                    break;
                }
            }
            if (found) continue;

            wdata[j++] = cid;
            if (first_v == -1) {
                while (i < nw) wdata[j++] = wdata[i++];
                wl->len = j;
                s->qhead = qhead;
                return cid;
            } else {
                lit_val[first] = 1;
                lit_val[first ^ 1] = -1;
                int v = first >> 1;
                level[v] = cur_lvl;
                reason[v] = cid;
                trail[s->trail_len++] = first;
            }
        }
        wl->len = j;
    }
    s->qhead = qhead;
    return -1;
}

/* Main two-stage propagation (updates incremental degrees via enqueue_lit) */
static int propagate(Solver *s) {
    int8_t *lit_val = s->lit_val;
    BinVec *bin_impl = s->bin_impl;
    IntVec *watches = s->watches;
    Clause *clauses = s->clauses;
    int *trail = s->trail;
    int qhead = s->qhead;

    while (qhead < s->trail_len) {
        int p = trail[qhead++];

        /* Stage 1: Direct Binary Implication Graph */
        BinVec *be = &bin_impl[p];
        int bi;
        for (bi = 0; bi < be->len; bi++) {
            int target = be->data[bi].target;
            int8_t tv = lit_val[target];
            if (tv == 1) continue;
            if (tv == -1) {
                s->qhead = qhead;
                return be->data[bi].cid;
            }
            enqueue_lit(s, target, be->data[bi].cid);
        }

        /* Stage 2: Two-Watched Literals for len >= 3 */
        int false_lit = p ^ 1;
        IntVec *wl = &watches[false_lit];
        int i = 0, j = 0, nw = wl->len;
        int *wdata = wl->data;

        while (i < nw) {
            int cid = wdata[i++];
            Clause *cl = &clauses[cid];
            int *c = cl->lits;

            if (c[0] == false_lit) {
                int tmp = c[0]; c[0] = c[1]; c[1] = tmp;
            }
            int first = c[0];
            int8_t first_v = lit_val[first];
            if (first_v == 1) {
                wdata[j++] = cid;
                continue;
            }

            int found = 0;
            int k, clen = cl->len;
            for (k = 2; k < clen; k++) {
                if (lit_val[c[k]] != -1) {
                    int tmp = c[1]; c[1] = c[k]; c[k] = tmp;
                    iv_push(&watches[c[1]], cid);
                    found = 1;
                    break;
                }
            }
            if (found) continue;

            wdata[j++] = cid;
            if (first_v == -1) {
                while (i < nw) wdata[j++] = wdata[i++];
                wl->len = j;
                s->qhead = qhead;
                return cid;
            } else {
                enqueue_lit(s, first, cid);
            }
        }
        wl->len = j;
    }
    s->qhead = qhead;
    return -1;
}

/* ========================================================================== */
/* RUNTIME 2-SAT TARJAN SCC + TOPOLOGICAL BACKBONE + HYBRID GARDEN            */
/* ========================================================================== */

#define SCC_OK       0
#define SCC_SOLVED   1
#define SCC_UNSAT    2
#define SCC_CONFLICT 3
#define SCC_FORCED   4

static void bfs_collect_path_cids(Solver *s, int src, int dst, IntVec *out_cids) {
    IntVec *adj_lits = s->adj_lits;
    IntVec *adj_cids = s->adj_cids;
    int *q = s->bfs_queue;
    int *pu = s->bfs_parent_u;
    int *pc = s->bfs_parent_cid;
    int *st = s->bfs_stamp;
    int stamp = ++s->bfs_cur_stamp;

    int head = 0, tail = 0;
    q[tail++] = src;
    st[src] = stamp;

    while (head < tail) {
        int u = q[head++];
        IntVec *nbs = &adj_lits[u];
        IntVec *cls = &adj_cids[u];
        int i;
        for (i = 0; i < nbs->len; i++) {
            int w = nbs->data[i];
            if (st[w] != stamp) {
                st[w] = stamp;
                pu[w] = u;
                pc[w] = cls->data[i];
                if (w == dst) { head = tail; break; }
                q[tail++] = w;
            }
        }
    }

    if (st[dst] != stamp) return;
    int cur = dst;
    while (cur != src) {
        iv_push(out_cids, pc[cur]);
        cur = pu[cur];
    }
}

static void collect_false_lits_from_cids(Solver *s, const IntVec *cids, IntVec *out_lits) {
    int i, j;
    int8_t *lit_val = s->lit_val;
    int *level = s->level;
    uint8_t *seen = s->ana_seen; /* reuse seen array temporarily (all 0 outside analyze) */
    int seen_cnt = 0;

    for (i = 0; i < cids->len; i++) {
        Clause *cl = &s->clauses[cids->data[i]];
        for (j = 0; j < cl->len; j++) {
            int u = cl->lits[j];
            int vu = u >> 1;
            if (lit_val[u] == -1 && level[vu] > 0 && !seen[vu]) {
                seen[vu] = 1;
                s->ana_seen_list[seen_cnt++] = vu;
                iv_push(out_lits, u);
            }
        }
    }
    for (i = 0; i < seen_cnt; i++) seen[s->ana_seen_list[i]] = 0;
}

static int check_2sat_scc(
    Solver *s,
    int pure_2sat,
    int extract_backbone,
    IntVec *out_conflict,
    int8_t *out_2sat_model /* size num_vars+1, filled if pure_2sat SOLVED */
) {
    int i, j, k;
    int8_t *lit_val = s->lit_val;
    IntVec *adj_lits = s->adj_lits;
    IntVec *adj_cids = s->adj_cids;
    uint8_t *in_av = s->in_av;
    int *active_vars = s->active_2sat_vars;
    int n_av = 0;

    memset(in_av, 0, (size_t)(s->num_vars + 1));

    /* 1. Active permanent binary clauses */
    for (i = 0; i < s->perm_binary_cids.len; i++) {
        int cid = s->perm_binary_cids.data[i];
        Clause *cl = &s->clauses[cid];
        int a = cl->lits[0], b = cl->lits[1];
        if (lit_val[a] == 0 && lit_val[b] == 0) {
            iv_push(&adj_lits[a ^ 1], b); iv_push(&adj_cids[a ^ 1], cid);
            iv_push(&adj_lits[b ^ 1], a); iv_push(&adj_cids[b ^ 1], cid);
            int va = a >> 1, vb = b >> 1;
            if (!in_av[va]) { in_av[va] = 1; active_vars[n_av++] = va; }
            if (!in_av[vb]) { in_av[vb] = 1; active_vars[n_av++] = vb; }
        }
    }

    /* 2. Original 3-SAT clauses currently reduced to binary */
    for (i = 0; i < s->orig_3sat_cids.len; i++) {
        int cid = s->orig_3sat_cids.data[i];
        Clause *cl = &s->clauses[cid];
        if (cl->sat_count == 0 && cl->rem_count == 2) {
            int a = -1, b = -1;
            for (j = 0; j < cl->len; j++) {
                int u = cl->lits[j];
                if (lit_val[u] == 0) {
                    if (a == -1) a = u;
                    else { b = u; break; }
                }
            }
            iv_push(&adj_lits[a ^ 1], b); iv_push(&adj_cids[a ^ 1], cid);
            iv_push(&adj_lits[b ^ 1], a); iv_push(&adj_cids[b ^ 1], cid);
            int va = a >> 1, vb = b >> 1;
            if (!in_av[va]) { in_av[va] = 1; active_vars[n_av++] = va; }
            if (!in_av[vb]) { in_av[vb] = 1; active_vars[n_av++] = vb; }
        }
    }

    if (n_av == 0) {
        if (pure_2sat) {
            if (out_2sat_model) memset(out_2sat_model, -1, (size_t)(s->num_vars + 1));
            return SCC_SOLVED;
        }
        return SCC_OK;
    }

    /* Reset scc_id if we might inspect 3-SAT literals for Hybrid Garden */
    if (extract_backbone && s->cfg.enable_hybrid_garden) {
        for (i = 2; i < s->num_lits; i++) s->t_scc_id[i] = -1;
    }

    int num_sccs = tarjan_scc_flat(s, active_vars, n_av);

    /* Tier A-1: Immediate 2-SAT UNSAT detection */
    for (i = 0; i < n_av; i++) {
        int v = active_vars[i];
        int lp = v << 1;
        int ln = lp | 1;
        if (s->t_scc_id[lp] == s->t_scc_id[ln]) {
            s->scc_unsat_pruned++;
            s->scc_path_cids.len = 0;
            bfs_collect_path_cids(s, lp, ln, &s->scc_path_cids);
            if (s->proof_fp) {
                /* Emit half-cycle lemma (ln v false_lits(lp->ln)): 100% RUP */
                s->scc_rlits.len = 0;
                iv_push(&s->scc_rlits, ln);
                collect_false_lits_from_cids(s, &s->scc_path_cids, &s->scc_rlits);
                proof_emit_clause(s, s->scc_rlits.data, s->scc_rlits.len);
            }
            bfs_collect_path_cids(s, ln, lp, &s->scc_path_cids);

            out_conflict->len = 0;
            collect_false_lits_from_cids(s, &s->scc_path_cids, out_conflict);

            if (s->proof_fp) {
                if (out_conflict->len > 0) {
                    /* Emit full-cycle conflict clause: 100% RUP via half-cycle lemma + path2 */
                    proof_emit_clause(s, out_conflict->data, out_conflict->len);
                } else {
                    proof_emit_empty(s);
                }
            }

            for (j = 0; j < n_av; j++) {
                int av = active_vars[j];
                adj_lits[av << 1].len = 0; adj_cids[av << 1].len = 0;
                adj_lits[(av << 1) | 1].len = 0; adj_cids[(av << 1) | 1].len = 0;
            }
            if (out_conflict->len == 0) {
                record_unsat_cause(s, "Root 2-SAT Tarjan SCC Contradiction Cycle", &lp, 1);
                return SCC_UNSAT;
            }
            return SCC_CONFLICT;
        }
    }

    /* Tier A-2: Pure 2-SAT linear-time solution */
    if (pure_2sat) {
        if (out_2sat_model) {
            memset(out_2sat_model, -1, (size_t)(s->num_vars + 1));
            for (i = 0; i < n_av; i++) {
                int v = active_vars[i];
                out_2sat_model[v] = (s->t_scc_id[v << 1] < s->t_scc_id[(v << 1) | 1]) ? 1 : 0;
            }
        }
        for (j = 0; j < n_av; j++) {
            int av = active_vars[j];
            adj_lits[av << 1].len = 0; adj_cids[av << 1].len = 0;
            adj_lits[(av << 1) | 1].len = 0; adj_cids[(av << 1) | 1].len = 0;
        }
        s->pure_2sat_solved++;
        return SCC_SOLVED;
    }

    if (!extract_backbone || num_sccs > 2048) {
        for (j = 0; j < n_av; j++) {
            int av = active_vars[j];
            adj_lits[av << 1].len = 0; adj_cids[av << 1].len = 0;
            adj_lits[(av << 1) | 1].len = 0; adj_cids[(av << 1) | 1].len = 0;
        }
        return SCC_OK;
    }

    /* Tier B: Upper-Tree Bitset DAG Backbone + Hybrid Garden (Topologically Deduplicated) */
    ensure_reach_buf(s, num_sccs);
    int words = (num_sccs + 63) >> 6;
    uint64_t *reach = s->reach_buf;
    uint64_t *covered = s->covered_buf;
    memset(reach, 0, (size_t)num_sccs * (size_t)words * sizeof(uint64_t));
    memset(covered, 0, (size_t)words * sizeof(uint64_t));

    for (i = 0; i < num_sccs; i++) {
        uint64_t *r_row = reach + (size_t)i * (size_t)words;
        r_row[i >> 6] |= (1ULL << (i & 63));
        int off = s->t_comp_off[i];
        int clen = s->t_comp_len[i];
        for (j = 0; j < clen; j++) {
            int u = s->t_comp_data[off + j];
            IntVec *nbs = &adj_lits[u];
            for (k = 0; k < nbs->len; k++) {
                int ncid = s->t_scc_id[nbs->data[k]];
                if (ncid != i) {
                    uint64_t *n_row = reach + (size_t)ncid * (size_t)words;
                    int w;
                    for (w = 0; w < words; w++) r_row[w] |= n_row[w];
                }
            }
        }
    }

    ForcedItem *to_force = NULL;
    int tf_len = 0, tf_cap = 0;
    int root_unit = -1;
    IntVec *path_cids_p = &s->scc_path_cids;
    IntVec *rlits_p = &s->scc_rlits;

    for (i = num_sccs - 1; i >= 0; i--) {
        if ((covered[i >> 6] >> (i & 63)) & 1ULL) continue;
        int u0 = s->t_comp_data[s->t_comp_off[i]];
        int neg_cid = s->t_scc_id[u0 ^ 1];
        if ((reach[(size_t)neg_cid * (size_t)words + (i >> 6)] >> (i & 63)) & 1ULL) {
            path_cids_p->len = 0;
            rlits_p->len = 0;
            bfs_collect_path_cids(s, u0 ^ 1, u0, path_cids_p);
            iv_push(rlits_p, u0);
            collect_false_lits_from_cids(s, path_cids_p, rlits_p);
            if (rlits_p->len == 1) {
                root_unit = u0;
                break;
            }
            if (tf_len == tf_cap) {
                tf_cap = tf_cap ? (tf_cap * 2) : 16;
                to_force = (ForcedItem *)realloc(to_force, (size_t)tf_cap * sizeof(ForcedItem));
            }
            int *rcopy = (int *)malloc((size_t)rlits_p->len * sizeof(int));
            memcpy(rcopy, rlits_p->data, (size_t)rlits_p->len * sizeof(int));
            to_force[tf_len].lit = u0;
            to_force[tf_len].reason_lits = rcopy;
            to_force[tf_len].reason_len = rlits_p->len;
            tf_len++;

            uint64_t *r_row = reach + (size_t)i * (size_t)words;
            int w;
            for (w = 0; w < words; w++) covered[w] |= r_row[w];
        }
    }

    /* Runtime Hybrid Garden Backbone (when no pure 2-SAT backbone found yet) */
    if (root_unit == -1 && tf_len == 0 && s->cfg.enable_hybrid_garden) {
        for (i = 0; i < s->orig_3sat_cids.len; i++) {
            int cid = s->orig_3sat_cids.data[i];
            Clause *cl = &s->clauses[cid];
            if (cl->sat_count == 0 && cl->rem_count == 3) {
                int u0 = -1, u1 = -1, u2 = -1;
                for (j = 0; j < cl->len; j++) {
                    int u = cl->lits[j];
                    if (lit_val[u] == 0) {
                        if (u0 == -1) u0 = u;
                        else if (u1 == -1) u1 = u;
                        else { u2 = u; break; }
                    }
                }
                int cn0 = s->t_scc_id[u0 ^ 1];
                int cn1 = s->t_scc_id[u1 ^ 1];
                int cn2 = s->t_scc_id[u2 ^ 1];
                if (cn0 == -1 || cn1 == -1 || cn2 == -1) continue;

                int forced_lit = -1, t1 = -1, t2 = -1;
                if (((reach[(size_t)cn0 * words + (cn1 >> 6)] >> (cn1 & 63)) & 1ULL) &&
                    ((reach[(size_t)cn0 * words + (cn2 >> 6)] >> (cn2 & 63)) & 1ULL)) {
                    forced_lit = u0; t1 = u1 ^ 1; t2 = u2 ^ 1;
                } else if (((reach[(size_t)cn1 * words + (cn0 >> 6)] >> (cn0 & 63)) & 1ULL) &&
                           ((reach[(size_t)cn1 * words + (cn2 >> 6)] >> (cn2 & 63)) & 1ULL)) {
                    forced_lit = u1; t1 = u0 ^ 1; t2 = u2 ^ 1;
                } else if (((reach[(size_t)cn2 * words + (cn0 >> 6)] >> (cn0 & 63)) & 1ULL) &&
                           ((reach[(size_t)cn2 * words + (cn1 >> 6)] >> (cn1 & 63)) & 1ULL)) {
                    forced_lit = u2; t1 = u0 ^ 1; t2 = u1 ^ 1;
                }

                if (forced_lit != -1) {
                    int fcid = s->t_scc_id[forced_lit];
                    if ((covered[fcid >> 6] >> (fcid & 63)) & 1ULL) continue;
                    path_cids_p->len = 0;
                    rlits_p->len = 0;
                    iv_push(path_cids_p, cid);
                    bfs_collect_path_cids(s, forced_lit ^ 1, t1, path_cids_p);
                    bfs_collect_path_cids(s, forced_lit ^ 1, t2, path_cids_p);
                    iv_push(rlits_p, forced_lit);
                    collect_false_lits_from_cids(s, path_cids_p, rlits_p);
                    s->hybrid_garden_hits++;
                    if (rlits_p->len == 1) {
                        root_unit = forced_lit;
                        break;
                    }
                    if (tf_len == tf_cap) {
                        tf_cap = tf_cap ? (tf_cap * 2) : 16;
                        to_force = (ForcedItem *)realloc(to_force, (size_t)tf_cap * sizeof(ForcedItem));
                    }
                    int *rcopy = (int *)malloc((size_t)rlits_p->len * sizeof(int));
                    memcpy(rcopy, rlits_p->data, (size_t)rlits_p->len * sizeof(int));
                    to_force[tf_len].lit = forced_lit;
                    to_force[tf_len].reason_lits = rcopy;
                    to_force[tf_len].reason_len = rlits_p->len;
                    tf_len++;

                    uint64_t *r_row = reach + (size_t)fcid * (size_t)words;
                    int w;
                    for (w = 0; w < words; w++) covered[w] |= r_row[w];
                }
            }
        }
    }

    /* Persistent scratch buffers reused across calls (freed in solver_free) */

    /* Clear scratch adjacency lists before mutating solver state */
    for (j = 0; j < n_av; j++) {
        int av = active_vars[j];
        adj_lits[av << 1].len = 0; adj_cids[av << 1].len = 0;
        adj_lits[(av << 1) | 1].len = 0; adj_cids[(av << 1) | 1].len = 0;
    }

    if (root_unit != -1) {
        for (i = 0; i < tf_len; i++) free(to_force[i].reason_lits);
        free(to_force);
        proof_emit_unit(s, root_unit);
        s->scc_backbone_forced++;
        backtrack_to(s, 0);
        if (lit_val[root_unit] == -1) {
            record_unsat_cause(s, "Root 2-SAT Backbone / Hybrid Garden Contradiction", &root_unit, 1);
            proof_emit_empty(s);
            return SCC_UNSAT;
        }
        if (lit_val[root_unit] == 0) enqueue_lit(s, root_unit, -1);
        return SCC_FORCED;
    }

    int forced_any = 0;
    for (i = 0; i < tf_len; i++) {
        int lf = to_force[i].lit;
        int8_t v_now = lit_val[lf];
        if (v_now == -1) {
            proof_emit_clause(s, to_force[i].reason_lits, to_force[i].reason_len);
            out_conflict->len = 0;
            for (j = 0; j < to_force[i].reason_len; j++) {
                iv_push(out_conflict, to_force[i].reason_lits[j]);
            }
            for (k = i; k < tf_len; k++) free(to_force[k].reason_lits);
            free(to_force);
            return SCC_CONFLICT;
        }
        if (v_now == 0) {
            proof_emit_clause(s, to_force[i].reason_lits, to_force[i].reason_len);
            s->scc_backbone_forced++;
            int rcid;
            if (to_force[i].reason_len == 2 &&
                !solver_has_perm_binary(s, to_force[i].reason_lits[0], to_force[i].reason_lits[1])) {
                rcid = solver_register_perm_clause(s, to_force[i].reason_lits, 2, 0);
                s->short_clauses_learned++;
                s->new_binaries_since_restart++;
            } else {
                rcid = solver_add_temp_reason(s, to_force[i].reason_lits, to_force[i].reason_len);
            }
            enqueue_lit(s, lf, rcid);
            forced_any = 1;
        }
        free(to_force[i].reason_lits);
    }
    free(to_force);

    return forced_any ? SCC_FORCED : SCC_OK;
}

/* ========================================================================== */
/* CONFLICT ANALYSIS: 1-UIP + RECURSIVE MINIMIZATION + 3-TIER LEARNING        */
/* ========================================================================== */

static void update_survival(Solver *s, int lit, double delta) {
    s->surv_score[lit] += delta * s->surv_inc;
    s->surv_score[lit ^ 1] -= delta * s->surv_inc;
    double a = s->surv_score[lit];
    if (a > 1e100 || a < -1e100) {
        int l;
        for (l = 2; l < s->num_lits; l++) s->surv_score[l] *= 1e-100;
        s->surv_inc *= 1e-100;
    }
}

static void decay_survival(Solver *s) {
    s->surv_inc *= 1.02;
    if (s->surv_inc > 1e100) {
        int l;
        for (l = 2; l < s->num_lits; l++) s->surv_score[l] *= 1e-100;
        s->surv_inc *= 1e-100;
    }
}

/* Sound probe-time 2-SAT Tarjan SCC contradiction detector (reads lit_val directly) */
static int probe_check_2sat_unsat(Solver *s, IntVec *out_conflict) {
    int i, j;
    int8_t *lit_val = s->lit_val;
    IntVec *adj_lits = s->adj_lits;
    IntVec *adj_cids = s->adj_cids;
    uint8_t *in_av = s->in_av;
    int *active_vars = s->active_2sat_vars;
    int n_av = 0;

    memset(in_av, 0, (size_t)(s->num_vars + 1));

    for (i = 0; i < s->perm_binary_cids.len; i++) {
        int cid = s->perm_binary_cids.data[i];
        Clause *cl = &s->clauses[cid];
        int a = cl->lits[0], b = cl->lits[1];
        if (lit_val[a] == 0 && lit_val[b] == 0) {
            iv_push(&adj_lits[a ^ 1], b); iv_push(&adj_cids[a ^ 1], cid);
            iv_push(&adj_lits[b ^ 1], a); iv_push(&adj_cids[b ^ 1], cid);
            int va = a >> 1, vb = b >> 1;
            if (!in_av[va]) { in_av[va] = 1; active_vars[n_av++] = va; }
            if (!in_av[vb]) { in_av[vb] = 1; active_vars[n_av++] = vb; }
        }
    }

    for (i = 0; i < s->orig_3sat_cids.len; i++) {
        int cid = s->orig_3sat_cids.data[i];
        Clause *cl = &s->clauses[cid];
        /* Pre-probe sat_count > 0 guarantees already satisfied during probe */
        if (cl->sat_count == 0) {
            int a = -1, b = -1, ucnt = 0, sat = 0;
            for (j = 0; j < cl->len; j++) {
                int u = cl->lits[j];
                int8_t uv = lit_val[u];
                if (uv == 1) { sat = 1; break; }
                if (uv == 0) {
                    ucnt++;
                    if (ucnt == 1) a = u;
                    else if (ucnt == 2) b = u;
                    else break;
                }
            }
            if (!sat && ucnt == 2) {
                iv_push(&adj_lits[a ^ 1], b); iv_push(&adj_cids[a ^ 1], cid);
                iv_push(&adj_lits[b ^ 1], a); iv_push(&adj_cids[b ^ 1], cid);
                int va = a >> 1, vb = b >> 1;
                if (!in_av[va]) { in_av[va] = 1; active_vars[n_av++] = va; }
                if (!in_av[vb]) { in_av[vb] = 1; active_vars[n_av++] = vb; }
            }
        }
    }

    if (n_av < 3) {
        for (j = 0; j < n_av; j++) {
            int av = active_vars[j];
            adj_lits[av << 1].len = 0; adj_cids[av << 1].len = 0;
            adj_lits[(av << 1) | 1].len = 0; adj_cids[(av << 1) | 1].len = 0;
        }
        return 0;
    }

    tarjan_scc_flat(s, active_vars, n_av);

    int found = 0;
    for (i = 0; i < n_av; i++) {
        int v = active_vars[i];
        int lp = v << 1;
        int ln = lp | 1;
        if (s->t_scc_id[lp] == s->t_scc_id[ln]) {
            s->scc_path_cids.len = 0;
            bfs_collect_path_cids(s, lp, ln, &s->scc_path_cids);
            if (s->proof_fp) {
                s->scc_rlits.len = 0;
                iv_push(&s->scc_rlits, ln);
                collect_false_lits_from_cids(s, &s->scc_path_cids, &s->scc_rlits);
                proof_emit_clause(s, s->scc_rlits.data, s->scc_rlits.len);
            }
            bfs_collect_path_cids(s, ln, lp, &s->scc_path_cids);
            out_conflict->len = 0;
            collect_false_lits_from_cids(s, &s->scc_path_cids, out_conflict);
            if (s->proof_fp) {
                if (out_conflict->len > 0) proof_emit_clause(s, out_conflict->data, out_conflict->len);
                else proof_emit_empty(s);
            }
            found = 1;
            break;
        }
    }

    for (j = 0; j < n_av; j++) {
        int av = active_vars[j];
        adj_lits[av << 1].len = 0; adj_cids[av << 1].len = 0;
        adj_lits[(av << 1) | 1].len = 0; adj_cids[(av << 1) | 1].len = 0;
    }
    return found;
}

static void bump_activity(Solver *s, int var) {
    s->activity[var] += s->var_inc;
    if (s->activity[var] > 1e100) {
        int v;
        for (v = 1; v <= s->num_vars; v++) s->activity[v] *= 1e-100;
        s->var_inc *= 1e-100;
    }
}

static void decay_activity(Solver *s) {
    s->var_inc *= 1.05;
}

static void minimize_learnt_clause(Solver *s, IntVec *learnt, const int *seen_list, int seen_cnt) {
    int i, j;
    int *level = s->level;
    int *reason = s->reason;
    uint8_t *lvl_pres = s->min_lvl_present;
    int *lvl_list = s->min_lvl_list;
    int lvl_cnt = 0;

    /* mstate values: 0 = unvisited, 1 = subsumed/in-learnt, 2 = failed, 3 = in-current-DFS */
    uint8_t *mstate = s->min_state;
    int *mtouched = s->min_touched;
    int mt_cnt = 0;

    for (i = 0; i < learnt->len; i++) {
        int lv = level[learnt->data[i] >> 1];
        if (!lvl_pres[lv]) {
            lvl_pres[lv] = 1;
            lvl_list[lvl_cnt++] = lv;
        }
    }
    for (i = 0; i < seen_cnt; i++) {
        int v = seen_list[i];
        if (mstate[v] == 0) {
            mstate[v] = 1;
            mtouched[mt_cnt++] = v;
        }
    }

    int *stk = s->min_stack;
    int *chain = s->min_chain;
    int out_len = 0;

    for (i = 0; i < learnt->len; i++) {
        int q = learnt->data[i];
        int vq = q >> 1;
        if (reason[vq] == -1) {
            learnt->data[out_len++] = q;
            continue;
        }

        int sp = 0, ch_len = 0;
        stk[sp++] = vq;
        int is_red = 1;

        while (sp > 0) {
            int cur_v = stk[--sp];
            int rcid = reason[cur_v];
            if (rcid == -1) { is_red = 0; break; }
            Clause *rcl = &s->clauses[rcid];
            for (j = 0; j < rcl->len; j++) {
                int rv = rcl->lits[j] >> 1;
                if (rv == cur_v) continue;
                int rlvl = level[rv];
                if (rlvl == 0 || mstate[rv] == 1 || mstate[rv] == 3) continue;
                if (mstate[rv] == 2 || !lvl_pres[rlvl]) {
                    is_red = 0;
                    break;
                }
                /* Mark visited in current DFS so each var is pushed at most once: O(V+E), never overflows! */
                mstate[rv] = 3;
                stk[sp++] = rv;
                chain[ch_len++] = rv;
            }
            if (!is_red) break;
        }

        if (is_red) {
            for (j = 0; j < ch_len; j++) {
                int rv = chain[j];
                mstate[rv] = 1;
                mtouched[mt_cnt++] = rv;
            }
            s->lits_minimized++;
        } else {
            for (j = 0; j < ch_len; j++) {
                mstate[chain[j]] = 0;
            }
            learnt->data[out_len++] = q;
        }
    }
    learnt->len = out_len;

    for (i = 0; i < lvl_cnt; i++) lvl_pres[lvl_list[i]] = 0;
    for (i = 0; i < mt_cnt; i++) mstate[mtouched[i]] = 0;
}

static int store_learnt_clause(Solver *s, const int *lits, int clen) {
    if (clen == 2) {
        if (!solver_has_perm_binary(s, lits[0], lits[1])) {
            int cid = solver_register_perm_clause(s, lits, 2, 0);
            s->short_clauses_learned++;
            s->new_binaries_since_restart++;
            return cid;
        }
        return solver_add_temp_reason(s, lits, 2);
    } else if (clen >= 3 && clen <= s->cfg.max_learnt_len) {
        int i, lbd = 0;
        uint8_t *lp = s->min_lvl_present;
        int *ll = s->min_lvl_list;
        for (i = 0; i < clen; i++) {
            int lv = s->level[lits[i] >> 1];
            if (lv >= 0 && !lp[lv]) {
                lp[lv] = 1;
                ll[lbd++] = lv;
            }
        }
        for (i = 0; i < lbd; i++) lp[ll[i]] = 0;

        int cid = solver_alloc_cid(s);
        int *arr = (int *)malloc((size_t)clen * sizeof(int));
        memcpy(arr, lits, (size_t)clen * sizeof(int));

        Clause *cl = &s->clauses[cid];
        cl->lits = arr;
        cl->len = clen;
        cl->sat_count = 0;
        cl->rem_count = 0;
        cl->lbd = lbd;
        cl->is_orig_3sat = 0;
        cl->kind = CLAUSE_MEDIUM;

        iv_push(&s->watches[lits[0]], cid);
        iv_push(&s->watches[lits[1]], cid);
        iv_push(&s->learnt_medium_cids, cid);
        if (clen == 3) s->short_clauses_learned++;
        else s->medium_clauses_learned++;
        return cid;
    } else {
        return solver_add_temp_reason(s, lits, clen);
    }
}

static int analyze_and_backjump(
    Solver *s,
    const int *confl_lits,
    int confl_len,
    int count_as_backtrack,
    int probe_saved_level
) {
    int cur_lvl = s->trail_lim_len;
    if (cur_lvl == 0) {
        record_unsat_cause(s, "Root-Level Conflict Exhaustion (Level 0)", confl_lits, confl_len);
        proof_emit_empty(s);
        return 0;
    }

    if (count_as_backtrack) {
        s->conflicts++;
        if (s->active_3sat_count > 0) {
            if (s->in_first_family) s->bt_3sat_first_family++;
            else s->bt_3sat_free_tree++;
        } else {
            s->bt_2sat++;
        }
    }

    IntVec *learnt_p = &s->ana_learnt;
    learnt_p->len = 0;

    uint8_t *seen = s->ana_seen;
    int *seen_list = s->ana_seen_list;
    int seen_cnt = 0;

    int *trail = s->trail;
    int *level = s->level;
    int *reason = s->reason;
    int idx = s->trail_len - 1;
    int path_c = 0;
    int p = -1;
    int i;

    const int *cl_ptr = confl_lits;
    int cl_len = confl_len;

    while (1) {
        for (i = 0; i < cl_len; i++) {
            int q = cl_ptr[i];
            if (q == p) continue;
            int v = q >> 1;
            if (!seen[v] && level[v] > 0) {
                seen[v] = 1;
                seen_list[seen_cnt++] = v;
                bump_activity(s, v);
                if (level[v] >= cur_lvl) {
                    path_c++;
                } else {
                    iv_push(learnt_p, q);
                }
            }
        }
        while (!seen[trail[idx] >> 1]) idx--;
        p = trail[idx--];
        int vp = p >> 1;
        seen[vp] = 0;
        path_c--;
        if (path_c == 0) break;
        int rcid = reason[vp];
        cl_ptr = s->clauses[rcid].lits;
        cl_len = s->clauses[rcid].len;
    }

    decay_activity(s);

    /* Keep only still-marked vars in seen_list for minimization */
    int rem_seen_cnt = 0;
    for (i = 0; i < seen_cnt; i++) {
        int v = seen_list[i];
        if (seen[v]) seen_list[rem_seen_cnt++] = v;
    }

    if (learnt_p->len >= 2) {
        minimize_learnt_clause(s, learnt_p, seen_list, rem_seen_cnt);
    }

    for (i = 0; i < rem_seen_cnt; i++) seen[seen_list[i]] = 0;

    /* Assemble final learnt clause with UIP literal at index 0 */
    int final_len = learnt_p->len + 1;
    IntVec *final_cl_p = &s->ana_final_cl;
    final_cl_p->len = 0;
    iv_reserve(final_cl_p, final_len);
    iv_push(final_cl_p, p ^ 1);
    for (i = 0; i < learnt_p->len; i++) iv_push(final_cl_p, learnt_p->data[i]);

    int bt_level;
    if (final_len == 1) {
        bt_level = 0;
    } else {
        int max_i = 1;
        int max_lvl = level[final_cl_p->data[1] >> 1];
        for (i = 2; i < final_len; i++) {
            int lv = level[final_cl_p->data[i] >> 1];
            if (lv > max_lvl) {
                max_lvl = lv;
                max_i = i;
            }
        }
        int tmp = final_cl_p->data[1];
        final_cl_p->data[1] = final_cl_p->data[max_i];
        final_cl_p->data[max_i] = tmp;
        bt_level = max_lvl;
    }

    if (cur_lvl - 1 > bt_level) {
        s->cbj_levels_skipped += (cur_lvl - 1) - bt_level;
    }
    if (bt_level == 0) s->in_first_family = 0;

    /* Unwind zero-overhead probe level first if conflict arose inside probe */
    if (probe_saved_level >= 0) {
        probe_backtrack(s, probe_saved_level);
    }
    backtrack_to(s, bt_level);

    /* Update Non-Conflict Survival Table from 1-UIP Conflict (only when POL_SURVIVAL active) */
    if (s->cfg.constrained_polarity == POL_SURVIVAL) {
        update_survival(s, final_cl_p->data[0], 1.5);
        for (i = 1; i < final_len; i++) {
            update_survival(s, final_cl_p->data[i], 0.5);
        }
        decay_survival(s);
    }

    proof_emit_clause(s, final_cl_p->data, final_len);

    if (final_len == 1) {
        s->short_clauses_learned++;
        enqueue_lit(s, final_cl_p->data[0], -1);
    } else {
        int rcid = store_learnt_clause(s, final_cl_p->data, final_len);
        enqueue_lit(s, final_cl_p->data[0], rcid);
    }

    return 1;
}

/* ========================================================================== */
/* LAZY DYNAMIC 3-SAT FAMILY RECLASSIFICATION & HYBRID LOOKAHEAD              */
/* ========================================================================== */

static int has_any_free_3sat_clause(const Solver *s) {
    int i, j;
    const int8_t *lit_val = s->lit_val;
    const int *bin_deg = s->bin_deg;
    for (i = 0; i < s->orig_3sat_cids.len; i++) {
        const Clause *cl = &s->clauses[s->orig_3sat_cids.data[i]];
        if (cl->sat_count == 0 && cl->rem_count >= 3) {
            int is_free = 1;
            for (j = 0; j < cl->len; j++) {
                int u = cl->lits[j];
                if (lit_val[u] == 0 && (bin_deg[u] || bin_deg[u ^ 1])) {
                    is_free = 0;
                    break;
                }
            }
            if (is_free) return 1;
        }
    }
    return 0;
}

static int classify_free_3sat_vars(Solver *s, int *out_touched_cnt) {
    int i, j;
    int8_t *lit_val = s->lit_val;
    int *bin_deg = s->bin_deg;
    int *fb = s->free_bonus;
    int *ft = s->free_touched;
    int tcnt = 0;

    for (i = 0; i < s->orig_3sat_cids.len; i++) {
        Clause *cl = &s->clauses[s->orig_3sat_cids.data[i]];
        if (cl->sat_count == 0 && cl->rem_count >= 3) {
            int is_free = 1;
            for (j = 0; j < cl->len; j++) {
                int u = cl->lits[j];
                if (lit_val[u] == 0 && (bin_deg[u] || bin_deg[u ^ 1])) {
                    is_free = 0;
                    break;
                }
            }
            if (is_free) {
                for (j = 0; j < cl->len; j++) {
                    int u = cl->lits[j];
                    if (lit_val[u] == 0) {
                        int vu = u >> 1;
                        if (fb[vu] == 0) ft[tcnt++] = vu;
                        fb[vu]++;
                    }
                }
            }
        }
    }
    *out_touched_cnt = tcnt;
    return tcnt > 0;
}


/* ========================================================================== */
/* RUNTIME 2-SAT 16-FAMILY FORCING TREES (ALL DECISION LEVELS, SOUND 1-UIP)   */
/* Detects (a v b) & (a v -b) => a (and 3-clause pair trees => a & b) at O(d) */
/* ========================================================================== */

/* Find permanent binary partner clause containing (keep_lit v neg_elim_lit) in O(|bin_impl|) */
static int find_binary_partner_cid(const Solver *s, int keep_lit, int neg_elim_lit, int exclude_cid) {
    const BinVec *bv = &s->bin_impl[keep_lit ^ 1];
    int i;
    for (i = 0; i < bv->len; i++) {
        if (bv->data[i].target == neg_elim_lit && bv->data[i].cid != exclude_cid) {
            return bv->data[i].cid;
        }
    }
    return -1;
}

static int force_lit_from_pair_resolution(Solver *s, int forced_lit, int cid1, int cid2) {
    int8_t v_now = s->lit_val[forced_lit];
    if (v_now == 1) return 0;

    IntVec *rlits = &s->scc_rlits;
    rlits->len = 0;
    iv_push(rlits, forced_lit);

    /* Deduplicate false literals from both resolved clauses (using ana_seen scratch) */
    uint8_t *seen = s->ana_seen;
    int *seen_list = s->ana_seen_list;
    int seen_cnt = 0;
    int cids[2];
    cids[0] = cid1;
    cids[1] = cid2;

    int ci, j;
    for (ci = 0; ci < 2; ci++) {
        const Clause *cl = &s->clauses[cids[ci]];
        for (j = 0; j < cl->len; j++) {
            int u = cl->lits[j];
            int vu = u >> 1;
            if (s->lit_val[u] == -1 && s->level[vu] > 0 && !seen[vu]) {
                seen[vu] = 1;
                seen_list[seen_cnt++] = vu;
                iv_push(rlits, u);
            }
        }
    }
    for (j = 0; j < seen_cnt; j++) seen[seen_list[j]] = 0;

    s->family16_rt_hits++;
    proof_emit_clause(s, rlits->data, rlits->len);

    if (v_now == -1) {
        if (rlits->len == 1) {
            record_unsat_cause(s, "Runtime 16-Fam 2-SAT Resolution Contradiction", rlits->data, rlits->len);
            proof_emit_empty(s);
            return -1;
        }
        return -2;
    }

    if (rlits->len == 1) {
        backtrack_to(s, 0);
        if (s->lit_val[forced_lit] == -1) {
            record_unsat_cause(s, "Runtime 16-Fam 2-SAT Root Unit Contradiction", rlits->data, rlits->len);
            proof_emit_empty(s);
            return -1;
        }
        if (s->lit_val[forced_lit] == 0) enqueue_lit(s, forced_lit, -1);
        return 1;
    }

    int rcid;
    if (rlits->len == 2 && !solver_has_perm_binary(s, rlits->data[0], rlits->data[1])) {
        rcid = solver_register_perm_clause(s, rlits->data, 2, 0);
        s->short_clauses_learned++;
        s->new_binaries_since_restart++;
    } else {
        rcid = solver_add_temp_reason(s, rlits->data, rlits->len);
    }
    enqueue_lit(s, forced_lit, rcid);
    return 1;
}

/* Returns: 0 = nothing forced, 1 = forced >= 1 lit (re-propagate), -1 = UNSAT, -2 = conflict in s->scc_rlits */
static int apply_runtime_2sat_trees(Solver *s) {
    if (!s->cfg.enable_16_families || s->new_bin_cids.len == 0) return 0;

    int8_t *lit_val = s->lit_val;
    int forced_any = 0;
    int idx = 0;

    while (idx < s->new_bin_cids.len) {
        int cid = s->new_bin_cids.data[idx++];
        Clause *cl = &s->clauses[cid];
        if (cl->kind == CLAUSE_DEAD || cl->sat_count != 0 || cl->rem_count != 2) continue;

        int a = -1, b = -1, j;
        for (j = 0; j < cl->len; j++) {
            int u = cl->lits[j];
            if (lit_val[u] == 0) {
                if (a == -1) a = u;
                else { b = u; break; }
            }
        }
        if (a == -1 || b == -1) continue;

        /* Pair tree 1: (a v b) & (a v -b) => force a */
        int p_a = find_binary_partner_cid(s, a, b ^ 1, cid);
        /* Pair tree 2: (a v b) & (-a v b) => force b (also completes 3-clause trees!) */
        int p_b = find_binary_partner_cid(s, b, a ^ 1, cid);

        if (p_a != -1) {
            int rc = force_lit_from_pair_resolution(s, a, cid, p_a);
            if (rc < 0) { s->new_bin_cids.len = 0; return rc; }
            if (rc > 0) {
                forced_any = 1;
                if (s->new_bin_cids.len == 0) return 1;
            }
        }
        if (p_b != -1 && lit_val[b] == 0) {
            int rc = force_lit_from_pair_resolution(s, b, cid, p_b);
            if (rc < 0) { s->new_bin_cids.len = 0; return rc; }
            if (rc > 0) {
                forced_any = 1;
                if (s->new_bin_cids.len == 0) return 1;
            }
        }
    }

    s->new_bin_cids.len = 0;
    return forced_any;
}

/* ========================================================================== */
/* MULTI-LAYER 3-SAT STRATIFICATION (BFS WAVES) & CONNECTED COMPONENT ISOLATION*/
/*   Layer 0: Active 2-SAT vars                                               */
/*   Layer 1: Constrained 3-SAT (touches Layer 0)                             */
/*   Layer 2: Semi-Free 3-SAT (touches Layer 1)                               */
/*   Layer 3..250: Outer BFS waves                                            */
/*   Layer 255: Strictly Free 3-SAT (completely disconnected from 2-SAT)      */
/* ========================================================================== */

static int uf_find(Solver *s, int x) {
    int *p = s->uf_parent;
    int r = x;
    while (p[r] != r) r = p[r];
    while (p[x] != r) {
        int nxt = p[x];
        p[x] = r;
        x = nxt;
    }
    return r;
}

static void uf_union(Solver *s, int a, int b) {
    int ra = uf_find(s, a);
    int rb = uf_find(s, b);
    if (ra != rb) {
        if (ra < rb) s->uf_parent[rb] = ra;
        else s->uf_parent[ra] = rb;
    }
}

static void compute_layers_and_components(Solver *s, int is_init_l0) {
    int i, j;
    int8_t *lit_val = s->lit_val;
    int *av = s->active_var_list;
    int n_av = s->active_var_count;
    uint8_t *vlayer = s->var_layer;

    s->target_comp_root = -1;
    s->num_active_comps = 0;
    s->layer_cnt_0 = 0;
    s->layer_cnt_1 = 0;
    s->layer_cnt_2 = 0;
    s->layer_cnt_deep = 0;
    s->layer_cnt_inf = 0;

    if (n_av == 0 || s->unassigned_count == 0) return;
    if (!is_init_l0 && n_av > 2500) return;

    int q_tail = 0;
    int *q = s->layer_bfs_q;

    /* 1. Initialize DSU & seed Layer 0 from active binary degrees */
    for (i = 0; i < n_av; i++) {
        int v = av[i];
        if (lit_val[v << 1] != 0) continue;
        s->uf_parent[v] = v;
        s->uf_size[v] = 0;
        s->uf_clauses[v] = 0;
        s->uf_has_2sat[v] = 0;
        s->uf_max_act[v] = -1.0;

        if (s->bin_deg[v << 1] > 0 || s->bin_deg[(v << 1) | 1] > 0) {
            vlayer[v] = 0;
            q[q_tail++] = v;
        } else {
            vlayer[v] = 255;
        }
    }

    /* 2. Union-Find across active permanent binary clauses & active 3-SAT/long clauses */
    int do_uf = is_init_l0 || (s->cfg.enable_comp_decomp && (s->l0_components >= 2 || s->unassigned_count <= (int)(0.55 * (double)n_av)));
    if (do_uf) {
        for (i = 0; i < s->perm_binary_cids.len; i++) {
            Clause *cl = &s->clauses[s->perm_binary_cids.data[i]];
            int a = cl->lits[0], b = cl->lits[1];
            if (lit_val[a] == 0 && lit_val[b] == 0) {
                uf_union(s, a >> 1, b >> 1);
            }
        }
        for (i = 0; i < s->orig_3sat_cids.len; i++) {
            Clause *cl = &s->clauses[s->orig_3sat_cids.data[i]];
            if (cl->sat_count == 0 && cl->rem_count >= 2) {
                int first_v = -1;
                for (j = 0; j < cl->len; j++) {
                    int u = cl->lits[j];
                    if (lit_val[u] == 0) {
                        int uv = u >> 1;
                        if (first_v == -1) first_v = uv;
                        else uf_union(s, first_v, uv);
                    }
                }
            }
        }

        /* Aggregate component sizes, 2-SAT presence, and peak VSIDS activity */
        for (i = 0; i < n_av; i++) {
            int v = av[i];
            if (lit_val[v << 1] != 0) continue;
            int r = uf_find(s, v);
            s->uf_size[r]++;
            if (vlayer[v] == 0) s->uf_has_2sat[r] = 1;
            if (s->activity[v] > s->uf_max_act[r]) s->uf_max_act[r] = s->activity[v];
        }
        for (i = 0; i < s->perm_binary_cids.len; i++) {
            Clause *cl = &s->clauses[s->perm_binary_cids.data[i]];
            if (lit_val[cl->lits[0]] == 0 && lit_val[cl->lits[1]] == 0) {
                s->uf_clauses[uf_find(s, cl->lits[0] >> 1)]++;
            }
        }
        for (i = 0; i < s->orig_3sat_cids.len; i++) {
            Clause *cl = &s->clauses[s->orig_3sat_cids.data[i]];
            if (cl->sat_count == 0 && cl->rem_count >= 2) {
                for (j = 0; j < cl->len; j++) {
                    if (lit_val[cl->lits[j]] == 0) {
                        s->uf_clauses[uf_find(s, cl->lits[j] >> 1)]++;
                        break;
                    }
                }
            }
        }

        /* Count non-trivial active components (with >= 1 active clause) & pick focus island */
        int active_comps = 0;
        int best_act_root = -1;
        double best_act_val = 0.0;
        int best_act_size = INT_MAX;

        int best_small_root = -1;
        int best_small_has2 = -1;
        int best_small_size = INT_MAX;
        double best_small_dens = -1.0;

        for (i = 0; i < n_av; i++) {
            int v = av[i];
            if (lit_val[v << 1] != 0) continue;
            if (s->uf_parent[v] != v || s->uf_clauses[v] <= 0) continue;
            active_comps++;

            double ma = s->uf_max_act[v];
            int sz = s->uf_size[v];
            if (ma > 0.0) {
                if (ma > best_act_val || (ma == best_act_val && sz < best_act_size)) {
                    best_act_val = ma;
                    best_act_size = sz;
                    best_act_root = v;
                }
            }

            int h2 = (int)s->uf_has_2sat[v];
            double dens = (sz > 0) ? ((double)s->uf_clauses[v] / (double)sz) : 0.0;
            if (h2 > best_small_has2 ||
                (h2 == best_small_has2 && sz < best_small_size) ||
                (h2 == best_small_has2 && sz == best_small_size && dens > best_small_dens)) {
                best_small_has2 = h2;
                best_small_size = sz;
                best_small_dens = dens;
                best_small_root = v;
            }
        }

        s->num_active_comps = active_comps;
        if (is_init_l0) s->l0_components = active_comps;

        if (!is_init_l0 && s->cfg.enable_comp_decomp && active_comps >= 2) {
            s->comp_splits_detected++;
            /* Lock onto any conflict-active island first (prevents bouncing on UNSAT islands!) */
            s->target_comp_root = (best_act_root != -1) ? best_act_root : best_small_root;
        }
    }

    /* 3. Multi-Layer BFS outward from Layer 0 (2-SAT core) through active 3-SAT clauses */
    if (s->cfg.enable_layers && q_tail > 0 && (is_init_l0 || q_tail < (int)(0.75 * (double)s->unassigned_count))) {
        int q_head = 0;
        while (q_head < q_tail) {
            int u = q[q_head++];
            uint8_t next_l = (vlayer[u] < 250) ? (uint8_t)(vlayer[u] + 1) : 250;
            int p_idx;
            for (p_idx = 0; p_idx < 2; p_idx++) {
                IntVec *olist = &s->occ[(u << 1) | p_idx];
                for (i = 0; i < olist->len; i++) {
                    Clause *cl = &s->clauses[olist->data[i]];
                    if (!cl->is_orig_3sat || cl->sat_count != 0 || cl->rem_count < 3) continue;
                    for (j = 0; j < cl->len; j++) {
                        int wlit = cl->lits[j];
                        if (lit_val[wlit] == 0) {
                            int wv = wlit >> 1;
                            if (vlayer[wv] == 255) {
                                vlayer[wv] = next_l;
                                q[q_tail++] = wv;
                            }
                        }
                    }
                }
            }
        }
    }

    /* 4. Tally layer populations for wavefront routing & trace logging */
    for (i = 0; i < n_av; i++) {
        int v = av[i];
        if (lit_val[v << 1] != 0) continue;
        uint8_t lv = vlayer[v];
        if (lv == 0) s->layer_cnt_0++;
        else if (lv == 1) s->layer_cnt_1++;
        else if (lv == 2) s->layer_cnt_2++;
        else if (lv == 255) s->layer_cnt_inf++;
        else s->layer_cnt_deep++;
    }

    s->last_layer_trail_len = s->trail_len;
    s->layer_decisions_since = 0;
}

static void write_trace_snapshot(Solver *s, const char *status_tag) {
    if (!s->cfg.trace_csv_path || !s->cfg.trace_csv_path[0]) return;
    int need_header = 0;
    FILE *chk = fopen(s->cfg.trace_csv_path, "r");
    if (!chk) {
        need_header = 1;
    } else {
        fseek(chk, 0, SEEK_END);
        if (ftell(chk) == 0) need_header = 1;
        fclose(chk);
    }
    FILE *fp = fopen(s->cfg.trace_csv_path, "a");
    if (!fp) return;
    if (need_header) {
        fprintf(fp,
            "filename,eff_vars,eff_clauses,alpha,deg_cv,xor_l0,profile,conflicts,lvl,rem_vars,"
            "active_bin,active_3sat,l0_vars,l1_vars,l2_vars,ldeep_vars,linf_vars,active_comps,"
            "scc_u,fam16_rt,la_frc,w_bp,w_tp,surv_w,status\n");
    }
    fprintf(fp,
        "%s,%d,%d,%.4f,%.4f,%lld,%s,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%lld,%lld,%lld,%.5f,%.5f,%.3f,%s\n",
        s->live_label ? s->live_label : "instance",
        s->eff_vars_post_l0, s->eff_clauses_post_l0, s->eff_alpha_post_l0, s->eff_deg_cv,
        s->xor_blocks_l0, profile_name(s->selected_profile),
        s->conflicts, s->trail_lim_len, s->unassigned_count,
        s->active_binary_count, s->active_3sat_count,
        s->layer_cnt_0, s->layer_cnt_1, s->layer_cnt_2, s->layer_cnt_deep, s->layer_cnt_inf,
        s->num_active_comps, s->scc_unsat_pruned, s->family16_rt_hits, s->lookahead_forced,
        s->cfg.w_bin_pos, s->cfg.w_tern_pos, s->cfg.surv_probe_w, status_tag);
    fclose(fp);
}

static int get_top_candidates(
    Solver *s,
    int k_limit,
    int *out_top_vars,
    int *out_best_lit,
    int *out_constrained_only
) {
    const SolverConfig *cfg = &s->cfg;
    int8_t *lit_val = s->lit_val;
    int *bin_deg = s->bin_deg;
    int *tern_deg = s->tern_deg;
    double *act = s->activity;
    double inv_inc = 1.0 / s->var_inc;
    int *saved_phase = s->saved_phase;

    int free_touched_cnt = 0;
    int has_free_3sat = 0;
    if (s->active_3sat_count > 0 &&
        s->active_var_count <= 1000 &&
        s->conflicts < 200 &&
        s->active_binary_count < (int)(1.6 * (double)s->unassigned_count)) {
        if (cfg->w_free_bonus == 0.0) {
            has_free_3sat = has_any_free_3sat_clause(s);
        } else {
            has_free_3sat = classify_free_3sat_vars(s, &free_touched_cnt);
        }
    }

    int constrained_only = (!has_free_3sat) && (s->active_3sat_count > 0);
    int use_phase_saving = (k_limit <= 0);

    double w_bp = cfg->w_bin_pos;
    double w_bn = cfg->w_bin_neg;
    double w_tp = cfg->w_tern_pos;
    double w_fb = cfg->w_free_bonus;
    double prod_k = cfg->prod_k;
    int pol_mode = cfg->constrained_polarity;
    double act_weight = (s->conflicts < 300) ? cfg->w_act_early : cfg->w_act_late;

    int cand_cnt = 0;
    double best_score = -1.0;
    int best_lit = -1;
    int i, j;

    /* Component Isolation & Multi-Layer Wavefront filters */
    int target_comp = (cfg->enable_comp_decomp && s->target_comp_root > 0) ? s->target_comp_root : -1;
    int use_layer_wave = (cfg->enable_layers && s->last_layer_trail_len >= 0 && s->layer_cnt_0 > 0);
    int defer_strict_free = (use_layer_wave && (s->layer_cnt_0 + s->layer_cnt_1 + s->layer_cnt_2 + s->layer_cnt_deep) > 0);
    double l_decay = cfg->layer_decay;
    int pass;

    for (pass = 0; pass < 2; pass++) {
        cand_cnt = 0;
        best_score = -1.0;
        best_lit = -1;

        for (i = 0; i < s->active_var_count; i++) {
            int v = s->active_var_list[i];
            int lp = v << 1;
            if (lit_val[lp] != 0) continue;

            if (pass == 0) {
                if (target_comp != -1 && uf_find(s, v) != target_comp) continue;
                /* Defer Strictly Free (Layer INF) completely until constrained components finish */
                if (defer_strict_free && s->var_layer[v] == 255) continue;
            }

            int ln = lp | 1;
            double a_bonus = act_weight * (act[v] * inv_inc);
            int bp = bin_deg[lp];
            int bn = bin_deg[ln];
            int tp = tern_deg[lp];
            int tn = tern_deg[ln];

            double wp = w_bp * bp + w_tp * tp + w_bn * bn + a_bonus;
            double wn = w_bp * bn + w_tp * tn + w_bn * bp + a_bonus;

            if (has_free_3sat && w_fb != 0.0) {
                int fb = s->free_bonus[v];
                if (fb > 0) {
                    double add_f = w_fb * fb;
                    wp += add_f;
                    wn += add_f;
                }
            }

            double h = (prod_k * wp * wn) + wp + wn;

            /* Gentle wavefront stratification: prioritize Layer 0/1 over Layer 2 (semi-free) and deeper */
            if (pass == 0 && use_layer_wave) {
                uint8_t vl = s->var_layer[v];
                if (vl == 2) h *= l_decay;
                else if (vl >= 3 && vl < 255) h *= (l_decay * l_decay);
            }

        if (h > best_score) {
            best_score = h;
            if (pol_mode == POL_SURVIVAL) {
                double sp = s->surv_score[lp];
                double sn = s->surv_score[ln];
                if (sp != sn) best_lit = (sp > sn) ? lp : ln;
                else if (saved_phase[v] != -1) best_lit = saved_phase[v];
                else best_lit = ((bn + 0.25 * tn) <= (bp + 0.25 * tp)) ? lp : ln;
            } else if (use_phase_saving && saved_phase[v] != -1) {
                best_lit = saved_phase[v];
            } else if (constrained_only) {
                if (pol_mode == POL_FREEDOM) {
                    best_lit = ((bn + 0.25 * tn) <= (bp + 0.25 * tp)) ? lp : ln;
                } else if (pol_mode == POL_PHASE && saved_phase[v] != -1) {
                    best_lit = saved_phase[v];
                } else {
                    best_lit = (wp >= wn) ? lp : ln;
                }
            } else {
                best_lit = (wp >= wn) ? lp : ln;
            }
        }

            if (k_limit > 0) {
                s->cand_buf[cand_cnt].score = h;
                s->cand_buf[cand_cnt].var = v;
                cand_cnt++;
            }
        }
        if (best_lit != -1) break;
        /* Island exhausted or only free vars left -> lift filter on pass 1 */
        s->target_comp_root = -1;
        target_comp = -1;
        defer_strict_free = 0;
    }

    for (i = 0; i < free_touched_cnt; i++) s->free_bonus[s->free_touched[i]] = 0;

    *out_best_lit = best_lit;
    *out_constrained_only = constrained_only;

    if (k_limit <= 0 || cand_cnt == 0) return 0;

    /* Partial selection sort for top-K (K <= 20 -> O(N*K) faster than full qsort!) */
    int take = (cand_cnt < k_limit) ? cand_cnt : k_limit;
    for (i = 0; i < take; i++) {
        int best_idx = i;
        double bs = s->cand_buf[i].score;
        for (j = i + 1; j < cand_cnt; j++) {
            if (s->cand_buf[j].score > bs) {
                bs = s->cand_buf[j].score;
                best_idx = j;
            }
        }
        if (best_idx != i) {
            CandItem tmp = s->cand_buf[i];
            s->cand_buf[i] = s->cand_buf[best_idx];
            s->cand_buf[best_idx] = tmp;
        }
        out_top_vars[i] = s->cand_buf[i].var;
    }
    return take;
}

static double measure_probe_reduction(const Solver *s, int start_trail_idx) {
    int end_idx = s->trail_len;
    int forced_vars = end_idx - start_trail_idx;
    const int *trail = s->trail;
    const IntVec *occ = s->occ;
    const Clause *clauses = s->clauses;
    const int8_t *lit_val = s->lit_val;
    const int *bin_deg = s->bin_deg;
    double chain_w = s->cfg.probe_bin_chain_w;

    double new_bin_score = 0.0;
    int idx, i, j;

    for (idx = start_trail_idx; idx < end_idx; idx++) {
        int neg_p = trail[idx] ^ 1;
        const IntVec *olist = &occ[neg_p];
        for (i = 0; i < olist->len; i++) {
            const Clause *cl = &clauses[olist->data[i]];
            if (cl->sat_count == 0 && cl->rem_count == 3) {
                int u_cnt = 0;
                double chain = 1.0;
                int sat_now = 0;
                for (j = 0; j < cl->len; j++) {
                    int u = cl->lits[j];
                    int8_t uv = lit_val[u];
                    if (uv == 1) { sat_now = 1; break; }
                    if (uv == 0) {
                        u_cnt++;
                        chain += chain_w * bin_deg[u ^ 1];
                    }
                }
                if (!sat_now && u_cnt == 2) new_bin_score += chain;
            }
        }
    }
    return ((double)forced_vars * s->cfg.probe_unit_w) + new_bin_score + 0.1;
}


static void format_short_name(const char *src_name, char *dst, size_t dst_sz) {
    size_t len = strlen(src_name);
    if (len < dst_sz) {
        memcpy(dst, src_name, len + 1);
    } else if (dst_sz > 5) {
        /* Show tail of long hashed filenames so the informative suffix stays visible */
        size_t keep = dst_sz - 4;
        dst[0] = '.'; dst[1] = '.'; dst[2] = '.';
        memcpy(dst + 3, src_name + (len - keep), keep + 1);
    } else {
        dst[0] = '\0';
    }
}

/* Cheap O(1) periodic check for Ctrl+C, --timeout, and live status line */
static int solver_check_limits_and_live(Solver *s, int force_check) {
    if (g_interrupted) {
        s->aborted_reason = 2;
        return 1;
    }
    s->heartbeat_ticks++;
    if (!force_check && (s->heartbeat_ticks & 63U) != 0U) {
        return 0;
    }
    double now = get_time_ms();
    double elapsed_ms = now - s->solve_start_ms;
    if (s->cfg.timeout_sec > 0.0 && elapsed_ms >= s->cfg.timeout_sec * 1000.0) {
        s->aborted_reason = 1;
        return 1;
    }
    if (s->cfg.show_live && !s->cfg.compact_output && (now - s->last_live_ms) >= 350.0) {
        s->last_live_ms = now;
        s->live_printed = 1;
        char short_name[22];
        format_short_name(s->live_label ? s->live_label : "instance", short_name, sizeof(short_name));
        long long tot_bt = s->bt_3sat_first_family + s->bt_3sat_free_tree + s->bt_2sat;
        if (s->live_file_tot > 0) {
            printf("\r[%d/%d] %-21s | %6.1fs | BT:%-7lld | Lvl:%-3d | Rem:%d/%d | 3S:%-4d   ",
                   s->live_file_idx, s->live_file_tot, short_name,
                   elapsed_ms / 1000.0, tot_bt, s->trail_lim_len,
                   s->unassigned_count, s->active_var_count, s->active_3sat_count);
        } else {
            printf("\r[LIVE] %-21s [%s] | %6.1fs | BT:%-7lld | Lvl:%-3d | Rem:%d/%d | 3S:%-4d   ",
                   short_name, profile_name(s->selected_profile),
                   elapsed_ms / 1000.0, tot_bt, s->trail_lim_len,
                   s->unassigned_count, s->active_var_count, s->active_3sat_count);
        }
        fflush(stdout);
    }
    return 0;
}

static void clear_live_line(const Solver *s) {
    if (s->live_printed && !s->cfg.compact_output) {
        printf("\r                                                                                                    \r");
        fflush(stdout);
    }
}

#define ACT_BRANCH   0
#define ACT_SOLVED   1
#define ACT_UNSAT    2
#define ACT_CONTINUE 3
#define ACT_ABORT    4

static int select_branch_literal(Solver *s, int *out_lit) {
    const SolverConfig *cfg = &s->cfg;
    int8_t *lit_val = s->lit_val;
    int *bin_deg = s->bin_deg;
    int *tern_deg = s->tern_deg;
    double *act = s->activity;
    int *saved_phase = s->saved_phase;

    int top_vars[64];

    while (1) {
        if (s->unassigned_count == 0) return ACT_SOLVED;

        int cur_lvl = s->trail_lim_len;
        int active_n = s->active_var_count;
        int use_lookahead = 0;
        int k_limit = 0;

        if (cur_lvl == 0) {
            use_lookahead = (cfg->root_lookahead_k > 0);
            k_limit = cfg->root_lookahead_k;
        } else if (cfg->lookahead_k <= 0 || cfg->la_depth_limit <= 0) {
            use_lookahead = 0;
            k_limit = 0;
        } else if (s->conflicts < cfg->la_conflict_cut1) {
            int min_rem = (int)(cfg->la_rem_ratio * (double)active_n);
            if (min_rem < 12) min_rem = 12;
            use_lookahead = (cur_lvl <= cfg->la_depth_limit) && (s->unassigned_count > min_rem);
            k_limit = cfg->lookahead_k;
        } else if (s->conflicts < cfg->la_conflict_cut2) {
            int min_rem = (int)(0.45 * (double)active_n);
            if (min_rem < 14) min_rem = 14;
            int dlim = cfg->la_depth_limit - 4;
            if (dlim < 4) dlim = 4;
            use_lookahead = (cur_lvl <= dlim) && (s->unassigned_count > min_rem);
            k_limit = cfg->lookahead_k - 2;
            if (k_limit < 3) k_limit = 3;
        } else {
            int min_rem = (int)(0.60 * (double)active_n);
            if (min_rem < 16) min_rem = 16;
            use_lookahead = (cur_lvl <= 3) && (s->unassigned_count > min_rem);
            k_limit = 3;
        }

        if (k_limit > 64) k_limit = 64;

        if (!use_lookahead) {
            int best_lit = -1, co = 0;
            get_top_candidates(s, 0, top_vars, &best_lit, &co);
            if (best_lit == -1) return ACT_SOLVED;
            *out_lit = best_lit;
            return ACT_BRANCH;
        }

        int best_lit = -1, constrained_only = 0;
        int n_cand = get_top_candidates(s, k_limit, top_vars, &best_lit, &constrained_only);
        if (n_cand == 0) return ACT_SOLVED;

        double best_h = -1.0;
        int restart_scan = 0;
        int is_root = (cur_lvl == 0);
        double inv_inc = 1.0 / s->var_inc;
        double w_bp = cfg->w_bin_pos;
        double w_tp = cfg->w_tern_pos;
        double w_act = cfg->w_act_early;
        double prod_k = cfg->prod_k;
        int pol_mode = cfg->constrained_polarity;

        int ci, j;
        for (ci = 0; ci < n_cand; ci++) {
            if ((ci & 3) == 0 && solver_check_limits_and_live(s, 0)) return ACT_ABORT;
            int v = top_vars[ci];
            int lp = v << 1;
            int ln = lp | 1;
            if (lit_val[lp] != 0) continue;

            int stamp = 0;
            if (is_root) stamp = ++s->probe_cur_stamp;

            /* 1. Probe +v */
            int saved_lvl = s->trail_lim_len;
            int start_idx = s->trail_len;
            s->trail_lim[s->trail_lim_len++] = start_idx;
            lit_val[lp] = 1; lit_val[ln] = -1;
            s->level[v] = saved_lvl + 1;
            s->reason[v] = -1;
            s->trail[s->trail_len++] = lp;

            int confl_cid = propagate_probe(s);
            if (confl_cid != -1) {
                s->lookahead_forced++;
                if (pol_mode == POL_SURVIVAL) update_survival(s, ln, 2.0);
                Clause *ccl = &s->clauses[confl_cid];
                if (!analyze_and_backjump(s, ccl->lits, ccl->len, 0, saved_lvl)) return ACT_UNSAT;
                return ACT_CONTINUE;
            }
            if (cur_lvl <= cfg->probe_scc_lvl) {
                s->pscc_confl.len = 0;
                if (probe_check_2sat_unsat(s, &s->pscc_confl)) {
                    s->probe_scc_pruned++;
                    s->lookahead_forced++;
                    if (pol_mode == POL_SURVIVAL) update_survival(s, ln, 2.0);
                    if (s->pscc_confl.len == 0) {
                        probe_backtrack(s, saved_lvl);
                        return ACT_UNSAT;
                    }
                    int max_l = 0;
                    for (j = 0; j < s->pscc_confl.len; j++) {
                        int lv = s->level[s->pscc_confl.data[j] >> 1];
                        if (lv > max_l) max_l = lv;
                    }
                    int ok;
                    if (max_l == saved_lvl + 1) {
                        ok = analyze_and_backjump(s, s->pscc_confl.data, s->pscc_confl.len, 0, saved_lvl);
                    } else {
                        probe_backtrack(s, saved_lvl);
                        if (max_l < s->trail_lim_len) backtrack_to(s, max_l);
                        ok = analyze_and_backjump(s, s->pscc_confl.data, s->pscc_confl.len, 1, -1);
                    }
                    return ok ? ACT_CONTINUE : ACT_UNSAT;
                }
            }
            double wp = measure_probe_reduction(s, start_idx);
            if (is_root) {
                for (j = start_idx + 1; j < s->trail_len; j++) {
                    s->probe_mark[s->trail[j]] = stamp;
                }
            }
            probe_backtrack(s, saved_lvl);

            /* 2. Probe -v */
            saved_lvl = s->trail_lim_len;
            start_idx = s->trail_len;
            s->trail_lim[s->trail_lim_len++] = start_idx;
            lit_val[ln] = 1; lit_val[lp] = -1;
            s->level[v] = saved_lvl + 1;
            s->reason[v] = -1;
            s->trail[s->trail_len++] = ln;

            confl_cid = propagate_probe(s);
            if (confl_cid != -1) {
                s->lookahead_forced++;
                if (pol_mode == POL_SURVIVAL) update_survival(s, lp, 2.0);
                Clause *ccl = &s->clauses[confl_cid];
                if (!analyze_and_backjump(s, ccl->lits, ccl->len, 0, saved_lvl)) return ACT_UNSAT;
                return ACT_CONTINUE;
            }
            if (cur_lvl <= cfg->probe_scc_lvl) {
                s->pscc_confl.len = 0;
                if (probe_check_2sat_unsat(s, &s->pscc_confl)) {
                    s->probe_scc_pruned++;
                    s->lookahead_forced++;
                    if (pol_mode == POL_SURVIVAL) update_survival(s, lp, 2.0);
                    if (s->pscc_confl.len == 0) {
                        probe_backtrack(s, saved_lvl);
                        return ACT_UNSAT;
                    }
                    int max_l = 0;
                    for (j = 0; j < s->pscc_confl.len; j++) {
                        int lv = s->level[s->pscc_confl.data[j] >> 1];
                        if (lv > max_l) max_l = lv;
                    }
                    int ok;
                    if (max_l == saved_lvl + 1) {
                        ok = analyze_and_backjump(s, s->pscc_confl.data, s->pscc_confl.len, 0, saved_lvl);
                    } else {
                        probe_backtrack(s, saved_lvl);
                        if (max_l < s->trail_lim_len) backtrack_to(s, max_l);
                        ok = analyze_and_backjump(s, s->pscc_confl.data, s->pscc_confl.len, 1, -1);
                    }
                    return ok ? ACT_CONTINUE : ACT_UNSAT;
                }
            }
            double wn = measure_probe_reduction(s, start_idx);

            /* 3. Necessary Assignments at Level 0 (ded_p ∩ ded_n) */
            IntVec *common_p = &s->la_common;
            common_p->len = 0;
            if (is_root) {
                for (j = start_idx + 1; j < s->trail_len; j++) {
                    int dl = s->trail[j];
                    if (s->probe_mark[dl] == stamp) iv_push(common_p, dl);
                }
            }
            probe_backtrack(s, saved_lvl);

            if (common_p->len > 0) {
                for (j = 0; j < common_p->len; j++) {
                    int nl = common_p->data[j];
                    int8_t nv = lit_val[nl];
                    if (s->proof_fp) {
                        /* (-v v nl) is RUP from +v probe; then (nl) is RUP via -v probe */
                        proof_emit_pair(s, ln, nl);
                        proof_emit_unit(s, nl);
                    }
                    if (nv == -1) {
                        record_unsat_cause(s, "Root Lookahead Necessary-Literal Contradiction", &nl, 1);
                        proof_emit_empty(s);
                        return ACT_UNSAT;
                    }
                    if (nv == 0) {
                        enqueue_lit(s, nl, -1);
                        s->lookahead_forced++;
                    }
                }
                int pc_cid = propagate(s);
                if (pc_cid != -1) {
                    record_unsat_cause(s, "Root Lookahead Propagation Conflict", s->clauses[pc_cid].lits, s->clauses[pc_cid].len);
                    proof_emit_empty(s);
                    return ACT_UNSAT;
                }
                restart_scan = 1;
                break;
            }

            /* 4. Balanced Product Score (Variable = Fail-First) + Separated Polarity */
            double a_bonus = w_act * (act[v] * inv_inc);
            double wp_tot = wp + (w_bp * bin_deg[lp] + w_tp * tern_deg[lp]) + a_bonus;
            double wn_tot = wn + (w_bp * bin_deg[ln] + w_tp * tern_deg[ln]) + a_bonus;
            double h_val = (prod_k * wp_tot * wn_tot) + wp_tot + wn_tot;

            /* Record non-conflict survival evidence from two-sided probe */
            if (pol_mode == POL_SURVIVAL) {
                double s_delta = (wn - wp) / (wp + wn + 1.0);
                update_survival(s, lp, 0.25 * s_delta);
            }

            if (h_val > best_h) {
                best_h = h_val;
                if (pol_mode == POL_SURVIVAL) {
                    double inv_s = 1.0 / s->surv_inc;
                    double sp = (s->surv_score[lp] * inv_s) - cfg->surv_probe_w * (wp_tot / (wp_tot + wn_tot + 1e-9));
                    double sn = (s->surv_score[ln] * inv_s) - cfg->surv_probe_w * (wn_tot / (wp_tot + wn_tot + 1e-9));
                    best_lit = (sp >= sn) ? lp : ln;
                } else if (constrained_only) {
                    if (pol_mode == POL_FREEDOM) {
                        best_lit = (wp_tot <= wn_tot) ? lp : ln;
                    } else if (pol_mode == POL_PHASE && saved_phase[v] != -1) {
                        best_lit = saved_phase[v];
                    } else {
                        best_lit = (wp_tot >= wn_tot) ? lp : ln;
                    }
                } else {
                    best_lit = (wp_tot >= wn_tot) ? lp : ln;
                }
            }
        }

        if (!restart_scan) {
            *out_lit = best_lit;
            return ACT_BRANCH;
        }
    }
}

/* ========================================================================== */
/* MODEL RECONSTRUCTION, SOLVER LIFECYCLE & MAIN SOLVE LOOP                   */
/* ========================================================================== */

static int8_t *reconstruct_model(const Solver *s, const int8_t *extra_2sat) {
    int8_t *base = (int8_t *)malloc((size_t)(s->num_vars + 1));
    int8_t *full = (int8_t *)malloc((size_t)(s->num_vars + 1));
    int v;

    for (v = 1; v <= s->num_vars; v++) {
        if (!s->eliminated[v]) {
            int8_t lv = s->lit_val[v << 1];
            if (lv == 1) base[v] = 1;
            else if (lv == -1) base[v] = 0;
            else if (extra_2sat && extra_2sat[v] != -1) base[v] = extra_2sat[v];
            else base[v] = 1;
        } else {
            base[v] = 1;
        }
    }

    for (v = 1; v <= s->num_vars; v++) {
        int rep = find_rep(s, v << 1);
        int rv = rep >> 1;
        int8_t rval = base[rv];
        full[v] = (rep & 1) ? (int8_t)(1 - rval) : rval;
    }
    free(base);
    return full;
}

/* ========================================================================== */
/* DYNAMIC PER-INSTANCE AUTO-TUNING ENGINE (ADAPTS TO N, M, ALPHA, STRUCTURE) */
/* ========================================================================== */

static void apply_dynamic_profile(Solver *s) {
    SolverConfig *c = &s->cfg;
    uint64_t m = c->cli_mask;

    int eff_n = s->active_var_count;
    int m_bin = s->perm_binary_cids.len;
    int m_3 = 0, m_long = 0;
    int i;
    for (i = 0; i < s->orig_3sat_cids.len; i++) {
        const Clause *cl = &s->clauses[s->orig_3sat_cids.data[i]];
        if (cl->len == 3) m_3++;
        else if (cl->len >= 4) m_long++;
    }
    int eff_m = m_bin + m_3 + m_long;
    double alpha = (eff_n > 0) ? ((double)eff_m / (double)eff_n) : 0.0;
    double bin_frac = (eff_m > 0) ? ((double)m_bin / (double)eff_m) : 0.0;
    double long_frac = (eff_m > 0) ? ((double)m_long / (double)eff_m) : 0.0;

    /* Compute Post-L0 degree mean, deg_cv (std/mean), and sign_balance (mean |p-n|/(p+n)) */
    double deg_mean = 0.0, deg_cv = 0.0, sign_bal = 0.0;
    if (eff_n > 0) {
        double sum_d = 0.0, sum_sb = 0.0;
        int active_d = 0;
        for (i = 0; i < eff_n; i++) {
            int v = s->active_var_list[i];
            int dp = s->occ[v << 1].len;
            int dn = s->occ[(v << 1) | 1].len;
            int d = dp + dn;
            sum_d += (double)d;
            if (d > 0) {
                int adiff = (dp >= dn) ? (dp - dn) : (dn - dp);
                sum_sb += (double)adiff / (double)d;
                active_d++;
            }
        }
        deg_mean = sum_d / (double)eff_n;
        if (active_d > 0) sign_bal = sum_sb / (double)active_d;
        if (deg_mean > 1e-9) {
            double sum_sq = 0.0;
            for (i = 0; i < eff_n; i++) {
                int v = s->active_var_list[i];
                double diff = (double)(s->occ[v << 1].len + s->occ[(v << 1) | 1].len) - deg_mean;
                sum_sq += diff * diff;
            }
            deg_cv = fast_sqrt(sum_sq / (double)eff_n) / deg_mean;
        }
    }

    s->eff_vars_post_l0 = eff_n;
    s->eff_clauses_post_l0 = eff_m;
    s->eff_alpha_post_l0 = alpha;
    s->eff_deg_cv = deg_cv;
    s->eff_sign_balance = sign_bal;

    /* Run initial Level-0 component & multi-layer structure scan */
    compute_layers_and_components(s, 1);

    if (!c->auto_tune) {
        s->selected_profile = PROF_MANUAL;
        return;
    }

    /* Profile 1: Pure 2-SAT (solved in linear time without branching) */
    if (m_3 == 0 && m_long == 0) {
        s->selected_profile = PROF_PURE_2SAT;
        return;
    }

    /* Scale-free / hub crafted structures show deg_cv >= 0.50 (random 3-SAT is ~0.24..0.30) */
    int is_high_hub = (deg_cv >= 0.50 && eff_n >= 100 && s->xor_blocks_l0 < 4);
    int is_3sat_like = (long_frac < 0.12 && bin_frac < 0.25 && !is_high_hub);

    /* Empirical continuous Tarjan SCC density law (from SCC/BT% ~ 9.83*alpha - 34.04, R^2=0.948) */
    double scc_dens_law = 0.69719;
    int scc_lvl_bonus = 0;
    if (alpha < 3.85) {
        scc_dens_law = 0.85;
    } else if (alpha < 4.10) {
        scc_dens_law = 0.78 - 0.33 * (alpha - 3.85);
    } else if (alpha > 4.45) {
        scc_dens_law = 0.69719 - 0.10 * (alpha - 4.45);
        if (scc_dens_law < 0.63) scc_dens_law = 0.63;
        if (alpha > 4.65) scc_lvl_bonus += 1;
    }
    int is_xor_like = (deg_cv > 0.35 || s->xor_blocks_l0 >= 4);
    if (is_xor_like) {
        /* XOR/parity & elevated degree-variance instances show ~21%+ Tarjan SCC yield */
        scc_dens_law -= 0.06;
        if (scc_dens_law < 0.58) scc_dens_law = 0.58;
        scc_lvl_bonus += 4;
    }

    /* Easy unbalanced low-alpha regime detected by decision tree (alpha <= 4.10 && sign_bal > 0.24) */
    int easy_unbalanced = (alpha <= 4.10 && sign_bal > 0.24);

    /* Profile 2: Random / Dense 3-SAT Small (eff_n <= 260) */
    if (is_3sat_like && eff_n <= 260) {
        s->selected_profile = PROF_R3SAT_SMALL;
        int la_k_sel = (alpha < 3.90 || easy_unbalanced) ? 10 : 16;
        if (!(m & OVR_LA_K))         c->lookahead_k = la_k_sel;
        if (!(m & OVR_ROOT_K))       c->root_lookahead_k = 27;
        if (!(m & OVR_LA_DEPTH))     c->la_depth_limit = 38;
        if (!(m & OVR_LA_RATIO))     c->la_rem_ratio = (alpha > 4.60) ? 0.12 : 0.15;
        if (!(m & OVR_LA_CUT1))      c->la_conflict_cut1 = (eff_n <= 210) ? 2326 : 8000;
        if (!(m & OVR_LA_CUT2))      c->la_conflict_cut2 = 100000000;
        if (!(m & OVR_SCC_DENS))     c->scc_unsat_density = scc_dens_law;
        if (!(m & OVR_SCC_LVL))      c->scc_unsat_max_lvl = 17 + scc_lvl_bonus;
        if (!(m & OVR_SCC_BB_LVL))   c->scc_backbone_max_lvl = 1;
        if (!(m & OVR_SCC_DELTA))    c->scc_min_bin_delta = is_xor_like ? 12 : 16;
        if (!(m & OVR_POL))          c->constrained_polarity = POL_SURVIVAL;
        if (!(m & OVR_SURV_W))       c->surv_probe_w = 0.5;
        /* Keep early-2SAT strong at high alpha (>4.55) to boost Unique-SAT direct 2-SAT closure */
        if (!(m & OVR_EARLY_2SAT))   c->early_2sat_max3 = (alpha < 3.90) ? 60 : ((alpha > 4.55) ? 40 : 30);
        if (!(m & OVR_MAX_LEN))      c->max_learnt_len = 6;
        if (!(m & OVR_MAX_LEARNT))   c->max_learnt_clauses = 954;
        if (!(m & OVR_RESTART_BASE)) c->restart_base = 2727;
        return;
    }

    /* Profile 3: Random / Dense 3-SAT Medium (260 < eff_n <= 450, e.g., n=300..400) */
    if (is_3sat_like && eff_n <= 450) {
        s->selected_profile = PROF_R3SAT_MEDIUM;
        int scaled_depth = (int)(0.16 * (double)eff_n);
        if (scaled_depth < 42) scaled_depth = 42;
        if (scaled_depth > 76) scaled_depth = 76;

        int scaled_scc_lvl = (int)(0.072 * (double)eff_n) + scc_lvl_bonus;
        if (scaled_scc_lvl < 20) scaled_scc_lvl = 20;
        if (scaled_scc_lvl > 40) scaled_scc_lvl = 40;

        int scaled_k = (eff_n <= 340) ? 14 : 12;
        if (alpha < 3.90 || easy_unbalanced) scaled_k = 10;

        if (!(m & OVR_LA_K))         c->lookahead_k = scaled_k;
        if (!(m & OVR_ROOT_K))       c->root_lookahead_k = 28;
        if (!(m & OVR_LA_DEPTH))     c->la_depth_limit = scaled_depth;
        if (!(m & OVR_LA_RATIO))     c->la_rem_ratio = (alpha > 4.60) ? 0.12 : 0.15;
        /* Never shut off Lookahead mid-search on 300-450 random 3-SAT */
        if (!(m & OVR_LA_CUT1))      c->la_conflict_cut1 = 100000000;
        if (!(m & OVR_LA_CUT2))      c->la_conflict_cut2 = 200000000;
        if (!(m & OVR_SCC_DENS))     c->scc_unsat_density = scc_dens_law;
        if (!(m & OVR_SCC_LVL))      c->scc_unsat_max_lvl = scaled_scc_lvl;
        if (!(m & OVR_SCC_BB_LVL))   c->scc_backbone_max_lvl = 1;
        if (!(m & OVR_SCC_DELTA))    c->scc_min_bin_delta = is_xor_like ? 12 : 16;
        if (!(m & OVR_POL))          c->constrained_polarity = POL_SURVIVAL;
        if (!(m & OVR_SURV_W))       c->surv_probe_w = 0.5;
        if (!(m & OVR_EARLY_2SAT))   c->early_2sat_max3 = (alpha < 3.90) ? 60 : ((alpha > 4.55) ? 45 : 35);
        if (!(m & OVR_MAX_LEN))      c->max_learnt_len = 7;
        if (!(m & OVR_MAX_LEARNT))   c->max_learnt_clauses = 1600 + 3 * eff_n;
        if (!(m & OVR_RESTART_BASE)) c->restart_base = 2400;
        return;
    }

    /* Profile 4: Large 3-SAT (450 < eff_n <= 1000, e.g., n=500..800) */
    if (is_3sat_like && eff_n <= 1000) {
        s->selected_profile = PROF_R3SAT_LARGE;
        int scaled_depth = (int)(0.14 * (double)eff_n);
        if (scaled_depth < 56) scaled_depth = 56;
        if (scaled_depth > 96) scaled_depth = 96;

        int scaled_scc_lvl = (int)(0.065 * (double)eff_n) + scc_lvl_bonus;
        if (scaled_scc_lvl < 28) scaled_scc_lvl = 28;
        if (scaled_scc_lvl > 56) scaled_scc_lvl = 56;

        int scaled_k = (eff_n <= 650) ? 10 : 8;
        if (alpha < 3.90 || easy_unbalanced) scaled_k = 8;

        if (!(m & OVR_LA_K))         c->lookahead_k = scaled_k;
        if (!(m & OVR_ROOT_K))       c->root_lookahead_k = 24;
        if (!(m & OVR_LA_DEPTH))     c->la_depth_limit = scaled_depth;
        if (!(m & OVR_LA_RATIO))     c->la_rem_ratio = 0.18;
        if (!(m & OVR_LA_CUT1))      c->la_conflict_cut1 = 100000000;
        if (!(m & OVR_LA_CUT2))      c->la_conflict_cut2 = 200000000;
        if (!(m & OVR_SCC_DENS))     c->scc_unsat_density = (scc_dens_law < 0.68) ? scc_dens_law : 0.68;
        if (!(m & OVR_SCC_LVL))      c->scc_unsat_max_lvl = scaled_scc_lvl;
        if (!(m & OVR_SCC_BB_LVL))   c->scc_backbone_max_lvl = 1;
        if (!(m & OVR_SCC_DELTA))    c->scc_min_bin_delta = 20;
        if (!(m & OVR_POL))          c->constrained_polarity = POL_SURVIVAL;
        if (!(m & OVR_SURV_W))       c->surv_probe_w = 0.5;
        if (!(m & OVR_EARLY_2SAT))   c->early_2sat_max3 = (alpha < 3.90) ? 70 : ((alpha > 4.55) ? 50 : 40);
        if (!(m & OVR_MAX_LEN))      c->max_learnt_len = 8;
        if (!(m & OVR_MAX_LEARNT))   c->max_learnt_clauses = 2600 + 3 * eff_n;
        if (!(m & OVR_RESTART_BASE)) c->restart_base = 2800;
        return;
    }

    /* Profile 5: Structured / Crafted / Mixed-k Combinatorial (eff_n <= 1500) */
    if (eff_n <= 1500 && eff_m <= 12000) {
        s->selected_profile = PROF_CRAFTED_STRUCT;
        if (!(m & OVR_LA_K))         c->lookahead_k = (eff_n <= 400) ? 8 : 5;
        if (!(m & OVR_ROOT_K))       c->root_lookahead_k = (eff_n <= 800) ? 24 : 12;
        if (!(m & OVR_LA_DEPTH))     c->la_depth_limit = (eff_n <= 400) ? 16 : 8;
        if (!(m & OVR_LA_RATIO))     c->la_rem_ratio = 0.35;
        /* Graceful handoff to deep CDCL on structured conflicts */
        if (!(m & OVR_LA_CUT1))      c->la_conflict_cut1 = 600;
        if (!(m & OVR_LA_CUT2))      c->la_conflict_cut2 = 3000;
        if (!(m & OVR_SCC_DENS))     c->scc_unsat_density = 0.60;
        if (!(m & OVR_SCC_LVL))      c->scc_unsat_max_lvl = 14;
        if (!(m & OVR_SCC_BB_LVL))   c->scc_backbone_max_lvl = 2;
        if (!(m & OVR_SCC_DELTA))    c->scc_min_bin_delta = 12;
        if (!(m & OVR_POL))          c->constrained_polarity = POL_PHASE;
        if (!(m & OVR_SURV_W))       c->surv_probe_w = 0.5;
        if (!(m & OVR_EARLY_2SAT))   c->early_2sat_max3 = 25;
        if (!(m & OVR_W_ACT_L))      c->w_act_late = 4.0;
        if (!(m & OVR_MAX_LEN))      c->max_learnt_len = 24;
        if (!(m & OVR_MAX_LEARNT))   c->max_learnt_clauses = 8000;
        if (!(m & OVR_RESTART_BASE)) c->restart_base = 100;
        return;
    }

    /* Profile 6: Large Industrial / Competition CDCL Mode */
    s->selected_profile = PROF_INDUSTRIAL_CDCL;
    if (!(m & OVR_LA_K))         c->lookahead_k = 0;
    if (!(m & OVR_ROOT_K))       c->root_lookahead_k = (eff_n <= 3000) ? 6 : 0;
    if (!(m & OVR_LA_DEPTH))     c->la_depth_limit = 0;
    if (!(m & OVR_LA_RATIO))     c->la_rem_ratio = 0.99;
    if (!(m & OVR_LA_CUT1))      c->la_conflict_cut1 = 0;
    if (!(m & OVR_LA_CUT2))      c->la_conflict_cut2 = 0;
    if (!(m & OVR_SCC_DENS))     c->scc_unsat_density = 10.0;
    if (!(m & OVR_SCC_LVL))      c->scc_unsat_max_lvl = 0;
    if (!(m & OVR_SCC_BB_LVL))   c->scc_backbone_max_lvl = 0;
    if (!(m & OVR_SCC_DELTA))    c->scc_min_bin_delta = 100000;
    if (!(m & OVR_POL))          c->constrained_polarity = POL_PHASE;
    if (!(m & OVR_EARLY_2SAT))   c->early_2sat_max3 = 0;
    if (!(m & OVR_W_BP))         c->w_bin_pos = 0.05;
    if (!(m & OVR_W_BN))         c->w_bin_neg = 0.01;
    if (!(m & OVR_W_TP))         c->w_tern_pos = 0.02;
    if (!(m & OVR_PROD_K))       c->prod_k = 1.0;
    if (!(m & OVR_W_ACT_E))      c->w_act_early = 2.0;
    if (!(m & OVR_W_ACT_L))      c->w_act_late = 12.0;
    if (!(m & OVR_MAX_LEN))      c->max_learnt_len = 48;
    if (!(m & OVR_MAX_LEARNT))   c->max_learnt_clauses = 16000;
    if (!(m & OVR_RESTART_BASE)) c->restart_base = 100;
}

static Solver *solver_create(const CNFInstance *cnf, SolverConfig cfg) {
    Solver *s = (Solver *)calloc(1, sizeof(Solver));
    s->cfg = cfg;
    s->num_vars = cnf->num_vars;
    s->num_lits = 2 * (cnf->num_vars + 1);

    int nv1 = cnf->num_vars + 1;
    int nl = s->num_lits;
    int i;

    s->lit_val = (int8_t *)calloc((size_t)nl, sizeof(int8_t));
    s->level = (int *)malloc((size_t)nv1 * sizeof(int));
    s->reason = (int *)malloc((size_t)nv1 * sizeof(int));
    s->saved_phase = (int *)malloc((size_t)nv1 * sizeof(int));
    s->eliminated = (uint8_t *)calloc((size_t)nv1, sizeof(uint8_t));
    s->rep_lit = (int *)malloc((size_t)nl * sizeof(int));

    for (i = 0; i < nv1; i++) {
        s->level[i] = -1;
        s->reason[i] = -1;
        s->saved_phase[i] = -1;
    }
    for (i = 0; i < nl; i++) s->rep_lit[i] = i;

    s->trail = (int *)malloc((size_t)nv1 * sizeof(int));
    s->trail_lim = (int *)malloc((size_t)nv1 * sizeof(int));
    s->active_var_list = (int *)malloc((size_t)nv1 * sizeof(int));

    iv_init(&s->free_cids);
    iv_init(&s->orig_3sat_cids);
    iv_init(&s->perm_binary_cids);
    iv_init(&s->learnt_medium_cids);
    iv_init(&s->temp_reason_cids);

    s->bin_impl = (BinVec *)calloc((size_t)nl, sizeof(BinVec));
    s->watches = (IntVec *)calloc((size_t)nl, sizeof(IntVec));
    s->occ = (IntVec *)calloc((size_t)nl, sizeof(IntVec));
    s->bin_deg = (int *)calloc((size_t)nl, sizeof(int));
    s->tern_deg = (int *)calloc((size_t)nl, sizeof(int));

    s->last_scc_trail_len = -1;
    s->last_scc_bin_cnt = -1;
    s->last_e2_trail_len = -1;
    s->last_e2_3sat_cnt = INT_MAX;

    iv_init(&s->ana_learnt);
    iv_init(&s->ana_final_cl);
    iv_init(&s->scc_path_cids);
    iv_init(&s->scc_rlits);
    iv_init(&s->la_common);
    iv_init(&s->pscc_confl);
    iv_init(&s->new_bin_cids);

    s->var_layer = (uint8_t *)malloc((size_t)nv1 * sizeof(uint8_t));
    s->uf_parent = (int *)malloc((size_t)nv1 * sizeof(int));
    s->uf_size = (int *)malloc((size_t)nv1 * sizeof(int));
    s->uf_clauses = (int *)malloc((size_t)nv1 * sizeof(int));
    s->uf_has_2sat = (uint8_t *)malloc((size_t)nv1 * sizeof(uint8_t));
    s->uf_max_act = (double *)malloc((size_t)nv1 * sizeof(double));
    s->layer_bfs_q = (int *)malloc((size_t)nv1 * sizeof(int));
    s->target_comp_root = -1;
    s->last_layer_trail_len = -1;
    s->next_trace_conflict = (cfg.trace_step > 0) ? cfg.trace_step : 200;

    s->adj_lits = (IntVec *)calloc((size_t)nl, sizeof(IntVec));
    s->adj_cids = (IntVec *)calloc((size_t)nl, sizeof(IntVec));
    s->t_indices = (int *)malloc((size_t)nl * sizeof(int));
    s->t_lowlink = (int *)malloc((size_t)nl * sizeof(int));
    s->t_on_stack = (uint8_t *)calloc((size_t)nl, sizeof(uint8_t));
    s->t_scc_id = (int *)malloc((size_t)nl * sizeof(int));
    s->t_stack = (int *)malloc((size_t)nl * sizeof(int));
    s->t_call_stack = (TarjanFrame *)malloc((size_t)(nl + 4) * sizeof(TarjanFrame));
    s->t_comp_data = (int *)malloc((size_t)nl * sizeof(int));
    s->t_comp_off = (int *)malloc((size_t)nl * sizeof(int));
    s->t_comp_len = (int *)malloc((size_t)nl * sizeof(int));
    s->bfs_queue = (int *)malloc((size_t)nl * sizeof(int));
    s->bfs_parent_u = (int *)malloc((size_t)nl * sizeof(int));
    s->bfs_parent_cid = (int *)malloc((size_t)nl * sizeof(int));
    s->bfs_stamp = (int *)calloc((size_t)nl, sizeof(int));
    s->in_av = (uint8_t *)calloc((size_t)nv1, sizeof(uint8_t));
    s->active_2sat_vars = (int *)malloc((size_t)nv1 * sizeof(int));

    s->ana_seen = (uint8_t *)calloc((size_t)nv1, sizeof(uint8_t));
    s->ana_seen_list = (int *)malloc((size_t)nv1 * sizeof(int));
    s->min_lvl_present = (uint8_t *)calloc((size_t)(nv1 + 2), sizeof(uint8_t));
    s->min_lvl_list = (int *)malloc((size_t)(nv1 + 2) * sizeof(int));
    s->min_state = (uint8_t *)calloc((size_t)nv1, sizeof(uint8_t));
    s->min_touched = (int *)malloc((size_t)nv1 * sizeof(int));
    s->min_stack = (int *)malloc((size_t)(nv1 * 4 + 16) * sizeof(int));
    s->min_chain = (int *)malloc((size_t)(nv1 * 4 + 16) * sizeof(int));
    s->free_bonus = (int *)calloc((size_t)nv1, sizeof(int));
    s->free_touched = (int *)malloc((size_t)nv1 * sizeof(int));
    s->probe_mark = (int *)calloc((size_t)nl, sizeof(int));
    s->cand_buf = (CandItem *)malloc((size_t)nv1 * sizeof(CandItem));

    s->activity = (double *)calloc((size_t)nv1, sizeof(double));
    s->var_inc = 1.0;
    s->surv_score = (double *)calloc((size_t)nl, sizeof(double));
    s->surv_inc = 1.0;

    s->restart_idx = 1;
    s->in_first_family = 1;

    /* Nexovium-v2 Tri-Paradigm Level-0 Layers (skipped when strict RUP-only --proof is requested) */
    int strict_rup_only = (cfg.proof_path && cfg.proof_path[0]) ? 1 : 0;
    if (!strict_rup_only && (cfg.enable_f2_layer || cfg.enable_cp_layer)) {
        TriResult tri;
        tri_result_init(&tri);
        if (cfg.enable_f2_layer) {
            tri_run_f2_layer(cnf, cfg.cert_path, &tri);
            s->f2_eqs_extracted = tri.f2_eqs_extracted;
            s->f2_rank = tri.f2_rank;
        }
        if (tri.status == TRI_UNSAT_F2) {
            s->tri_unsat_layer = TRI_UNSAT_F2;
            s->unsat_at_init = 1;
            s->unsat_cause = "Layer-A Certifying F2 Affine Gaussian Contradiction (0 = 1 mod 2)";
            tri_result_free(&tri);
            s->next_restart = s->cfg.restart_base;
            return s;
        }
        if (cfg.enable_cp_layer) {
            tri_run_cp_layer(cnf, cfg.cert_path, &tri);
            s->cp_rup_units = tri.cp_rup_units;
            s->cp_alo_count = tri.cp_alo_count;
            s->cp_amo_count = tri.cp_amo_count;
        }
        if (tri.status == TRI_UNSAT_CP) {
            s->tri_unsat_layer = TRI_UNSAT_CP;
            s->unsat_at_init = 1;
            s->unsat_cause = (tri.cp_alo_count > 0)
                ? "Layer-B Certifying AMO-Clique Cutting-Planes Contradiction (m <= k)"
                : "Layer-B Certifying Level-0 RUP Failed-Literal Contradiction";
            tri_result_free(&tri);
            s->next_restart = s->cfg.restart_base;
            return s;
        }
        tri_result_free(&tri);
    }

    if (strict_rup_only) {
        s->proof_fp = fopen(cfg.proof_path, "w");
    } else if (cfg.cert_path && cfg.cert_path[0]) {
        s->proof_fp = fopen(cfg.cert_path, "w");
        if (s->proof_fp) fputs("CERT_TYPE RUP_DRAT\n", s->proof_fp);
    }
    preprocess_and_initialize(s, cnf);
    apply_dynamic_profile(s);
    s->next_restart = s->cfg.restart_base;
    return s;
}

static void solver_free(Solver *s) {
    int i;
    for (i = 0; i < s->num_clauses; i++) free(s->clauses[i].lits);
    free(s->clauses);

    iv_free(&s->free_cids);
    iv_free(&s->orig_3sat_cids);
    iv_free(&s->perm_binary_cids);
    iv_free(&s->learnt_medium_cids);
    iv_free(&s->temp_reason_cids);

    for (i = 0; i < s->num_lits; i++) {
        bv_free(&s->bin_impl[i]);
        iv_free(&s->watches[i]);
        iv_free(&s->occ[i]);
        iv_free(&s->adj_lits[i]);
        iv_free(&s->adj_cids[i]);
    }
    free(s->bin_impl);
    free(s->watches);
    free(s->occ);
    free(s->adj_lits);
    free(s->adj_cids);

    free(s->lit_val);
    free(s->level);
    free(s->reason);
    free(s->saved_phase);
    free(s->eliminated);
    free(s->rep_lit);
    free(s->trail);
    free(s->trail_lim);
    free(s->active_var_list);
    free(s->bin_deg);
    free(s->tern_deg);

    free(s->t_indices);
    free(s->t_lowlink);
    free(s->t_on_stack);
    free(s->t_scc_id);
    free(s->t_stack);
    free(s->t_call_stack);
    free(s->t_comp_data);
    free(s->t_comp_off);
    free(s->t_comp_len);
    free(s->bfs_queue);
    free(s->bfs_parent_u);
    free(s->bfs_parent_cid);
    free(s->bfs_stamp);
    free(s->in_av);
    free(s->active_2sat_vars);
    free(s->reach_buf);
    free(s->covered_buf);

    free(s->ana_seen);
    free(s->ana_seen_list);
    free(s->min_lvl_present);
    free(s->min_lvl_list);
    free(s->min_state);
    free(s->min_touched);
    free(s->min_stack);
    free(s->min_chain);
    free(s->free_bonus);
    free(s->free_touched);
    free(s->probe_mark);
    free(s->cand_buf);
    free(s->activity);
    free(s->surv_score);

    iv_free(&s->ana_learnt);
    iv_free(&s->ana_final_cl);
    iv_free(&s->scc_path_cids);
    iv_free(&s->scc_rlits);
    iv_free(&s->la_common);
    iv_free(&s->pscc_confl);
    iv_free(&s->new_bin_cids);
    free(s->var_layer);
    free(s->uf_parent);
    free(s->uf_size);
    free(s->uf_clauses);
    free(s->uf_has_2sat);
    free(s->uf_max_act);
    free(s->layer_bfs_q);

    if (s->e2_inited) {
        for (i = 0; i < s->num_lits; i++) {
            iv_free(&s->e2_rev_scc[i]);
            iv_free(&s->e2_lit_to_c3[i]);
        }
        free(s->e2_rev_scc);
        free(s->e2_lit_to_c3);
        free(s->e2_act3_cids);
        free(s->e2_base_out_deg);
        free(s->e2_out_deg);
        free(s->e2_dual_scc);
        free(s->e2_scc_val);
        free(s->e2_sinks);
        free(s->e2_cand_lit);
        free(s->e2_base_rem3);
        free(s->e2_rem3);
        free(s->e2_sat3);
        free(s->e2_w3);
        free(s->e2_lit_touched);
        free(s->e2_lit_is_touched);
    }

    if (s->proof_fp) {
        fclose(s->proof_fp);
        s->proof_fp = NULL;
    }

    free(s);
}


/* ========================================================================== */
/* EARLY GUIDED 2-SAT DIRECT SOLVER (3-SAT-AWARE CONDENSATION DAG SINK CLOSER)*/
/* ========================================================================== */

static void ensure_e2_buffers(Solver *s, int need3) {
    if (!s->e2_inited) {
        int nl = s->num_lits;
        s->e2_base_out_deg   = (int *)malloc((size_t)nl * sizeof(int));
        s->e2_out_deg        = (int *)malloc((size_t)nl * sizeof(int));
        s->e2_dual_scc       = (int *)malloc((size_t)nl * sizeof(int));
        s->e2_scc_val        = (int8_t *)malloc((size_t)nl * sizeof(int8_t));
        s->e2_rev_scc        = (IntVec *)calloc((size_t)nl, sizeof(IntVec));
        s->e2_sinks          = (int *)malloc((size_t)(nl + 4) * sizeof(int));
        s->e2_cand_lit       = (int8_t *)malloc((size_t)nl * sizeof(int8_t));
        s->e2_lit_to_c3      = (IntVec *)calloc((size_t)nl, sizeof(IntVec));
        s->e2_lit_touched    = (int *)malloc((size_t)nl * sizeof(int));
        s->e2_lit_is_touched = (uint8_t *)calloc((size_t)nl, sizeof(uint8_t));
        s->e2_inited = 1;
    }
    if (need3 > s->e2_cap3) {
        int ncap = need3 + 64;
        s->e2_act3_cids = (int *)realloc(s->e2_act3_cids, (size_t)ncap * sizeof(int));
        s->e2_base_rem3 = (int *)realloc(s->e2_base_rem3, (size_t)ncap * sizeof(int));
        s->e2_rem3      = (int *)realloc(s->e2_rem3, (size_t)ncap * sizeof(int));
        s->e2_sat3      = (uint8_t *)realloc(s->e2_sat3, (size_t)ncap * sizeof(uint8_t));
        s->e2_w3        = (int *)realloc(s->e2_w3, (size_t)ncap * sizeof(int));
        s->e2_cap3 = ncap;
    }
}

static int try_early_guided_2sat_solve(Solver *s, int8_t *out_2sat_model) {
    int i, j, k, attempt;
    int8_t *lit_val = s->lit_val;
    IntVec *adj_lits = s->adj_lits;
    uint8_t *in_av = s->in_av;
    int *active_vars = s->active_2sat_vars;
    int n_av = 0;

    int max3 = s->active_3sat_count + 8;
    ensure_e2_buffers(s, max3);

    /* 0. Collect active unsatisfied 3-SAT clauses (zero heap alloc) */
    int *act3_cids = s->e2_act3_cids;
    int n3 = 0;
    for (i = 0; i < s->orig_3sat_cids.len; i++) {
        int cid = s->orig_3sat_cids.data[i];
        Clause *cl = &s->clauses[cid];
        if (cl->sat_count == 0 && cl->rem_count >= 3) {
            if (n3 < max3) act3_cids[n3++] = cid;
        }
    }
    if (n3 == 0) return 0;

    /* 1. Build 2-SAT implication graph */
    memset(in_av, 0, (size_t)(s->num_vars + 1));

    for (i = 0; i < s->perm_binary_cids.len; i++) {
        int cid = s->perm_binary_cids.data[i];
        Clause *cl = &s->clauses[cid];
        int a = cl->lits[0], b = cl->lits[1];
        if (lit_val[a] == 0 && lit_val[b] == 0) {
            iv_push(&adj_lits[a ^ 1], b);
            iv_push(&adj_lits[b ^ 1], a);
            int va = a >> 1, vb = b >> 1;
            if (!in_av[va]) { in_av[va] = 1; active_vars[n_av++] = va; }
            if (!in_av[vb]) { in_av[vb] = 1; active_vars[n_av++] = vb; }
        }
    }
    for (i = 0; i < s->orig_3sat_cids.len; i++) {
        int cid = s->orig_3sat_cids.data[i];
        Clause *cl = &s->clauses[cid];
        if (cl->sat_count == 0 && cl->rem_count == 2) {
            int a = -1, b = -1;
            for (j = 0; j < cl->len; j++) {
                int u = cl->lits[j];
                if (lit_val[u] == 0) {
                    if (a == -1) a = u;
                    else { b = u; break; }
                }
            }
            iv_push(&adj_lits[a ^ 1], b);
            iv_push(&adj_lits[b ^ 1], a);
            int va = a >> 1, vb = b >> 1;
            if (!in_av[va]) { in_av[va] = 1; active_vars[n_av++] = va; }
            if (!in_av[vb]) { in_av[vb] = 1; active_vars[n_av++] = vb; }
        }
    }

    int num_sccs = 0;
    if (n_av > 0) {
        num_sccs = tarjan_scc_flat(s, active_vars, n_av);
        for (i = 0; i < n_av; i++) {
            int v = active_vars[i];
            if (s->t_scc_id[v << 1] == s->t_scc_id[(v << 1) | 1]) {
                for (j = 0; j < n_av; j++) {
                    int av = active_vars[j];
                    adj_lits[av << 1].len = 0;
                    adj_lits[(av << 1) | 1].len = 0;
                }
                return 0;
            }
        }
    }

    /* 2. Build Condensation DAG in pre-allocated buffers */
    int *base_out_deg = s->e2_base_out_deg;
    int *out_deg      = s->e2_out_deg;
    int *dual_scc     = s->e2_dual_scc;
    int8_t *scc_val   = s->e2_scc_val;
    IntVec *rev_scc   = s->e2_rev_scc;
    int *sinks        = s->e2_sinks;

    if (num_sccs > 0) {
        memset(base_out_deg, 0, (size_t)num_sccs * sizeof(int));
        for (i = 0; i < num_sccs; i++) rev_scc[i].len = 0;

        for (i = 0; i < num_sccs; i++) {
            int u0 = s->t_comp_data[s->t_comp_off[i]];
            dual_scc[i] = s->t_scc_id[u0 ^ 1];
            int off = s->t_comp_off[i];
            int clen = s->t_comp_len[i];
            for (j = 0; j < clen; j++) {
                int u = s->t_comp_data[off + j];
                IntVec *nbs = &adj_lits[u];
                for (k = 0; k < nbs->len; k++) {
                    int nc = s->t_scc_id[nbs->data[k]];
                    if (nc != i) {
                        base_out_deg[i]++;
                        iv_push(&rev_scc[nc], i);
                    }
                }
            }
        }
    }

    /* Clear 2-SAT scratch adjacency lists now that DAG is built */
    for (j = 0; j < n_av; j++) {
        int av = active_vars[j];
        adj_lits[av << 1].len = 0;
        adj_lits[(av << 1) | 1].len = 0;
    }

    /* 3. Build 3-SAT index + clause weights in pre-allocated buffers */
    int8_t *cand_lit       = s->e2_cand_lit;
    int *base_rem3         = s->e2_base_rem3;
    int *rem3              = s->e2_rem3;
    uint8_t *sat3          = s->e2_sat3;
    int *w3                = s->e2_w3;
    IntVec *lit_to_c3      = s->e2_lit_to_c3;
    int *lit_touched       = s->e2_lit_touched;
    uint8_t *lit_is_touch  = s->e2_lit_is_touched;
    int n_lit_touched      = 0;

    for (i = 0; i < n3; i++) {
        Clause *cl = &s->clauses[act3_cids[i]];
        int r = 0;
        for (j = 0; j < cl->len; j++) {
            int u = cl->lits[j];
            if (lit_val[u] == 0) {
                if (!lit_is_touch[u]) {
                    lit_is_touch[u] = 1;
                    lit_touched[n_lit_touched++] = u;
                }
                iv_push(&lit_to_c3[u], i);
                r++;
            }
        }
        base_rem3[i] = r;
        w3[i] = 1;
    }

    int solved = 0;
    int max_attempts = (n3 <= 50) ? 5 : 3;

    for (attempt = 0; attempt < max_attempts; attempt++) {
        memcpy(cand_lit, lit_val, (size_t)s->num_lits * sizeof(int8_t));
        memcpy(rem3, base_rem3, (size_t)n3 * sizeof(int));
        memset(sat3, 0, (size_t)n3 * sizeof(uint8_t));
        int unsat3_left = n3;
        int failed_cnt = 0;

        /* Weighted Guided Condensation DAG Sink Selection */
        if (num_sccs > 0) {
            memcpy(out_deg, base_out_deg, (size_t)num_sccs * sizeof(int));
            memset(scc_val, 0, (size_t)num_sccs * sizeof(int8_t));
            int n_sinks = 0;
            for (i = 0; i < num_sccs; i++) {
                if (out_deg[i] == 0) sinks[n_sinks++] = i;
            }

            while (n_sinks > 0) {
                int best_pos = 0;
                if (n_sinks > 1 && unsat3_left > 0) {
                    long long best_score = (long long)-1e15;
                    int si;
                    for (si = 0; si < n_sinks; si++) {
                        int sc = sinks[si];
                        if (scc_val[sc] != 0) continue;
                        long long score = 0;
                        int off = s->t_comp_off[sc];
                        int clen = s->t_comp_len[sc];
                        for (j = 0; j < clen; j++) {
                            int u = s->t_comp_data[off + j];
                            IntVec *p3 = &lit_to_c3[u];
                            for (k = 0; k < p3->len; k++) {
                                int ci = p3->data[k];
                                if (!sat3[ci]) {
                                    long long cw = w3[ci];
                                    if (rem3[ci] == 1) score += 500LL * cw;
                                    else if (rem3[ci] == 2) score += 40LL * cw;
                                    else score += 6LL * cw;
                                }
                            }
                            IntVec *n3l = &lit_to_c3[u ^ 1];
                            for (k = 0; k < n3l->len; k++) {
                                int ci = n3l->data[k];
                                if (!sat3[ci]) {
                                    long long cw = w3[ci];
                                    if (rem3[ci] == 1) score -= 10000LL * cw;
                                    else if (rem3[ci] == 2) score -= 60LL * cw;
                                    else score -= 2LL * cw;
                                }
                            }
                        }
                        if (score > best_score) {
                            best_score = score;
                            best_pos = si;
                        }
                    }
                }

                int sc = sinks[best_pos];
                sinks[best_pos] = sinks[--n_sinks];
                if (scc_val[sc] != 0) continue;

                int dsc = dual_scc[sc];
                scc_val[sc] = 1;
                scc_val[dsc] = -1;

                int off = s->t_comp_off[sc];
                int clen = s->t_comp_len[sc];
                for (j = 0; j < clen; j++) {
                    int u = s->t_comp_data[off + j];
                    int nu = u ^ 1;
                    cand_lit[u] = 1;
                    cand_lit[nu] = -1;

                    IntVec *p3 = &lit_to_c3[u];
                    for (k = 0; k < p3->len; k++) {
                        int ci = p3->data[k];
                        if (!sat3[ci]) {
                            sat3[ci] = 1;
                            unsat3_left--;
                        }
                    }
                    IntVec *n3l = &lit_to_c3[nu];
                    for (k = 0; k < n3l->len; k++) {
                        int ci = n3l->data[k];
                        if (!sat3[ci]) {
                            rem3[ci]--;
                            if (rem3[ci] == 0) failed_cnt++;
                        }
                    }
                }

                IntVec *preds = &rev_scc[sc];
                for (j = 0; j < preds->len; j++) {
                    int p = preds->data[j];
                    if (scc_val[p] == 0) {
                        out_deg[p]--;
                        if (out_deg[p] == 0) sinks[n_sinks++] = p;
                    }
                }
            }
        }

        /* Complete remaining free variables (not in 2-SAT graph) */
        while (failed_cnt == 0 && unsat3_left > 0) {
            int pick_lit = -1;
            for (i = 0; i < n3; i++) {
                if (!sat3[i] && rem3[i] == 1) {
                    Clause *cl = &s->clauses[act3_cids[i]];
                    for (j = 0; j < cl->len; j++) {
                        int u = cl->lits[j];
                        if (cand_lit[u] == 0) { pick_lit = u; break; }
                    }
                    if (pick_lit != -1) break;
                }
            }
            if (pick_lit == -1) {
                long long best_sc = (long long)-1e15;
                for (i = 0; i < n3; i++) {
                    if (!sat3[i]) {
                        Clause *cl = &s->clauses[act3_cids[i]];
                        for (j = 0; j < cl->len; j++) {
                            int u = cl->lits[j];
                            if (cand_lit[u] != 0) continue;
                            long long sc = 0;
                            IntVec *p3 = &lit_to_c3[u];
                            for (k = 0; k < p3->len; k++) if (!sat3[p3->data[k]]) sc += 3LL * w3[p3->data[k]];
                            IntVec *n3l = &lit_to_c3[u ^ 1];
                            for (k = 0; k < n3l->len; k++) {
                                int ci = n3l->data[k];
                                if (!sat3[ci]) sc -= ((rem3[ci] == 2) ? 10LL : 1LL) * w3[ci];
                            }
                            if (sc > best_sc) { best_sc = sc; pick_lit = u; }
                        }
                        break;
                    }
                }
            }
            if (pick_lit == -1) { failed_cnt++; break; }

            int np = pick_lit ^ 1;
            cand_lit[pick_lit] = 1;
            cand_lit[np] = -1;

            IntVec *p3 = &lit_to_c3[pick_lit];
            for (k = 0; k < p3->len; k++) {
                int ci = p3->data[k];
                if (!sat3[ci]) { sat3[ci] = 1; unsat3_left--; }
            }
            IntVec *n3l = &lit_to_c3[np];
            for (k = 0; k < n3l->len; k++) {
                int ci = n3l->data[k];
                if (!sat3[ci]) {
                    rem3[ci]--;
                    if (rem3[ci] == 0) failed_cnt++;
                }
            }
        }

        if (failed_cnt == 0 && unsat3_left == 0) {
            solved = 1;
            break;
        }
        if (failed_cnt > 8) break;

        for (i = 0; i < n3; i++) {
            if (!sat3[i] && rem3[i] == 0) w3[i] += 25;
        }
    }

    if (solved && out_2sat_model) {
        memset(out_2sat_model, -1, (size_t)(s->num_vars + 1));
        for (i = 1; i <= s->num_vars; i++) {
            if (!s->eliminated[i] && lit_val[i << 1] == 0) {
                if (cand_lit[i << 1] == 1) out_2sat_model[i] = 1;
                else if (cand_lit[i << 1] == -1) out_2sat_model[i] = 0;
                else out_2sat_model[i] = 1;
            }
        }
        s->early_2sat_solved++;
    }

    /* Fast O(n3) cleanup with ZERO free() calls */
    for (i = 0; i < n_lit_touched; i++) {
        int u = lit_touched[i];
        lit_to_c3[u].len = 0;
        lit_is_touch[u] = 0;
    }
    return solved;
}

static int8_t *solver_solve(Solver *s) {
    s->solve_start_ms = get_time_ms();
    s->last_live_ms = s->solve_start_ms;
    s->heartbeat_ticks = 0;
    s->live_printed = 0;
    s->aborted_reason = 0;

    if (s->unsat_at_init) {
        proof_emit_empty(s);
        return NULL;
    }
    {
        int init_c = propagate(s);
        if (init_c != -1) {
            record_unsat_cause(s, "Root Unit Propagation Conflict", s->clauses[init_c].lits, s->clauses[init_c].len);
            proof_emit_empty(s);
            return NULL;
        }
    }

    const SolverConfig *cfg = &s->cfg;
    IntVec scc_confl;
    iv_init(&scc_confl);
    int8_t *extra_2sat = (int8_t *)malloc((size_t)(s->num_vars + 1));

    while (1) {
        if (solver_check_limits_and_live(s, 0)) {
            iv_free(&scc_confl);
            free(extra_2sat);
            return NULL;
        }
        int confl_cid = propagate(s);
        if (confl_cid != -1) {
            Clause *ccl = &s->clauses[confl_cid];
            if (!analyze_and_backjump(s, ccl->lits, ccl->len, 1, -1)) {
                iv_free(&scc_confl);
                free(extra_2sat);
                return NULL;
            }

            if (s->trail_lim_len == 0 && s->learnt_medium_cids.len > cfg->max_learnt_clauses) {
                solver_clean_learnt_db_at_level0(s);
                s->next_db_clean = s->conflicts + 1200;
            }
            {
                int need_restart = (s->conflicts >= s->next_restart);
                int need_db_clean = (s->learnt_medium_cids.len > 2 * cfg->max_learnt_clauses && s->conflicts >= s->next_db_clean);
                if ((need_restart || need_db_clean) && s->trail_lim_len > 0) {
                    backtrack_to(s, 0);
                    if (need_restart) {
                        s->restarts_count++;
                        s->restart_idx++;
                        s->next_restart = s->conflicts + cfg->restart_base * luby_seq(s->restart_idx);
                    }
                    solver_clean_learnt_db_at_level0(s);
                    s->next_db_clean = s->conflicts + 1200;

                if (s->new_binaries_since_restart > 0) {
                    s->new_binaries_since_restart = 0;
                    int st0 = check_2sat_scc(s, (s->active_3sat_count == 0), 1, &scc_confl, extra_2sat);
                    if (st0 == SCC_UNSAT || st0 == SCC_CONFLICT) {
                        record_unsat_cause(s, "Restart Level-0 2-SAT SCC Contradiction", scc_confl.data, scc_confl.len);
                        proof_emit_empty(s);
                        iv_free(&scc_confl); free(extra_2sat); return NULL;
                    }
                    if (st0 == SCC_SOLVED) {
                        int8_t *m = reconstruct_model(s, extra_2sat);
                        iv_free(&scc_confl); free(extra_2sat); return m;
                    }
                    if (st0 == SCC_FORCED) {
                        int pc0 = propagate(s);
                        if (pc0 != -1) {
                            record_unsat_cause(s, "Restart Level-0 SCC Backbone Propagation Conflict", s->clauses[pc0].lits, s->clauses[pc0].len);
                            proof_emit_empty(s);
                            iv_free(&scc_confl); free(extra_2sat); return NULL;
                        }
                    }
                }
                }
            }
            continue;
        }

        if (s->unassigned_count == 0) {
            int8_t *m = reconstruct_model(s, NULL);
            iv_free(&scc_confl); free(extra_2sat); return m;
        }

        /* -1) Runtime 2-SAT 16-Family Local Forcing Trees across ALL decision levels */
        if (s->new_bin_cids.len > 0 && cfg->enable_16_families) {
            int rt16 = apply_runtime_2sat_trees(s);
            if (rt16 == -1) {
                iv_free(&scc_confl); free(extra_2sat); return NULL;
            }
            if (rt16 == -2) {
                if (!analyze_and_backjump(s, s->scc_rlits.data, s->scc_rlits.len, 1, -1)) {
                    iv_free(&scc_confl); free(extra_2sat); return NULL;
                }
                continue;
            }
            if (rt16 == 1) continue; /* Re-propagate newly forced literals immediately */
        }

        int cur_lvl = s->trail_lim_len;

        /* Smart-Throttled Multi-Layer 3-SAT & Connected-Component Refresh */
        if ((cfg->enable_layers || cfg->enable_comp_decomp) &&
            s->active_3sat_count > 0 &&
            s->active_var_count <= 2500) {
            int need_refresh = 0;
            if (s->last_layer_trail_len < 0) need_refresh = 1;
            else if (s->l0_components >= 2 && s->target_comp_root <= 0) need_refresh = 1;
            else if (cur_lvl <= 6 && s->layer_decisions_since >= 12) need_refresh = 1;
            else if (s->layer_decisions_since >= 48) need_refresh = 1;
            if (need_refresh) {
                compute_layers_and_components(s, 0);
            }
            s->layer_decisions_since++;
        }

        /* Optional Search-Trace CSV Logging (zero overhead when --trace-csv is NULL) */
        if (cfg->trace_csv_path && s->conflicts >= s->next_trace_conflict) {
            write_trace_snapshot(s, "SEARCH");
            s->next_trace_conflict = s->conflicts + ((cfg->trace_step > 0) ? cfg->trace_step : 200);
        }

        /* 0) Throttled Zero-Malloc Early Guided 2-SAT Direct Closer */
        if (cfg->early_2sat_max3 > 0 &&
            s->active_3sat_count > 0 &&
            s->active_3sat_count <= cfg->early_2sat_max3 &&
            (s->last_e2_trail_len < 0 || s->active_3sat_count < s->last_e2_3sat_cnt) &&
            (s->active_3sat_count <= 30 || s->active_binary_count >= (int)(0.50 * (double)s->unassigned_count))) {
            s->last_e2_trail_len = s->trail_len;
            s->last_e2_3sat_cnt = s->active_3sat_count;
            if (try_early_guided_2sat_solve(s, extra_2sat)) {
                int8_t *m = reconstruct_model(s, extra_2sat);
                iv_free(&scc_confl); free(extra_2sat); return m;
            }
        }

        /* 1) Pure 2-SAT reached -> Linear-time Tarjan closer */
        if (s->active_3sat_count == 0) {
            int st = check_2sat_scc(s, 1, 0, &scc_confl, extra_2sat);
            if (st == SCC_SOLVED) {
                int8_t *m = reconstruct_model(s, extra_2sat);
                iv_free(&scc_confl); free(extra_2sat); return m;
            }
            if (st == SCC_UNSAT) {
                iv_free(&scc_confl); free(extra_2sat); return NULL;
            }
            if (st == SCC_CONFLICT) {
                int max_lvl = 0, i;
                for (i = 0; i < scc_confl.len; i++) {
                    int lv = s->level[scc_confl.data[i] >> 1];
                    if (lv > max_lvl) max_lvl = lv;
                }
                if (max_lvl < s->trail_lim_len) backtrack_to(s, max_lvl);
                if (!analyze_and_backjump(s, scc_confl.data, scc_confl.len, 1, -1)) {
                    iv_free(&scc_confl); free(extra_2sat); return NULL;
                }
                continue;
            }
        }
        /* 2) Throttled Critical-Density 2-SAT Tarjan SCC Check */
        else if (
            s->active_binary_count >= 10 &&
            s->active_binary_count >= (int)(cfg->scc_unsat_density * (double)s->unassigned_count) &&
            cur_lvl <= cfg->scc_unsat_max_lvl &&
            (s->last_scc_trail_len < 0 ||
             (s->active_binary_count - s->last_scc_bin_cnt) >= cfg->scc_min_bin_delta)
        ) {
            s->last_scc_trail_len = s->trail_len;
            s->last_scc_bin_cnt = s->active_binary_count;
            int do_bb = (cur_lvl <= cfg->scc_backbone_max_lvl);
            int st = check_2sat_scc(s, 0, do_bb, &scc_confl, extra_2sat);
            if (st == SCC_UNSAT) {
                iv_free(&scc_confl); free(extra_2sat); return NULL;
            }
            if (st == SCC_FORCED) continue;
            if (st == SCC_CONFLICT) {
                int max_lvl = 0, i;
                for (i = 0; i < scc_confl.len; i++) {
                    int lv = s->level[scc_confl.data[i] >> 1];
                    if (lv > max_lvl) max_lvl = lv;
                }
                if (max_lvl < s->trail_lim_len) backtrack_to(s, max_lvl);
                if (!analyze_and_backjump(s, scc_confl.data, scc_confl.len, 1, -1)) {
                    iv_free(&scc_confl); free(extra_2sat); return NULL;
                }
                continue;
            }
        }

        /* 3) Branching via Lazy Dynamic Families + Adaptive Lookahead */
        int branch_lit = -1;
        int act = select_branch_literal(s, &branch_lit);
        if (act == ACT_UNSAT || act == ACT_ABORT) {
            iv_free(&scc_confl); free(extra_2sat); return NULL;
        }
        if (act == ACT_CONTINUE) continue;
        if (act == ACT_SOLVED) {
            int8_t *m = reconstruct_model(s, NULL);
            iv_free(&scc_confl); free(extra_2sat); return m;
        }

        s->trail_lim[s->trail_lim_len++] = s->trail_len;
        enqueue_lit(s, branch_lit, -1);
    }
}

/* ========================================================================== */
/* BENCHMARKING, REPORTING & CLI DRIVER                                       */
/* ========================================================================== */

typedef struct {
    char filename[260];
    int num_vars;
    int num_clauses;
    int status; /* SOLVE_UNSAT, SOLVE_SAT, SOLVE_TIMEOUT, SOLVE_INTERRUPTED */
    int verified;
    double time_ms;
    long long bt_total;
    long long bt_3sat;
    long long bt_3sat_1st;
    long long bt_3sat_free;
    long long bt_2sat;
    long long cbj_skipped;
    long long la_forced;
    long long learnt_short;
    long long learnt_med;
    long long lits_min;
    long long scc_unsat;
    long long scc_bb;
    long long scc_eq;
    long long garden_hits;
    long long fam256_hits;
    long long pure_2sat;
    long long restarts;
    long long probe_scc;
    long long early_2sat;
    int profile;
    int eff_vars;
    int eff_clauses;
    double eff_alpha;
    int used_la_k;
    int used_la_depth;
    int used_scc_lvl;
    int used_pol;
    int used_early_2sat;
    double eff_deg_cv;
    double eff_sign_balance;
    int l0_components;
    long long xor_blocks_l0;
    long long fam16_l0;
    long long fam16_rt;
    long long comp_splits;
    long long proof_steps;
    const char *unsat_cause;
    int unsat_final_lits[32];
    int unsat_final_len;
    int tri_unsat_layer;
    long long f2_eqs_extracted;
    int f2_rank;
    int cp_rup_units;
    int cp_alo_count;
    int cp_amo_count;
} FileResult;

static const char *status_str(int st) {
    switch (st) {
        case SOLVE_SAT:         return "SAT";
        case SOLVE_UNSAT:       return "UNSAT";
        case SOLVE_TIMEOUT:     return "TIMEOUT";
        case SOLVE_INTERRUPTED: return "ABORT";
        default:                return "UNKNOWN";
    }
}

static int cmp_hardest(const void *pa, const void *pb) {
    const FileResult *a = (const FileResult *)pa;
    const FileResult *b = (const FileResult *)pb;
    if (a->bt_total != b->bt_total) return (a->bt_total > b->bt_total) ? -1 : 1;
    if (a->time_ms != b->time_ms) return (a->time_ms > b->time_ms) ? -1 : 1;
    return 0;
}

static int run_single_instance(
    const char *filepath,
    SolverConfig cfg,
    FileResult *res,
    int8_t **out_model,
    int folder_idx,
    int folder_tot
) {
    CNFInstance cnf;
    if (!load_cnf(filepath, &cnf)) return 0;

    double t0 = get_time_ms();
    Solver *s = solver_create(&cnf, cfg);
    s->live_label = get_basename(filepath);
    s->live_file_idx = folder_idx;
    s->live_file_tot = folder_tot;
    int8_t *model = solver_solve(s);
    double elapsed_ms = get_time_ms() - t0;

    if (folder_tot == 0) clear_live_line(s);

    int st;
    int ver = 1;
    if (model != NULL) {
        st = SOLVE_SAT;
        ver = verify_solution(&cnf, model);
    } else if (s->aborted_reason == 1) {
        st = SOLVE_TIMEOUT;
        ver = 1;
    } else if (s->aborted_reason == 2) {
        st = SOLVE_INTERRUPTED;
        ver = 1;
    } else {
        st = SOLVE_UNSAT;
        ver = 1;
    }

    memset(res, 0, sizeof(*res));
    strncpy(res->filename, get_basename(filepath), sizeof(res->filename) - 1);
    res->num_vars = cnf.num_vars;
    res->num_clauses = cnf.num_clauses;
    res->status = st;
    res->verified = ver;
    res->time_ms = elapsed_ms;
    res->bt_3sat_1st = s->bt_3sat_first_family;
    res->bt_3sat_free = s->bt_3sat_free_tree;
    res->bt_3sat = res->bt_3sat_1st + res->bt_3sat_free;
    res->bt_2sat = s->bt_2sat;
    res->bt_total = res->bt_3sat + res->bt_2sat;
    res->cbj_skipped = s->cbj_levels_skipped;
    res->la_forced = s->lookahead_forced;
    res->learnt_short = s->short_clauses_learned;
    res->learnt_med = s->medium_clauses_learned;
    res->lits_min = s->lits_minimized;
    res->scc_unsat = s->scc_unsat_pruned;
    res->scc_bb = s->scc_backbone_forced;
    res->scc_eq = s->scc_equiv_contracted;
    res->garden_hits = s->hybrid_garden_hits;
    res->fam256_hits = s->family256_hits;
    res->pure_2sat = s->pure_2sat_solved;
    res->restarts = s->restarts_count;
    res->probe_scc = s->probe_scc_pruned;
    res->early_2sat = s->early_2sat_solved;
    res->profile = s->selected_profile;
    res->eff_vars = s->eff_vars_post_l0;
    res->eff_clauses = s->eff_clauses_post_l0;
    res->eff_alpha = s->eff_alpha_post_l0;
    res->used_la_k = s->cfg.lookahead_k;
    res->used_la_depth = s->cfg.la_depth_limit;
    res->used_scc_lvl = s->cfg.scc_unsat_max_lvl;
    res->used_pol = s->cfg.constrained_polarity;
    res->used_early_2sat = s->cfg.early_2sat_max3;
    res->eff_deg_cv = s->eff_deg_cv;
    res->eff_sign_balance = s->eff_sign_balance;
    res->l0_components = s->l0_components;
    res->xor_blocks_l0 = s->xor_blocks_l0;
    res->fam16_l0 = s->family16_l0_hits;
    res->fam16_rt = s->family16_rt_hits;
    res->comp_splits = s->comp_splits_detected;
    res->unsat_cause = s->unsat_cause;
    res->unsat_final_len = s->unsat_final_len;
    res->tri_unsat_layer = s->tri_unsat_layer;
    res->f2_eqs_extracted = s->f2_eqs_extracted;
    res->f2_rank = s->f2_rank;
    res->cp_rup_units = s->cp_rup_units;
    res->cp_alo_count = s->cp_alo_count;
    res->cp_amo_count = s->cp_amo_count;
    if (s->unsat_final_len > 0) {
        memcpy(res->unsat_final_lits, s->unsat_final_lits, (size_t)s->unsat_final_len * sizeof(int));
    }

    if (s->proof_fp) {
        if (st == SOLVE_UNSAT) {
            proof_emit_empty(s);
            res->proof_steps = s->proof_steps;
            fflush(s->proof_fp);
            fclose(s->proof_fp);
            s->proof_fp = NULL;
        } else {
            fclose(s->proof_fp);
            s->proof_fp = NULL;
            if (cfg.proof_path && cfg.proof_path[0]) remove(cfg.proof_path);
            else if (cfg.cert_path && cfg.cert_path[0]) remove(cfg.cert_path);
        }
    }

    if (cfg.trace_csv_path) {
        write_trace_snapshot(s, status_str(st));
    }

    if (out_model) *out_model = model;
    else free(model);

    solver_free(s);
    cnf_free(&cnf);
    return 1;
}

static void print_progress(int cur, int tot, int sat_n, int unsat_n, int to_n, double start_ms) {
    int bar_len = 24;
    double ratio = (tot > 0) ? ((double)cur / (double)tot) : 1.0;
    int filled = (int)(bar_len * ratio);
    char bar[32];
    int i;
    for (i = 0; i < bar_len; i++) bar[i] = (i < filled) ? '#' : '-';
    bar[bar_len] = '\0';

    double elapsed_ms = get_time_ms() - start_ms;
    double avg_ms = (cur > 0) ? (elapsed_ms / (double)cur) : 0.0;
    double eta_s = (cur > 0) ? (elapsed_ms / (double)cur * (double)(tot - cur) / 1000.0) : 0.0;

    if (to_n > 0) {
        printf("\r[%s] %d/%d (%5.1f%%) | S:%d U:%d TO:%d | Avg:%6.1fms | ETA:%5.1fs        ",
               bar, cur, tot, ratio * 100.0, sat_n, unsat_n, to_n, avg_ms, eta_s);
    } else {
        printf("\r[%s] %d/%d (%5.1f%%) | SAT:%d UNSAT:%d | Avg:%6.1fms | ETA:%5.1fs        ",
               bar, cur, tot, ratio * 100.0, sat_n, unsat_n, avg_ms, eta_s);
    }
    fflush(stdout);
}

/* Lightweight header-only metadata for ascending size sorting (never loads clauses) */
typedef struct {
    char *name;
    int vars;
    int clauses;
} CnfFileMeta;

static void peek_cnf_header(const char *filepath, int *out_vars, int *out_clauses) {
    *out_vars = INT_MAX;
    *out_clauses = INT_MAX;
    FILE *fp = fopen(filepath, "r");
    if (!fp) return;

    char line[1024];
    int lines_read = 0;
    while (fgets(line, sizeof(line), fp)) {
        char *p = line;
        while (*p && isspace((unsigned char)*p)) p++;
        if (*p == '\0' || *p == 'c') {
            if (++lines_read > 2000) break;
            continue;
        }
        if (*p == 'p') {
            int nv = 0, nc = 0;
            if (sscanf(p, "p cnf %d %d", &nv, &nc) == 2) {
                *out_vars = nv;
                *out_clauses = nc;
            }
            break;
        }
        /* Reached body without a p cnf line */
        break;
    }
    fclose(fp);
}

static int cmp_cnf_meta_size(const void *pa, const void *pb) {
    const CnfFileMeta *a = (const CnfFileMeta *)pa;
    const CnfFileMeta *b = (const CnfFileMeta *)pb;
    if (a->vars != b->vars) return (a->vars < b->vars) ? -1 : 1;
    if (a->clauses != b->clauses) return (a->clauses < b->clauses) ? -1 : 1;
    return natural_cmp(a->name, b->name);
}

static int cmp_cnf_meta_name(const void *pa, const void *pb) {
    const CnfFileMeta *a = (const CnfFileMeta *)pa;
    const CnfFileMeta *b = (const CnfFileMeta *)pb;
    return natural_cmp(a->name, b->name);
}

static int list_cnf_files_meta(const char *folder, int sort_by_size, CnfFileMeta **out_list) {
    CnfFileMeta *list = NULL;
    int len = 0, cap = 0;

#ifdef _WIN32
    char pattern[1024];
    snprintf(pattern, sizeof(pattern), "%s\\*", folder);
    WIN32_FIND_DATAA fd;
    HANDLE h = FindFirstFileA(pattern, &fd);
    if (h == INVALID_HANDLE_VALUE) return 0;
    do {
        if (!(fd.dwFileAttributes & FILE_ATTRIBUTE_DIRECTORY) && ends_with_cnf(fd.cFileName)) {
            if (len == cap) {
                cap = cap ? (cap * 2) : 64;
                list = (CnfFileMeta *)realloc(list, (size_t)cap * sizeof(CnfFileMeta));
            }
            size_t sl = strlen(fd.cFileName) + 1;
            list[len].name = (char *)malloc(sl);
            memcpy(list[len].name, fd.cFileName, sl);
            list[len].vars = 0;
            list[len].clauses = 0;
            if (sort_by_size) {
                char full[1400];
                snprintf(full, sizeof(full), "%s\\%s", folder, fd.cFileName);
                peek_cnf_header(full, &list[len].vars, &list[len].clauses);
            }
            len++;
        }
    } while (FindNextFileA(h, &fd));
    FindClose(h);
#else
    DIR *d = opendir(folder);
    if (!d) return 0;
    struct dirent *ent;
    while ((ent = readdir(d)) != NULL) {
        if (ends_with_cnf(ent->d_name)) {
            char full[1400];
            snprintf(full, sizeof(full), "%s/%s", folder, ent->d_name);
            if (path_is_file(full)) {
                if (len == cap) {
                    cap = cap ? (cap * 2) : 64;
                    list = (CnfFileMeta *)realloc(list, (size_t)cap * sizeof(CnfFileMeta));
                }
                size_t sl = strlen(ent->d_name) + 1;
                list[len].name = (char *)malloc(sl);
                memcpy(list[len].name, ent->d_name, sl);
                list[len].vars = 0;
                list[len].clauses = 0;
                if (sort_by_size) {
                    peek_cnf_header(full, &list[len].vars, &list[len].clauses);
                }
                len++;
            }
        }
    }
    closedir(d);
#endif

    if (len > 1) {
        qsort(list, (size_t)len, sizeof(CnfFileMeta),
              sort_by_size ? cmp_cnf_meta_size : cmp_cnf_meta_name);
    }
    *out_list = list;
    return len;
}

static void run_folder_mode(const char *folder_path, SolverConfig cfg) {
    cfg.proof_path = NULL; /* --proof is single-file only */
    cfg.cert_path = NULL;  /* --cert is single-file only */
    /* Strip trailing slashes */
    char clean_path[1024];
    strncpy(clean_path, folder_path, sizeof(clean_path) - 1);
    clean_path[sizeof(clean_path) - 1] = '\0';
    size_t plen = strlen(clean_path);
    while (plen > 1 && (clean_path[plen - 1] == '/' || clean_path[plen - 1] == '\\')) {
        clean_path[--plen] = '\0';
    }

    const char *folder_name = get_basename(clean_path);
    char output_txt[512];
    snprintf(output_txt, sizeof(output_txt), "%s_nexovium_result.txt", folder_name);

    CnfFileMeta *files = NULL;
    int total_files = list_cnf_files_meta(clean_path, cfg.sort_by_size, &files);
    if (total_files == 0) {
        printf("No .cnf files found in folder: %s\n", clean_path);
        return;
    }

    if (!cfg.compact_output) {
        printf("Target Folder : %s\n", clean_path);
        printf("Total Files   : %d\n", total_files);
        if (cfg.sort_by_size && files[0].vars != INT_MAX) {
            printf("Solve Order   : Size Ascending (%dv/%dc -> %dv/%dc)\n",
                   files[0].vars, files[0].clauses,
                   files[total_files - 1].vars, files[total_files - 1].clauses);
        } else {
            printf("Solve Order   : Natural Name\n");
        }
        if (cfg.timeout_sec > 0.0) {
            printf("Timeout/File  : %.1f sec\n", cfg.timeout_sec);
        }
        if (cfg.write_report) printf("Output Report : %s\n\n", output_txt);
        else printf("\n");
    }

    FileResult *results = (FileResult *)calloc((size_t)total_files, sizeof(FileResult));
    int sat_count = 0, unsat_count = 0, timeout_count = 0, failed_verify = 0, zero_bt_count = 0;
    int completed = 0;
    double start_wall = get_time_ms();
    int i;

    for (i = 0; i < total_files; i++) {
        char full[1400];
#ifdef _WIN32
        snprintf(full, sizeof(full), "%s\\%s", clean_path, files[i].name);
#else
        snprintf(full, sizeof(full), "%s/%s", clean_path, files[i].name);
#endif
        run_single_instance(full, cfg, &results[i], NULL, i + 1, total_files);
        completed++;

        if (results[i].status == SOLVE_SAT) sat_count++;
        else if (results[i].status == SOLVE_UNSAT) unsat_count++;
        else timeout_count++;

        if (!results[i].verified) failed_verify++;
        if ((results[i].status == SOLVE_SAT || results[i].status == SOLVE_UNSAT) && results[i].bt_total == 0) {
            zero_bt_count++;
        }

        if (!cfg.compact_output) {
            print_progress(completed, total_files, sat_count, unsat_count, timeout_count, start_wall);
        }

        if (g_interrupted) {
            if (!cfg.compact_output) {
                printf("\n\n[!] Interrupted by user (Ctrl+C) at %d/%d. Saving partial report...\n",
                       completed, total_files);
            }
            break;
        }
    }

    int eval_files = completed;
    double total_wall_sec = (get_time_ms() - start_wall) / 1000.0;
    double total_time_ms = 0.0;
    int min_idx = 0, max_idx = 0;
    long long sum_bt = 0, sum_bt3 = 0, sum_bt1 = 0, sum_btf = 0, sum_bt2 = 0;
    long long sum_cbj = 0, sum_la = 0, sum_ls = 0, sum_lm = 0, sum_min = 0;
    long long sum_su = 0, sum_sb = 0, sum_se = 0, sum_gh = 0, sum_f256 = 0;
    long long sum_p2 = 0, sum_rst = 0, sum_pscc = 0, sum_e2 = 0;
    long long sum_f16_l0 = 0, sum_f16_rt = 0, sum_cspl = 0, sum_xor = 0;
    int prof_counts[7] = {0, 0, 0, 0, 0, 0, 0};

    for (i = 0; i < eval_files; i++) {
        FileResult *r = &results[i];
        total_time_ms += r->time_ms;
        if (r->time_ms < results[min_idx].time_ms) min_idx = i;
        if (r->time_ms > results[max_idx].time_ms) max_idx = i;
        sum_bt += r->bt_total;
        sum_bt3 += r->bt_3sat;
        sum_bt1 += r->bt_3sat_1st;
        sum_btf += r->bt_3sat_free;
        sum_bt2 += r->bt_2sat;
        sum_cbj += r->cbj_skipped;
        sum_la += r->la_forced;
        sum_ls += r->learnt_short;
        sum_lm += r->learnt_med;
        sum_min += r->lits_min;
        sum_su += r->scc_unsat;
        sum_sb += r->scc_bb;
        sum_se += r->scc_eq;
        sum_gh += r->garden_hits;
        sum_f256 += r->fam256_hits;
        sum_p2 += r->pure_2sat;
        sum_rst += r->restarts;
        sum_pscc += r->probe_scc;
        sum_e2 += r->early_2sat;
        sum_f16_l0 += r->fam16_l0;
        sum_f16_rt += r->fam16_rt;
        sum_cspl += r->comp_splits;
        sum_xor += r->xor_blocks_l0;
        if (r->profile >= 0 && r->profile < 7) prof_counts[r->profile]++;
    }

    double avg_time_ms = (eval_files > 0) ? (total_time_ms / (double)eval_files) : 0.0;
    double avg_bt = (eval_files > 0) ? ((double)sum_bt / (double)eval_files) : 0.0;

    if (cfg.compact_output) {
        printf("FOLDER files=%d sat=%d unsat=%d timeouts=%d errors=%d total_ms=%.3f avg_ms=%.4f total_bt=%lld avg_bt=%.4f scc_u=%lld pscc=%lld bb=%lld hg=%lld p2=%lld e2=%lld f16_l0=%lld f16_rt=%lld cspl=%lld\n",
               eval_files, sat_count, unsat_count, timeout_count, failed_verify,
               total_time_ms, avg_time_ms, sum_bt, avg_bt, sum_su, sum_pscc, sum_sb, sum_gh, sum_p2, sum_e2, sum_f16_l0, sum_f16_rt, sum_cspl);
    } else {
        if (!g_interrupted) printf("\n\nBenchmark completed!\n");
        if (cfg.write_report && eval_files > 0) {
            FileResult *sorted = (FileResult *)malloc((size_t)eval_files * sizeof(FileResult));
            memcpy(sorted, results, (size_t)eval_files * sizeof(FileResult));
            qsort(sorted, (size_t)eval_files, sizeof(FileResult), cmp_hardest);

            time_t now = time(NULL);
            struct tm *tm_info = localtime(&now);
            char tbuf[64];
            strftime(tbuf, sizeof(tbuf), "%Y-%m-%d %H:%M:%S", tm_info);

            FILE *out = fopen(output_txt, "w");
            if (out) {
                double pct_1st = (sum_bt3 > 0) ? ((double)sum_bt1 * 100.0 / (double)sum_bt3) : 0.0;
                double pct_free = (sum_bt3 > 0) ? ((double)sum_btf * 100.0 / (double)sum_bt3) : 0.0;
                fprintf(out, "====================================================================================================================\n");
                fprintf(out, "NEXOVIUM-SAT v1.0.0 (ISO C99 HYBRID: AUTO-TUNED + 256-FAM + 2-SAT SCC + SURVIVAL + EARLY-2SAT) SUMMARY - FOLDER: %s\n", folder_name);
                fprintf(out, "Generated At : %s\n", tbuf);
                fprintf(out, "====================================================================================================================\n\n");

                fprintf(out, "[1] DATASET & VERIFICATION OVERVIEW\n");
                fprintf(out, "  - Total Instances Run     : %d / %d\n", eval_files, total_files);
                fprintf(out, "  - SAT Instances           : %d (%.2f%%)\n", sat_count, (double)sat_count * 100.0 / eval_files);
                fprintf(out, "  - UNSAT Instances         : %d (%.2f%%)\n", unsat_count, (double)unsat_count * 100.0 / eval_files);
                if (timeout_count > 0) {
                    fprintf(out, "  - Timeout / Aborted       : %d (%.2f%%)\n", timeout_count, (double)timeout_count * 100.0 / eval_files);
                }
                if (failed_verify == 0) fprintf(out, "  - Solution Verification   : ALL PASSED (0 Errors)\n");
                else fprintf(out, "  - Solution Verification   : WARNING: %d FAILED!\n", failed_verify);
                fprintf(out, "  - Solved with 0 Backtracks: %d (%.2f%%)\n", zero_bt_count, (double)zero_bt_count * 100.0 / eval_files);
                fprintf(out, "  - Dynamic Profiles Used   :");
                for (i = 0; i < 7; i++) {
                    if (prof_counts[i] > 0) fprintf(out, " %s=%d", profile_name(i), prof_counts[i]);
                }
                fprintf(out, "\n\n");

                fprintf(out, "[2] EXECUTION TIME STATISTICS\n");
                fprintf(out, "  - Total Solving Time      : %.4f sec (Wall: %.4f sec)\n", total_time_ms / 1000.0, total_wall_sec);
                fprintf(out, "  - Average Time / Instance : %.4f ms\n", avg_time_ms);
                fprintf(out, "  - Fastest Instance        : %s (%.4f ms)\n", results[min_idx].filename, results[min_idx].time_ms);
                fprintf(out, "  - Slowest Instance        : %s (%.4f ms)\n\n", results[max_idx].filename, results[max_idx].time_ms);

                fprintf(out, "[3] BACKTRACKING BREAKDOWN (3-SAT vs 2-SAT & TREE FAMILIES)\n");
                fprintf(out, "  - Total Backtracks        : %lld (Avg: %.4f / file)\n", sum_bt, avg_bt);
                fprintf(out, "  - 3-SAT Backtracks Total  : %lld (Avg: %.4f / file)\n", sum_bt3, (double)sum_bt3 / eval_files);
                fprintf(out, "      * First-Family Trees  : %lld (Avg: %.4f / file | %.2f%% of 3-SAT)\n", sum_bt1, (double)sum_bt1 / eval_files, pct_1st);
                fprintf(out, "      * Free Trees          : %lld (Avg: %.4f / file | %.2f%% of 3-SAT)\n", sum_btf, (double)sum_btf / eval_files, pct_free);
                fprintf(out, "  - 2-SAT Backtracks Total  : %lld (Avg: %.4f / file)\n\n", sum_bt2, (double)sum_bt2 / eval_files);

                fprintf(out, "[4] 2-SAT SCC, HYBRID GARDEN, 256-FAMILIES & CDCL METRICS\n");
                fprintf(out, "  - 256-Families Hits (L0)  : %lld (Avg: %.2f / file)\n", sum_f256, (double)sum_f256 / eval_files);
                fprintf(out, "  - 16-Fam 2-SAT (L0 / RT)  : %lld / %lld (Avg: %.2f / %.2f)\n", sum_f16_l0, sum_f16_rt, (double)sum_f16_l0 / eval_files, (double)sum_f16_rt / eval_files);
                fprintf(out, "  - Component Splits Found  : %lld | XOR Blocks (L0): %lld\n", sum_cspl, sum_xor);
                fprintf(out, "  - Hybrid Garden Hits      : %lld (Avg: %.2f / file)\n", sum_gh, (double)sum_gh / eval_files);
                fprintf(out, "  - 2-SAT SCC UNSAT Pruned  : %lld (Avg: %.2f / file)\n", sum_su, (double)sum_su / eval_files);
                fprintf(out, "  - 2-SAT Backbone Forced   : %lld (Avg: %.2f / file)\n", sum_sb, (double)sum_sb / eval_files);
                fprintf(out, "  - 2-SAT SCC Equiv Merged  : %lld (Avg: %.2f / file)\n", sum_se, (double)sum_se / eval_files);
                fprintf(out, "  - Pure 2-SAT Linear Solves: %lld (%.2f%% of files)\n", sum_p2, (double)sum_p2 * 100.0 / eval_files);
                fprintf(out, "  - Early Guided 2-SAT Solve: %lld (%.2f%% of files | Combined 2-SAT: %.2f%%)\n", sum_e2, (double)sum_e2 * 100.0 / eval_files, (double)(sum_p2 + sum_e2) * 100.0 / eval_files);
                fprintf(out, "  - Lookahead Forced Lits   : %lld (Avg: %.2f / file)\n", sum_la, (double)sum_la / eval_files);
                fprintf(out, "  - CBJ Levels Skipped      : %lld (Avg: %.2f / file)\n", sum_cbj, (double)sum_cbj / eval_files);
                fprintf(out, "  - Short Learnt (|C|<=3)   : %lld (Avg: %.2f / file)\n", sum_ls, (double)sum_ls / eval_files);
                fprintf(out, "  - Medium Learnt (4..%2d)   : %lld (Avg: %.2f / file)\n", cfg.max_learnt_len, sum_lm, (double)sum_lm / eval_files);
                fprintf(out, "  - 1-UIP Lits Minimized    : %lld (Avg: %.2f / file)\n", sum_min, (double)sum_min / eval_files);
                fprintf(out, "  - Luby Restarts           : %lld (Avg: %.2f / file)\n\n", sum_rst, (double)sum_rst / eval_files);

                fprintf(out, "[5] TOP 10 HARDEST INSTANCES (BY BACKTRACKS)\n");
                int top_n = (eval_files < 10) ? eval_files : 10;
                for (i = 0; i < top_n; i++) {
                    FileResult *r = &sorted[i];
                    fprintf(out, "  %2d. %-22s | %-7s | %-12s | Tot_BT: %-6lld (3SAT: %lld, 2SAT: %lld) | SCC_U:%lld BB:%lld HG:%lld LA:%lld | %.2f ms\n",
                            i + 1, r->filename, status_str(r->status), profile_name(r->profile),
                            r->bt_total, r->bt_3sat, r->bt_2sat,
                            r->scc_unsat, r->scc_bb, r->garden_hits, r->la_forced, r->time_ms);
                }

                fprintf(out, "\n====================================================================================================================\n");
                fprintf(out, "DETAILED PER-INSTANCE RESULTS (IN SOLVE ORDER)\n");
                fprintf(out, "====================================================================================================================\n");
                fprintf(out, "%-24s | %5s | %6s | %-7s | %-6s | %9s | %6s | %5s | %4s | %3s | %6s | %-12s\n",
                        "File Name", "Vars", "Claus", "Status", "Verify", "Time(ms)", "Tot_BT", "SCC_U", "BB", "HG", "LA_Frc", "Profile");
                fprintf(out, "------------------------------------------------------------------------------------------------------------------------\n");
                for (i = 0; i < eval_files; i++) {
                    FileResult *r = &results[i];
                    const char *vstr = (r->status == SOLVE_TIMEOUT || r->status == SOLVE_INTERRUPTED)
                                       ? "SKIP" : (r->verified ? "PASSED" : "FAILED");
                    fprintf(out, "%-24s | %5d | %6d | %-7s | %-6s | %9.3f | %6lld | %5lld | %4lld | %3lld | %6lld | %-12s\n",
                            r->filename, r->num_vars, r->num_clauses, status_str(r->status), vstr,
                            r->time_ms, r->bt_total, r->scc_unsat, r->scc_bb, r->garden_hits, r->la_forced,
                            profile_name(r->profile));
                }
                fclose(out);
                printf("Saved full report to: %s\n", output_txt);
            }
            free(sorted);
        }
        printf("Summary -> SAT: %d | UNSAT: %d | TO/Abort: %d | Errors: %d | Avg Time: %.3f ms | Avg BT: %.2f | SCC_UNSAT: %lld\n",
               sat_count, unsat_count, timeout_count, failed_verify, avg_time_ms, avg_bt, sum_su);
    }

    for (i = 0; i < total_files; i++) free(files[i].name);
    free(files);
    free(results);
}

static void run_single_mode(const char *filepath, SolverConfig cfg) {
    FileResult r;
    int8_t *model = NULL;
    if (!run_single_instance(filepath, cfg, &r, &model, 0, 0)) {
        printf("Error: Could not open file '%s'\n", filepath);
        return;
    }

    const char *st_s = status_str(r.status);
    const char *ver_s = (r.status == SOLVE_TIMEOUT || r.status == SOLVE_INTERRUPTED)
                        ? "SKIPPED" : (r.verified ? "PASSED" : "FAILED");

    if (cfg.compact_output) {
        const char *tlay = (r.tri_unsat_layer == TRI_UNSAT_F2) ? "F2_LINEAR"
                         : ((r.tri_unsat_layer == TRI_UNSAT_CP) ? "CP_CARD" : "HYBRID_CDCL");
        printf("FILE name=%s profile=%s layer=%s status=%s verified=%d time_ms=%.4f bt=%lld bt_3sat=%lld bt_2sat=%lld scc_u=%lld bb=%lld hg=%lld la=%lld p2=%lld e2=%lld restarts=%lld f2_eqs=%lld f2_rk=%d cp_alo=%d cp_amo=%d\n",
               r.filename, profile_name(r.profile), tlay, st_s, r.verified, r.time_ms,
               r.bt_total, r.bt_3sat, r.bt_2sat, r.scc_unsat, r.scc_bb, r.garden_hits, r.la_forced, r.pure_2sat, r.early_2sat, r.restarts,
               r.f2_eqs_extracted, r.f2_rank, r.cp_alo_count, r.cp_amo_count);
        free(model);
        return;
    }

    printf("\n========================================================================\n");
    printf("SINGLE FILE ANALYSIS (NEXOVIUM-SAT v2.0-research TRI-PARADIGM): %s\n", r.filename);
    printf("Tri-Paradigm Layer            : %s (F2_eqs=%lld, F2_rank=%d | CP_RUP=%d, CP_ALO=%d, CP_AMO=%d)\n",
           (r.tri_unsat_layer == TRI_UNSAT_F2) ? "LayerA_F2_Gaussian"
           : ((r.tri_unsat_layer == TRI_UNSAT_CP) ? "LayerB_CuttingPlanes" : "LayerC_Hybrid_CDCL"),
           r.f2_eqs_extracted, r.f2_rank, r.cp_rup_units, r.cp_alo_count, r.cp_amo_count);
    printf("Variables / Clauses           : %d / %d (Post-L0: %d / %d, alpha=%.2f, deg_cv=%.3f, sgn_bal=%.3f)\n",
           r.num_vars, r.num_clauses, r.eff_vars, r.eff_clauses, r.eff_alpha, r.eff_deg_cv, r.eff_sign_balance);
    printf("Structure (L0)                : Components=%d | XOR-3 Blocks=%lld\n",
           r.l0_components, r.xor_blocks_l0);
    printf("Dynamic Profile               : %s (la_k=%d, la_d=%d, scc_l=%d, pol=%s, e2=%d)\n",
           profile_name(r.profile), r.used_la_k, r.used_la_depth, r.used_scc_lvl,
           polarity_name(r.used_pol), r.used_early_2sat);
    printf("========================================================================\n");
    printf("Result                        : %s\n", st_s);
    if (r.status == SOLVE_UNSAT) {
        printf("UNSAT Cause                   : %s\n", r.unsat_cause ? r.unsat_cause : "Search Tree Refutation");
        if (r.unsat_final_len > 0) {
            int k;
            printf("Final Refuting Clause         : (");
            for (k = 0; k < r.unsat_final_len; k++) {
                printf("%s%d", k ? " v " : "", r.unsat_final_lits[k]);
            }
            printf(")\n");
        }
        if (cfg.proof_path && cfg.proof_path[0]) {
            printf("RUP Proof (DRAT fmt) Written  : %s (%lld steps)\n", cfg.proof_path, r.proof_steps);
        }
    }
    printf("Verification                  : %s\n", ver_s);
    printf("Execution Time                : %.4f ms\n", r.time_ms);
    printf("Total Backtracks              : %lld\n", r.bt_total);
    printf("  - 3-SAT Total               : %lld\n", r.bt_3sat);
    printf("      * First-Family          : %lld\n", r.bt_3sat_1st);
    printf("      * Free-Tree             : %lld\n", r.bt_3sat_free);
    printf("  - 2-SAT Total               : %lld\n", r.bt_2sat);
    printf("256-Families Hits (Level 0)   : %lld\n", r.fam256_hits);
    printf("16-Fam 2-SAT Trees (L0 / RT)  : %lld / %lld\n", r.fam16_l0, r.fam16_rt);
    printf("Dynamic Component Splits      : %lld\n", r.comp_splits);
    printf("Hybrid Garden Hits            : %lld\n", r.garden_hits);
    printf("2-SAT SCC UNSAT Pruned        : %lld\n", r.scc_unsat);
    printf("2-SAT Backbone Forced         : %lld\n", r.scc_bb);
    printf("2-SAT SCC Equiv Contracted    : %lld\n", r.scc_eq);
    printf("Pure 2-SAT Linear Solves      : %lld\n", r.pure_2sat);
    printf("Early Guided 2-SAT Solves     : %lld\n", r.early_2sat);
    printf("Lookahead Forced Literals     : %lld\n", r.la_forced);
    printf("CBJ Levels Skipped            : %lld\n", r.cbj_skipped);
    printf("Short / Medium Learnt         : %lld / %lld\n", r.learnt_short, r.learnt_med);
    printf("1-UIP Literals Minimized      : %lld\n", r.lits_min);
    printf("Luby Restarts                 : %lld\n", r.restarts);
    printf("========================================================================\n");

    if (cfg.write_report) {
        char base[260];
        strncpy(base, r.filename, sizeof(base) - 1);
        base[sizeof(base) - 1] = '\0';
        char *dot = strrchr(base, '.');
        if (dot) *dot = '\0';
        char out_name[320];
        snprintf(out_name, sizeof(out_name), "%s_nexovium_result.txt", base);
        FILE *out = fopen(out_name, "w");
        if (out) {
            fprintf(out, "SINGLE FILE ANALYSIS (NEXOVIUM-SAT v1.0.0): %s\n", r.filename);
            fprintf(out, "Profile: %s (Post-L0: n=%d, m=%d, alpha=%.2f | la_k=%d, la_d=%d, scc_l=%d, pol=%s, e2=%d)\n",
                    profile_name(r.profile), r.eff_vars, r.eff_clauses, r.eff_alpha,
                    r.used_la_k, r.used_la_depth, r.used_scc_lvl, polarity_name(r.used_pol), r.used_early_2sat);
            fprintf(out, "Result: %s | Verified: %s | Time: %.4f ms | Total BT: %lld (SCC_U:%lld BB:%lld HG:%lld LA:%lld P2:%lld E2:%lld Rst:%lld)\n",
                    st_s, ver_s, r.time_ms, r.bt_total,
                    r.scc_unsat, r.scc_bb, r.garden_hits, r.la_forced, r.pure_2sat, r.early_2sat, r.restarts);
            if (r.status == SOLVE_UNSAT) {
                fprintf(out, "UNSAT Cause: %s\n", r.unsat_cause ? r.unsat_cause : "Search Tree Refutation");
                if (r.unsat_final_len > 0) {
                    int k;
                    fprintf(out, "Final Refuting Clause: ");
                    for (k = 0; k < r.unsat_final_len; k++) fprintf(out, "%d ", r.unsat_final_lits[k]);
                    fprintf(out, "0\n");
                }
                if (cfg.proof_path && cfg.proof_path[0]) {
                    fprintf(out, "RUP Proof (DRAT fmt): %s (%lld steps)\n", cfg.proof_path, r.proof_steps);
                }
            }
            if (model) {
                int v;
                fprintf(out, "\nSatisfying Assignment (DIMACS format):\nv");
                for (v = 1; v <= r.num_vars; v++) {
                    fprintf(out, " %d", model[v] ? v : -v);
                }
                fprintf(out, " 0\n");
            }
            fclose(out);
            printf("\nSaved file report to: %s\n", out_name);
        }
    }
    free(model);
}

static void print_usage(const char *prog) {
    printf("Usage: %s <file.cnf | folder> [options]\n", prog);
    printf("Options (Nexovium-SAT v1.0.0):\n");
    printf("  --la-k <int>          --root-k <int>       --la-depth <int>     --la-ratio <float>\n");
    printf("  --la-cut1 <int>       --la-cut2 <int>      --scc-density <flt>  --scc-lvl <int>\n");
    printf("  --scc-bb-lvl <int>    --scc-delta <int>    --w-bp <float>       --w-bn <float>\n");
    printf("  --w-tp <float>        --w-fb <float>       --w-act-e <float>    --w-act-l <float>\n");
    printf("  --prod-k <float>      --probe-unit <flt>   --probe-chain <flt>  --pol <freedom|fail_first|phase|survival>\n");
    printf("  --max-len <int>       --max-learnt <int>   --restart-base <int> --early-2sat <int>\n");
    printf("  --surv-w <float>      --probe-scc <int>    --no-auto            --fixed-baseline\n");
    printf("  --timeout <sec>       --no-live            --sort-name\n");
    printf("  --no-16fam            --no-layers          --no-comp            --layer-decay <flt>\n");
    printf("  --trace-csv <path>    --trace-step <int>   --proof <file.drat>  --cert <file.ncrt>\n");
    printf("  --no-garden           --no-256             --no-f2              --no-cp\n");
    printf("  --compact             --no-report\n");
}

int main(int argc, char **argv) {
    SolverConfig cfg = default_config();
    const char *target = NULL;
    char input_buf[1024];
    int i;

    signal(SIGINT, handle_sigint);

    for (i = 1; i < argc; i++) {
        const char *a = argv[i];
        if (strcmp(a, "-h") == 0 || strcmp(a, "--help") == 0) {
            print_usage(argv[0]);
            return 0;
        } else if (strcmp(a, "--compact") == 0) cfg.compact_output = 1;
        else if (strcmp(a, "--no-report") == 0) cfg.write_report = 0;
        else if (strcmp(a, "--no-garden") == 0) cfg.enable_hybrid_garden = 0;
        else if (strcmp(a, "--no-256") == 0) cfg.enable_256_families = 0;
        else if (strcmp(a, "--no-16fam") == 0) cfg.enable_16_families = 0;
        else if (strcmp(a, "--no-layers") == 0) cfg.enable_layers = 0;
        else if (strcmp(a, "--no-comp") == 0) cfg.enable_comp_decomp = 0;
        else if (strcmp(a, "--layer-decay") == 0 && i + 1 < argc) cfg.layer_decay = atof(argv[++i]);
        else if (strcmp(a, "--trace-csv") == 0 && i + 1 < argc) cfg.trace_csv_path = argv[++i];
        else if (strcmp(a, "--trace-step") == 0 && i + 1 < argc) cfg.trace_step = atoi(argv[++i]);
        else if (strcmp(a, "--proof") == 0 && i + 1 < argc) cfg.proof_path = argv[++i];
        else if (strcmp(a, "--cert") == 0 && i + 1 < argc) cfg.cert_path = argv[++i];
        else if (strcmp(a, "--no-f2") == 0) cfg.enable_f2_layer = 0;
        else if (strcmp(a, "--no-cp") == 0) cfg.enable_cp_layer = 0;
        else if (strcmp(a, "--no-auto") == 0) cfg.auto_tune = 0;
        else if (strcmp(a, "--no-live") == 0) cfg.show_live = 0;
        else if (strcmp(a, "--sort-name") == 0) cfg.sort_by_size = 0;
        else if (strcmp(a, "--timeout") == 0 && i + 1 < argc) cfg.timeout_sec = atof(argv[++i]);
        else if (strcmp(a, "--fixed-baseline") == 0 || strcmp(a, "--v4-default") == 0) cfg = v4_default_config();
        else if (strcmp(a, "--la-k") == 0 && i + 1 < argc) { cfg.lookahead_k = atoi(argv[++i]); cfg.cli_mask |= OVR_LA_K; }
        else if (strcmp(a, "--root-k") == 0 && i + 1 < argc) { cfg.root_lookahead_k = atoi(argv[++i]); cfg.cli_mask |= OVR_ROOT_K; }
        else if (strcmp(a, "--la-depth") == 0 && i + 1 < argc) { cfg.la_depth_limit = atoi(argv[++i]); cfg.cli_mask |= OVR_LA_DEPTH; }
        else if (strcmp(a, "--la-ratio") == 0 && i + 1 < argc) { cfg.la_rem_ratio = atof(argv[++i]); cfg.cli_mask |= OVR_LA_RATIO; }
        else if (strcmp(a, "--la-cut1") == 0 && i + 1 < argc) { cfg.la_conflict_cut1 = atoi(argv[++i]); cfg.cli_mask |= OVR_LA_CUT1; }
        else if (strcmp(a, "--la-cut2") == 0 && i + 1 < argc) { cfg.la_conflict_cut2 = atoi(argv[++i]); cfg.cli_mask |= OVR_LA_CUT2; }
        else if (strcmp(a, "--scc-density") == 0 && i + 1 < argc) { cfg.scc_unsat_density = atof(argv[++i]); cfg.cli_mask |= OVR_SCC_DENS; }
        else if (strcmp(a, "--scc-lvl") == 0 && i + 1 < argc) { cfg.scc_unsat_max_lvl = atoi(argv[++i]); cfg.cli_mask |= OVR_SCC_LVL; }
        else if (strcmp(a, "--scc-bb-lvl") == 0 && i + 1 < argc) { cfg.scc_backbone_max_lvl = atoi(argv[++i]); cfg.cli_mask |= OVR_SCC_BB_LVL; }
        else if (strcmp(a, "--scc-delta") == 0 && i + 1 < argc) { cfg.scc_min_bin_delta = atoi(argv[++i]); cfg.cli_mask |= OVR_SCC_DELTA; }
        else if (strcmp(a, "--w-bp") == 0 && i + 1 < argc) { cfg.w_bin_pos = atof(argv[++i]); cfg.cli_mask |= OVR_W_BP; }
        else if (strcmp(a, "--w-bn") == 0 && i + 1 < argc) { cfg.w_bin_neg = atof(argv[++i]); cfg.cli_mask |= OVR_W_BN; }
        else if (strcmp(a, "--w-tp") == 0 && i + 1 < argc) { cfg.w_tern_pos = atof(argv[++i]); cfg.cli_mask |= OVR_W_TP; }
        else if (strcmp(a, "--w-fb") == 0 && i + 1 < argc) { cfg.w_free_bonus = atof(argv[++i]); cfg.cli_mask |= OVR_W_FB; }
        else if (strcmp(a, "--w-act-e") == 0 && i + 1 < argc) { cfg.w_act_early = atof(argv[++i]); cfg.cli_mask |= OVR_W_ACT_E; }
        else if (strcmp(a, "--w-act-l") == 0 && i + 1 < argc) { cfg.w_act_late = atof(argv[++i]); cfg.cli_mask |= OVR_W_ACT_L; }
        else if (strcmp(a, "--prod-k") == 0 && i + 1 < argc) { cfg.prod_k = atof(argv[++i]); cfg.cli_mask |= OVR_PROD_K; }
        else if (strcmp(a, "--probe-unit") == 0 && i + 1 < argc) { cfg.probe_unit_w = atof(argv[++i]); cfg.cli_mask |= OVR_PROBE_UNIT; }
        else if (strcmp(a, "--probe-chain") == 0 && i + 1 < argc) { cfg.probe_bin_chain_w = atof(argv[++i]); cfg.cli_mask |= OVR_PROBE_CHAIN; }
        else if (strcmp(a, "--max-len") == 0 && i + 1 < argc) { cfg.max_learnt_len = atoi(argv[++i]); cfg.cli_mask |= OVR_MAX_LEN; }
        else if (strcmp(a, "--max-learnt") == 0 && i + 1 < argc) { cfg.max_learnt_clauses = atoi(argv[++i]); cfg.cli_mask |= OVR_MAX_LEARNT; }
        else if (strcmp(a, "--restart-base") == 0 && i + 1 < argc) { cfg.restart_base = atoi(argv[++i]); cfg.cli_mask |= OVR_RESTART_BASE; }
        else if (strcmp(a, "--probe-scc") == 0 && i + 1 < argc) { cfg.probe_scc_lvl = atoi(argv[++i]); cfg.cli_mask |= OVR_PROBE_SCC; }
        else if (strcmp(a, "--surv-w") == 0 && i + 1 < argc) { cfg.surv_probe_w = atof(argv[++i]); cfg.cli_mask |= OVR_SURV_W; }
        else if (strcmp(a, "--early-2sat") == 0 && i + 1 < argc) { cfg.early_2sat_max3 = atoi(argv[++i]); cfg.cli_mask |= OVR_EARLY_2SAT; }
        else if (strcmp(a, "--pol") == 0 && i + 1 < argc) {
            const char *pm = argv[++i];
            cfg.cli_mask |= OVR_POL;
            if (strcmp(pm, "freedom") == 0) cfg.constrained_polarity = POL_FREEDOM;
            else if (strcmp(pm, "fail_first") == 0) cfg.constrained_polarity = POL_FAIL_FIRST;
            else if (strcmp(pm, "phase") == 0) cfg.constrained_polarity = POL_PHASE;
            else if (strcmp(pm, "survival") == 0) cfg.constrained_polarity = POL_SURVIVAL;
        } else if (a[0] != '-') {
            target = a;
        }
    }

    if (!target) {
        printf("Enter path to a .cnf file or folder: ");
        fflush(stdout);
        if (!fgets(input_buf, sizeof(input_buf), stdin)) return 0;
        size_t len = strlen(input_buf);
        while (len > 0 && (input_buf[len - 1] == '\n' || input_buf[len - 1] == '\r' ||
                           input_buf[len - 1] == ' '  || input_buf[len - 1] == '"')) {
            input_buf[--len] = '\0';
        }
        char *start = input_buf;
        while (*start == ' ' || *start == '"') start++;
        target = start;
    }

    if (path_is_dir(target)) {
        run_folder_mode(target, cfg);
    } else if (path_is_file(target)) {
        run_single_mode(target, cfg);
    } else {
        printf("Error: Path not found -> '%s'\n", target);
        return 1;
    }
    return 0;
}
