/*
 * tri_paradigm_l0.h - Native ISO C99 Tri-Paradigm Level-0 Engines for Nexovium-SAT v2.0-research
 *
 * Implements two independently certifying mathematical proof layers at Level 0:
 *   Layer A: Certifying Affine F_2 Gaussian Elimination (covering all 30 non-UNSAT
 *            weight-3 parity masks in F_2^3 + pairwise equivalences + units).
 *            Emits `CERT_TYPE F2_LINEAR` on 0 = 1 (mod 2), or feeds deduced units
 *            and binary equivalences into Level-0 preprocessing.
 *   Layer B: Certifying Tseitin-Sum + Level-0 RUP Failed-Literal Wave +
 *            Automatic AMO-Clique Cover Cutting Planes.
 *            Emits `CERT_TYPE CP_CARD` on m <= k cardinality contradiction (or RUP-unit UNSAT).
 *
 * Strictly ISO C99, zero external dependencies, zero heap leaks.
 */

#ifndef NEXOVIUM_TRI_PARADIGM_L0_H
#define NEXOVIUM_TRI_PARADIGM_L0_H

#define TRI_NONE      0
#define TRI_UNSAT_F2  1
#define TRI_UNSAT_CP  2

typedef struct {
    int status;                /* TRI_NONE, TRI_UNSAT_F2, TRI_UNSAT_CP */
    long long f2_eqs_extracted;
    int f2_rank;
    int f2_cert_eqs;
    int cp_rup_units;
    int cp_alo_count;
    int cp_amo_count;
    double f2_ms;
    double cp_ms;
    IntVec derived_units;      /* DIMACS signed literals deduced by consistent F_2 RREF */
    IntVec derived_equiv_a;    /* DIMACS pair clause (a v b) part 1 */
    IntVec derived_equiv_b;    /* DIMACS pair clause (a v b) part 2 */
} TriResult;

static void tri_result_init(TriResult *r) {
    memset(r, 0, sizeof(*r));
    iv_init(&r->derived_units);
    iv_init(&r->derived_equiv_a);
    iv_init(&r->derived_equiv_b);
}

static void tri_result_free(TriResult *r) {
    iv_free(&r->derived_units);
    iv_free(&r->derived_equiv_a);
    iv_free(&r->derived_equiv_b);
}

/* ========================================================================== */
/* LAYER A: CERTIFYING AFFINE F_2 GAUSSIAN ELIMINATION                        */
/* ========================================================================== */

typedef struct {
    int v0, v1;
    uint8_t bit;
    int cid; /* 1-based original CNF clause index */
} TriPairRec;

typedef struct {
    int v0, v1, v2;
    uint8_t bit;
    int cid; /* 1-based original CNF clause index */
} TriTripleRec;

static int cmp_tri_pair_rec(const void *pa, const void *pb) {
    const TriPairRec *a = (const TriPairRec *)pa;
    const TriPairRec *b = (const TriPairRec *)pb;
    if (a->v0 != b->v0) return (a->v0 < b->v0) ? -1 : 1;
    if (a->v1 != b->v1) return (a->v1 < b->v1) ? -1 : 1;
    return 0;
}

static int cmp_tri_triple_rec(const void *pa, const void *pb) {
    const TriTripleRec *a = (const TriTripleRec *)pa;
    const TriTripleRec *b = (const TriTripleRec *)pb;
    if (a->v0 != b->v0) return (a->v0 < b->v0) ? -1 : 1;
    if (a->v1 != b->v1) return (a->v1 < b->v1) ? -1 : 1;
    if (a->v2 != b->v2) return (a->v2 < b->v2) ? -1 : 1;
    return 0;
}

typedef struct {
    int vars[3];
    int n_vars;
    int rhs;
    int supp_cids[8];
    int n_supp;
} TriF2Eq;

typedef struct {
    TriF2Eq *data;
    int len;
    int cap;
} TriF2EqVec;

static void f2eq_push(TriF2EqVec *vec, const TriF2Eq *e) {
    if (vec->len == vec->cap) {
        int ncap = vec->cap ? (vec->cap * 2) : 64;
        TriF2Eq *nd = (TriF2Eq *)realloc(vec->data, (size_t)ncap * sizeof(TriF2Eq));
        if (!nd) { fprintf(stderr, "Out of memory\n"); exit(1); }
        vec->data = nd;
        vec->cap = ncap;
    }
    vec->data[vec->len++] = *e;
}

static int tri_highest_bit(const uint64_t *bits, int words) {
    int w;
    for (w = words - 1; w >= 0; w--) {
        uint64_t x = bits[w];
        if (x != 0ULL) {
            int b = 63;
            while (((x >> b) & 1ULL) == 0ULL) b--;
            return (w << 6) | b;
        }
    }
    return -1;
}

static int tri_popcount64(uint64_t x) {
    int c = 0;
    while (x) {
        x &= (x - 1ULL);
        c++;
    }
    return c;
}

static int tri_run_f2_layer(const CNFInstance *cnf, const char *cert_path, TriResult *res) {
    double t0 = get_time_ms();
    int n_vars = cnf->num_vars;
    int n_cl = cnf->num_clauses;
    if (n_vars <= 0 || n_cl <= 0 || n_vars > 4096) {
        res->f2_ms = get_time_ms() - t0;
        return TRI_NONE;
    }

    int i, j, b;
    /* If input contains an explicit empty clause, defer to standard Level-0 handler */
    for (i = 0; i < n_cl; i++) {
        if (cnf->clauses[i].len == 0) {
            res->f2_ms = get_time_ms() - t0;
            return TRI_NONE;
        }
    }

    TriF2EqVec eqs;
    eqs.data = NULL; eqs.len = 0; eqs.cap = 0;

    TriPairRec *pairs = NULL;
    int npairs = 0, cap_pairs = 0;
    TriTripleRec *triples = NULL;
    int ntriples = 0, cap_triples = 0;

    for (i = 0; i < n_cl; i++) {
        const RawClause *rc = &cnf->clauses[i];
        int u[3];
        int k = 0;
        int taut = 0;
        if (rc->len > 3) continue; /* Fast path: only length 1..3 clauses can form local F_2^k hyperplanes */
        for (j = 0; j < rc->len; j++) {
            int lit = rc->lits[j];
            int dup = 0, m;
            for (m = 0; m < k; m++) {
                if (u[m] == lit) { dup = 1; break; }
                if (u[m] == -lit) { taut = 1; break; }
            }
            if (taut) break;
            if (!dup) u[k++] = lit;
        }
        if (taut) continue;
        if (k == 1) {
            TriF2Eq e;
            memset(&e, 0, sizeof(e));
            e.vars[0] = (u[0] > 0) ? u[0] : -u[0];
            e.n_vars = 1;
            e.rhs = (u[0] > 0) ? 1 : 0;
            e.supp_cids[0] = i + 1;
            e.n_supp = 1;
            f2eq_push(&eqs, &e);
        } else if (k == 2) {
            int l0 = u[0], l1 = u[1];
            int v0 = (l0 > 0) ? l0 : -l0;
            int v1 = (l1 > 0) ? l1 : -l1;
            if (v0 > v1) { int tv = v0; v0 = v1; v1 = tv; int tl = l0; l0 = l1; l1 = tl; }
            if (npairs == cap_pairs) {
                cap_pairs = cap_pairs ? (cap_pairs * 2) : 128;
                pairs = (TriPairRec *)realloc(pairs, (size_t)cap_pairs * sizeof(TriPairRec));
            }
            pairs[npairs].v0 = v0;
            pairs[npairs].v1 = v1;
            pairs[npairs].bit = (uint8_t)(((l0 < 0 ? 1 : 0) << 1) | (l1 < 0 ? 1 : 0));
            pairs[npairs].cid = i + 1;
            npairs++;
        } else if (k == 3) {
            int l0 = u[0], l1 = u[1], l2 = u[2];
            int v0 = (l0 > 0) ? l0 : -l0;
            int v1 = (l1 > 0) ? l1 : -l1;
            int v2 = (l2 > 0) ? l2 : -l2;
            int tmp;
            if (v0 > v1) { tmp = v0; v0 = v1; v1 = tmp; tmp = l0; l0 = l1; l1 = tmp; }
            if (v1 > v2) { tmp = v1; v1 = v2; v2 = tmp; tmp = l1; l1 = l2; l2 = tmp; }
            if (v0 > v1) { tmp = v0; v0 = v1; v1 = tmp; tmp = l0; l0 = l1; l1 = tmp; }
            if (ntriples == cap_triples) {
                cap_triples = cap_triples ? (cap_triples * 2) : 256;
                triples = (TriTripleRec *)realloc(triples, (size_t)cap_triples * sizeof(TriTripleRec));
            }
            triples[ntriples].v0 = v0;
            triples[ntriples].v1 = v1;
            triples[ntriples].v2 = v2;
            triples[ntriples].bit = (uint8_t)(((l0 < 0 ? 1 : 0) << 2) | ((l1 < 0 ? 1 : 0) << 1) | (l2 < 0 ? 1 : 0));
            triples[ntriples].cid = i + 1;
            ntriples++;
        }
    }

    /* Extract 2-variable hyperplanes in F_2^2 */
    if (npairs >= 2) {
        static const uint8_t hp2[6][4] = {
            /* a0, a1, rhs, forb_mask */
            { 1, 0, 1, 0x3 }, { 1, 0, 0, 0xC },
            { 0, 1, 1, 0x5 }, { 0, 1, 0, 0xA },
            { 1, 1, 0, 0x6 }, { 1, 1, 1, 0x9 }
        };
        qsort(pairs, (size_t)npairs, sizeof(TriPairRec), cmp_tri_pair_rec);
        i = 0;
        while (i < npairs) {
            uint8_t mask = 0;
            int bcid[4] = { 0, 0, 0, 0 };
            j = i;
            while (j < npairs && pairs[j].v0 == pairs[i].v0 && pairs[j].v1 == pairs[i].v1) {
                uint8_t bt = pairs[j].bit;
                if (!((mask >> bt) & 1U)) {
                    mask |= (uint8_t)(1U << bt);
                    bcid[bt] = pairs[j].cid;
                }
                j++;
            }
            if ((mask & (mask - 1)) != 0) {
                if (mask == 0xF) {
                    TriF2Eq e;
                    memset(&e, 0, sizeof(e));
                    e.n_vars = 0; e.rhs = 1;
                    for (b = 0; b < 4; b++) e.supp_cids[e.n_supp++] = bcid[b];
                    f2eq_push(&eqs, &e);
                } else {
                    int h;
                    for (h = 0; h < 6; h++) {
                        uint8_t fm = hp2[h][3];
                        if ((mask & fm) == fm) {
                            TriF2Eq e;
                            memset(&e, 0, sizeof(e));
                            if (hp2[h][0]) e.vars[e.n_vars++] = pairs[i].v0;
                            if (hp2[h][1]) e.vars[e.n_vars++] = pairs[i].v1;
                            e.rhs = hp2[h][2];
                            for (b = 0; b < 4; b++) if ((fm >> b) & 1U) e.supp_cids[e.n_supp++] = bcid[b];
                            f2eq_push(&eqs, &e);
                        }
                    }
                }
            }
            i = j;
        }
    }

    /* Extract ALL 14 affine hyperplanes in F_2^3 (captures ALL 30 non-UNSAT w3-XOR masks!) */
    if (ntriples >= 4) {
        static const uint8_t hp3[14][5] = {
            /* a0, a1, a2, rhs, forb_mask */
            { 1, 0, 0, 1, 0x0F }, { 1, 0, 0, 0, 0xF0 },
            { 0, 1, 0, 1, 0x33 }, { 0, 1, 0, 0, 0xCC },
            { 0, 0, 1, 1, 0x55 }, { 0, 0, 1, 0, 0xAA },
            { 1, 1, 0, 0, 0x3C }, { 1, 1, 0, 1, 0xC3 },
            { 1, 0, 1, 0, 0x5A }, { 1, 0, 1, 1, 0xA5 },
            { 0, 1, 1, 0, 0x66 }, { 0, 1, 1, 1, 0x99 },
            { 1, 1, 1, 0, 0x96 }, { 1, 1, 1, 1, 0x69 }
        };
        qsort(triples, (size_t)ntriples, sizeof(TriTripleRec), cmp_tri_triple_rec);
        i = 0;
        while (i < ntriples) {
            uint8_t mask = 0;
            int bcid[8] = { 0, 0, 0, 0, 0, 0, 0, 0 };
            j = i;
            while (j < ntriples &&
                   triples[j].v0 == triples[i].v0 &&
                   triples[j].v1 == triples[i].v1 &&
                   triples[j].v2 == triples[i].v2) {
                uint8_t bt = triples[j].bit;
                if (!((mask >> bt) & 1U)) {
                    mask |= (uint8_t)(1U << bt);
                    bcid[bt] = triples[j].cid;
                }
                j++;
            }
            /* Need at least 4 clauses on this triple to imply an affine hyperplane in F_2^3 */
            if (j - i >= 4) {
                if (mask == 0xFF) {
                    TriF2Eq e;
                    memset(&e, 0, sizeof(e));
                    e.n_vars = 0; e.rhs = 1;
                    for (b = 0; b < 8; b++) e.supp_cids[e.n_supp++] = bcid[b];
                    f2eq_push(&eqs, &e);
                } else {
                    int h;
                    for (h = 0; h < 14; h++) {
                        uint8_t fm = hp3[h][4];
                        if ((mask & fm) == fm) {
                            TriF2Eq e;
                            memset(&e, 0, sizeof(e));
                            if (hp3[h][0]) e.vars[e.n_vars++] = triples[i].v0;
                            if (hp3[h][1]) e.vars[e.n_vars++] = triples[i].v1;
                            if (hp3[h][2]) e.vars[e.n_vars++] = triples[i].v2;
                            e.rhs = hp3[h][3];
                            for (b = 0; b < 8; b++) if ((fm >> b) & 1U) e.supp_cids[e.n_supp++] = bcid[b];
                            f2eq_push(&eqs, &e);
                        }
                    }
                }
            }
            i = j;
        }
    }

    free(pairs);
    free(triples);

    res->f2_eqs_extracted = eqs.len;
    if (eqs.len == 0 || eqs.len > 16384) {
        free(eqs.data);
        res->f2_ms = get_time_ms() - t0;
        return TRI_NONE;
    }

    /* Bitset Gaussian Elimination over F_2 with exact equation provenance */
    int words_v = (n_vars + 64) >> 6;
    int words_e = (eqs.len + 63) >> 6;
    int max_piv = n_vars + 1;

    int *piv_slot = (int *)malloc((size_t)max_piv * sizeof(int));
    for (i = 0; i < max_piv; i++) piv_slot[i] = -1;

    int cap_rows = (eqs.len < max_piv ? eqs.len : max_piv) + 4;
    uint64_t *piv_v = (uint64_t *)calloc((size_t)cap_rows * (size_t)words_v, sizeof(uint64_t));
    uint64_t *piv_p = (uint64_t *)calloc((size_t)cap_rows * (size_t)words_e, sizeof(uint64_t));
    uint8_t *piv_r = (uint8_t *)calloc((size_t)cap_rows, sizeof(uint8_t));
    int *piv_hb = (int *)malloc((size_t)cap_rows * sizeof(int));
    int n_piv = 0;

    uint64_t *cur_v = (uint64_t *)calloc((size_t)words_v, sizeof(uint64_t));
    uint64_t *cur_p = (uint64_t *)calloc((size_t)words_e, sizeof(uint64_t));
    int found_unsat = 0;

    for (i = 0; i < eqs.len; i++) {
        memset(cur_v, 0, (size_t)words_v * sizeof(uint64_t));
        memset(cur_p, 0, (size_t)words_e * sizeof(uint64_t));
        for (j = 0; j < eqs.data[i].n_vars; j++) {
            int vv = eqs.data[i].vars[j];
            cur_v[vv >> 6] ^= (1ULL << (vv & 63));
        }
        uint8_t cur_r = (uint8_t)(eqs.data[i].rhs & 1);
        cur_p[i >> 6] ^= (1ULL << (i & 63));

        while (1) {
            int hb = tri_highest_bit(cur_v, words_v);
            if (hb < 0) {
                if (cur_r == 1) found_unsat = 1;
                break;
            }
            int sl = piv_slot[hb];
            if (sl == -1) {
                int idx = n_piv++;
                piv_slot[hb] = idx;
                piv_hb[idx] = hb;
                memcpy(piv_v + (size_t)idx * (size_t)words_v, cur_v, (size_t)words_v * sizeof(uint64_t));
                memcpy(piv_p + (size_t)idx * (size_t)words_e, cur_p, (size_t)words_e * sizeof(uint64_t));
                piv_r[idx] = cur_r;
                break;
            } else {
                const uint64_t *rv = piv_v + (size_t)sl * (size_t)words_v;
                const uint64_t *rp = piv_p + (size_t)sl * (size_t)words_e;
                int w;
                for (w = 0; w < words_v; w++) cur_v[w] ^= rv[w];
                for (w = 0; w < words_e; w++) cur_p[w] ^= rp[w];
                cur_r ^= piv_r[sl];
            }
        }
        if (found_unsat) break;
    }

    res->f2_rank = n_piv;

    if (found_unsat) {
        int cert_cnt = 0;
        for (i = 0; i < eqs.len; i++) {
            if ((cur_p[i >> 6] >> (i & 63)) & 1ULL) cert_cnt++;
        }
        res->f2_cert_eqs = cert_cnt;

        if (cert_path && cert_path[0]) {
            FILE *fp = fopen(cert_path, "w");
            if (fp) {
                fprintf(fp, "CERT_TYPE F2_LINEAR\n");
                fprintf(fp, "NUM_EQS %d\n", cert_cnt);
                for (i = 0; i < eqs.len; i++) {
                    if (!((cur_p[i >> 6] >> (i & 63)) & 1ULL)) continue;
                    const TriF2Eq *e = &eqs.data[i];
                    fprintf(fp, "EQ %d %d", e->rhs, e->n_vars);
                    for (j = 0; j < e->n_vars; j++) fprintf(fp, " %d", e->vars[j]);
                    fprintf(fp, " | %d", e->n_supp);
                    for (j = 0; j < e->n_supp; j++) fprintf(fp, " %d", e->supp_cids[j]);
                    fputc('\n', fp);
                }
                fclose(fp);
            }
        }

        free(cur_v); free(cur_p);
        free(piv_slot); free(piv_v); free(piv_p); free(piv_r); free(piv_hb);
        free(eqs.data);
        res->status = TRI_UNSAT_F2;
        res->f2_ms = get_time_ms() - t0;
        return TRI_UNSAT_F2;
    }

    /* Consistent system: fast RREF back-substitution to extract non-local units & equivalences */
    if (n_piv >= 2 && n_piv <= 1024) {
        int v_hi;
        for (v_hi = 1; v_hi <= n_vars; v_hi++) {
            int sl_hi = piv_slot[v_hi];
            if (sl_hi == -1) continue;
            uint64_t *rv_hi = piv_v + (size_t)sl_hi * (size_t)words_v;
            int v_lo;
            for (v_lo = v_hi - 1; v_lo >= 1; v_lo--) {
                int sl_lo = piv_slot[v_lo];
                if (sl_lo != -1 && ((rv_hi[v_lo >> 6] >> (v_lo & 63)) & 1ULL)) {
                    const uint64_t *rv_lo = piv_v + (size_t)sl_lo * (size_t)words_v;
                    int w;
                    for (w = 0; w < words_v; w++) rv_hi[w] ^= rv_lo[w];
                    piv_r[sl_hi] ^= piv_r[sl_lo];
                }
            }
            /* Count weight of reduced row */
            int wt = 0, w;
            for (w = 0; w < words_v; w++) wt += tri_popcount64(rv_hi[w]);
            if (wt == 1) {
                iv_push(&res->derived_units, piv_r[sl_hi] ? v_hi : -v_hi);
            } else if (wt == 2) {
                int other = -1;
                for (w = 0; w < words_v; w++) {
                    uint64_t mask = rv_hi[w];
                    while (mask) {
                        uint64_t lsb = mask & (uint64_t)(-(int64_t)mask);
                        int bit = 0;
                        while (((lsb >> bit) & 1ULL) == 0ULL) bit++;
                        int vv = (w << 6) | bit;
                        if (vv != v_hi) other = vv;
                        mask ^= lsb;
                    }
                }
                if (other > 0) {
                    if (piv_r[sl_hi] == 0) {
                        /* other == v_hi => (-other v v_hi) & (other v -v_hi) */
                        iv_push(&res->derived_equiv_a, -other); iv_push(&res->derived_equiv_b, v_hi);
                        iv_push(&res->derived_equiv_a, other);  iv_push(&res->derived_equiv_b, -v_hi);
                    } else {
                        /* other == -v_hi => (other v v_hi) & (-other v -v_hi) */
                        iv_push(&res->derived_equiv_a, other);  iv_push(&res->derived_equiv_b, v_hi);
                        iv_push(&res->derived_equiv_a, -other); iv_push(&res->derived_equiv_b, -v_hi);
                    }
                }
            }
        }
    }

    free(cur_v); free(cur_p);
    free(piv_slot); free(piv_v); free(piv_p); free(piv_r); free(piv_hb);
    free(eqs.data);
    res->f2_ms = get_time_ms() - t0;
    return TRI_NONE;
}

/* ========================================================================== */
/* LAYER B: CERTIFYING TSEITIN-SUM + RUP FAILED-LIT + AMO-CLIQUE CUTTING PLANES*/
/* ========================================================================== */

typedef struct {
    IntVec lits;
    IntVec src_cids;
    uint8_t alive;
} CpItem;

typedef struct {
    const CNFInstance *cnf;
    IntVec *pos_occ;
    IntVec *neg_occ;
    int8_t *val;
    int *trail;
    int trail_len;
} CpPropCtx;

static int cp_propagate(CpPropCtx *ctx, int qhead) {
    const CNFInstance *cnf = ctx->cnf;
    int8_t *val = ctx->val;
    int *trail = ctx->trail;
    while (qhead < ctx->trail_len) {
        int lit = trail[qhead++];
        int v = (lit > 0) ? lit : -lit;
        int want = (lit > 0) ? 1 : -1;
        IntVec *fl = (want == 1) ? &ctx->neg_occ[v] : &ctx->pos_occ[v];
        int i, j;
        for (i = 0; i < fl->len; i++) {
            const RawClause *rc = &cnf->clauses[fl->data[i]];
            int un_cnt = 0, un_lit = 0, sat = 0;
            for (j = 0; j < rc->len; j++) {
                int u = rc->lits[j];
                int uv = (u > 0) ? u : -u;
                int8_t uval = val[uv];
                if (uval == 0) {
                    un_cnt++;
                    un_lit = u;
                    if (un_cnt >= 2) break;
                } else if ((u > 0 && uval == 1) || (u < 0 && uval == -1)) {
                    sat = 1;
                    break;
                }
            }
            if (sat || un_cnt >= 2) continue;
            if (un_cnt == 0) return 1; /* Conflict */
            int nv = (un_lit > 0) ? un_lit : -un_lit;
            int8_t nwant = (un_lit > 0) ? 1 : -1;
            if (val[nv] == 0) {
                val[nv] = nwant;
                trail[ctx->trail_len++] = un_lit;
            } else if (val[nv] != nwant) {
                return 1;
            }
        }
    }
    return 0;
}

static void cp_unwind(CpPropCtx *ctx, int saved_len) {
    int i;
    for (i = saved_len; i < ctx->trail_len; i++) {
        int lit = ctx->trail[i];
        int v = (lit > 0) ? lit : -lit;
        ctx->val[v] = 0;
    }
    ctx->trail_len = saved_len;
}

static int cmp_int_asc(const void *pa, const void *pb) {
    int a = *(const int *)pa;
    int b = *(const int *)pb;
    return (a < b) ? -1 : ((a > b) ? 1 : 0);
}

typedef struct {
    int *lits;
    int len;
    int item_idx;
} CpAloView;

static int cmp_alo_view(const void *pa, const void *pb) {
    const CpAloView *a = (const CpAloView *)pa;
    const CpAloView *b = (const CpAloView *)pb;
    if (a->len != b->len) return (a->len < b->len) ? -1 : 1;
    int i;
    for (i = 0; i < a->len; i++) {
        if (a->lits[i] != b->lits[i]) return (a->lits[i] < b->lits[i]) ? -1 : 1;
    }
    return 0;
}

static void write_cp_certificate(
    const char *cert_path,
    const IntVec *rup_units,
    const CpItem *items,
    const CpAloView *alos,
    const int *grp_indices,
    int m_alo,
    const IntVec *cliques,
    int k_amo
) {
    if (!cert_path || !cert_path[0]) return;
    FILE *fp = fopen(cert_path, "w");
    if (!fp) return;
    int i, j;
    fprintf(fp, "CERT_TYPE CP_CARD\n");
    fprintf(fp, "RUP_UNITS %d", rup_units->len);
    for (i = 0; i < rup_units->len; i++) fprintf(fp, " %d", rup_units->data[i]);
    fputc('\n', fp);
    fprintf(fp, "NUM_ALO %d\n", m_alo);
    for (i = 0; i < m_alo; i++) {
        const CpAloView *av = &alos[grp_indices[i]];
        const IntVec *sc = &items[av->item_idx].src_cids;
        fprintf(fp, "ALO %d", av->len);
        for (j = 0; j < av->len; j++) fprintf(fp, " %d", av->lits[j]);
        fprintf(fp, " | %d", sc->len);
        for (j = 0; j < sc->len; j++) fprintf(fp, " %d", sc->data[j]);
        fputc('\n', fp);
    }
    fprintf(fp, "NUM_AMO %d\n", k_amo);
    for (i = 0; i < k_amo; i++) {
        fprintf(fp, "AMO %d", cliques[i].len);
        for (j = 0; j < cliques[i].len; j++) fprintf(fp, " %d", cliques[i].data[j]);
        fputc('\n', fp);
    }
    fclose(fp);
}

static int tri_run_cp_layer(const CNFInstance *cnf, const char *cert_path, TriResult *res) {
    double t0 = get_time_ms();
    int n_vars = cnf->num_vars;
    int n_cl = cnf->num_clauses;
    if (n_vars <= 0 || n_cl <= 0 || n_vars > 4096 || n_cl > 120000) {
        res->cp_ms = get_time_ms() - t0;
        return TRI_NONE;
    }

    int i, j, k;
    int n_bin = 0;
    for (i = 0; i < n_cl; i++) {
        if (cnf->clauses[i].len == 0) {
            res->cp_ms = get_time_ms() - t0;
            return TRI_NONE;
        }
        if (cnf->clauses[i].len == 2) n_bin++;
    }
    if (n_bin < 3) {
        res->cp_ms = get_time_ms() - t0;
        return TRI_NONE;
    }

    /* 1. Build occurrence index & run initial Level-0 Unit Propagation */
    CpPropCtx ctx;
    ctx.cnf = cnf;
    ctx.pos_occ = (IntVec *)calloc((size_t)(n_vars + 1), sizeof(IntVec));
    ctx.neg_occ = (IntVec *)calloc((size_t)(n_vars + 1), sizeof(IntVec));
    ctx.val = (int8_t *)calloc((size_t)(n_vars + 1), sizeof(int8_t));
    ctx.trail = (int *)malloc((size_t)(n_vars + 4) * sizeof(int));
    ctx.trail_len = 0;

    int init_confl = 0;
    for (i = 0; i < n_cl; i++) {
        const RawClause *rc = &cnf->clauses[i];
        int taut = 0;
        for (j = 0; j < rc->len; j++) {
            int l = rc->lits[j];
            for (k = 0; k < j; k++) {
                if (rc->lits[k] == -l) { taut = 1; break; }
            }
            if (taut) break;
        }
        if (taut) continue;
        if (rc->len == 1) {
            int l = rc->lits[0];
            int v = (l > 0) ? l : -l;
            int8_t want = (l > 0) ? 1 : -1;
            if (ctx.val[v] == 0) {
                ctx.val[v] = want;
                ctx.trail[ctx.trail_len++] = l;
            } else if (ctx.val[v] != want) {
                init_confl = 1;
            }
        }
        for (j = 0; j < rc->len; j++) {
            int l = rc->lits[j];
            if (l > 0) iv_push(&ctx.pos_occ[l], i);
            else iv_push(&ctx.neg_occ[-l], i);
        }
    }

    if (init_confl || cp_propagate(&ctx, 0)) {
        /* Direct Level-0 UP conflict -> let normal solver emit trivial RUP proof */
        for (i = 1; i <= n_vars; i++) { iv_free(&ctx.pos_occ[i]); iv_free(&ctx.neg_occ[i]); }
        free(ctx.pos_occ); free(ctx.neg_occ); free(ctx.val); free(ctx.trail);
        res->cp_ms = get_time_ms() - t0;
        return TRI_NONE;
    }

    /* 2. Tseitin Linear Chain Contraction (reconstruct split ALOs with exact 1-based provenance) */
    CpItem *items = (CpItem *)calloc((size_t)n_cl, sizeof(CpItem));
    int *p_cnt = (int *)calloc((size_t)(n_vars + 1), sizeof(int));
    int *n_cnt = (int *)calloc((size_t)(n_vars + 1), sizeof(int));
    int *p_id  = (int *)malloc((size_t)(n_vars + 1) * sizeof(int));
    int *n_id  = (int *)malloc((size_t)(n_vars + 1) * sizeof(int));
    for (i = 0; i <= n_vars; i++) { p_id[i] = -1; n_id[i] = -1; }

    for (i = 0; i < n_cl; i++) {
        const RawClause *rc = &cnf->clauses[i];
        int taut = 0;
        iv_init(&items[i].lits);
        iv_init(&items[i].src_cids);
        for (j = 0; j < rc->len; j++) {
            int l = rc->lits[j];
            int dup = 0;
            for (k = 0; k < items[i].lits.len; k++) {
                if (items[i].lits.data[k] == l) { dup = 1; break; }
                if (items[i].lits.data[k] == -l) { taut = 1; break; }
            }
            if (taut) break;
            if (!dup) iv_push(&items[i].lits, l);
        }
        if (taut || items[i].lits.len == 0) {
            items[i].alive = 0;
            continue;
        }
        items[i].alive = 1;
        iv_push(&items[i].src_cids, i + 1);
        for (j = 0; j < items[i].lits.len; j++) {
            int l = items[i].lits.data[j];
            if (l > 0) { p_cnt[l]++; p_id[l] = i; }
            else       { n_cnt[-l]++; n_id[-l] = i; }
        }
    }

    uint8_t *vmark = (uint8_t *)calloc((size_t)(n_vars + 1), sizeof(uint8_t));
    for (i = 1; i <= n_vars; i++) {
        if (p_cnt[i] == 1 && n_cnt[i] == 1) {
            int i1 = p_id[i];
            int i2 = n_id[i];
            if (i1 >= 0 && i2 >= 0 && i1 != i2 && items[i1].alive && items[i2].alive &&
                items[i1].lits.len >= 3 && items[i2].lits.len >= 3) {
                /* Verify disjoint variable scopes (excluding i) for exact coeff-1 linear sum */
                int ok = 1;
                for (j = 0; j < items[i1].lits.len; j++) {
                    int av = items[i1].lits.data[j];
                    av = (av > 0) ? av : -av;
                    if (av != i) vmark[av] = 1;
                }
                for (j = 0; j < items[i2].lits.len; j++) {
                    int av = items[i2].lits.data[j];
                    av = (av > 0) ? av : -av;
                    if (av != i && vmark[av]) { ok = 0; break; }
                }
                for (j = 0; j < items[i1].lits.len; j++) {
                    int av = items[i1].lits.data[j];
                    av = (av > 0) ? av : -av;
                    vmark[av] = 0;
                }
                if (ok) {
                    /* Remove +i from i1 */
                    int w = 0;
                    for (j = 0; j < items[i1].lits.len; j++) {
                        if (items[i1].lits.data[j] != i) items[i1].lits.data[w++] = items[i1].lits.data[j];
                    }
                    items[i1].lits.len = w;
                    /* Append i2 \ {-i} to i1 and update single-occurrence pointers */
                    for (j = 0; j < items[i2].lits.len; j++) {
                        int l = items[i2].lits.data[j];
                        if (l == -i) continue;
                        iv_push(&items[i1].lits, l);
                        if (l > 0 && p_cnt[l] == 1 && p_id[l] == i2) p_id[l] = i1;
                        if (l < 0 && n_cnt[-l] == 1 && n_id[-l] == i2) n_id[-l] = i1;
                    }
                    for (j = 0; j < items[i2].src_cids.len; j++) {
                        iv_push(&items[i1].src_cids, items[i2].src_cids.data[j]);
                    }
                    items[i2].alive = 0;
                    p_cnt[i] = 0; n_cnt[i] = 0;
                }
            }
        }
    }
    free(p_cnt); free(n_cnt); free(p_id); free(n_id);

    /* 3. Bounded Level-0 RUP Failed-Literal Wave (fast C99 O(delta) trail unwind!) */
    IntVec rup_units;
    iv_init(&rup_units);
    double bin_frac = (double)n_bin / (double)n_cl;
    int cp_ret = TRI_NONE;

    if (ctx.trail_len > 0 && bin_frac >= 0.35 && n_vars <= 3000) {
        IntVec alo_vars;
        iv_init(&alo_vars);
        for (i = 0; i < n_cl; i++) {
            if (!items[i].alive || items[i].lits.len < 3) continue;
            for (j = 0; j < items[i].lits.len; j++) {
                int l = items[i].lits.data[j];
                int v = (l > 0) ? l : -l;
                if (ctx.val[v] == 0 && !vmark[v]) {
                    vmark[v] = 1;
                    iv_push(&alo_vars, v);
                }
            }
        }
        for (i = 0; i < alo_vars.len; i++) vmark[alo_vars.data[i]] = 0;

        int pass;
        double fl_limit_ms = t0 + 80.0; /* Strictly bounded 80ms budget in C99! */
        for (pass = 0; pass < 32 && cp_ret == TRI_NONE; pass++) {
            int progressed = 0;
            for (i = 0; i < alo_vars.len; i++) {
                if ((i & 31) == 0 && get_time_ms() > fl_limit_ms) { progressed = 0; break; }
                int v = alo_vars.data[i];
                if (ctx.val[v] != 0) continue;

                int saved = ctx.trail_len;
                ctx.val[v] = 1;
                ctx.trail[ctx.trail_len++] = v;
                int confl = cp_propagate(&ctx, saved);
                cp_unwind(&ctx, saved);

                if (confl) {
                    iv_push(&rup_units, -v);
                    int pstart = ctx.trail_len;
                    ctx.val[v] = -1;
                    ctx.trail[ctx.trail_len++] = -v;
                    if (cp_propagate(&ctx, pstart)) {
                        res->cp_rup_units = rup_units.len;
                        write_cp_certificate(cert_path, &rup_units, items, NULL, NULL, 0, NULL, 0);
                        cp_ret = TRI_UNSAT_CP;
                        break;
                    }
                    progressed = 1;
                }
            }
            if (!progressed) break;
        }
        iv_free(&alo_vars);
    }

    /* 4. Automatic AMO-Clique Cover Cutting-Planes Refutation */
    if (cp_ret == TRI_NONE) {
        CpAloView *alos = (CpAloView *)malloc((size_t)n_cl * sizeof(CpAloView));
        int n_alos = 0;
        IntVec tmp_rem;
        iv_init(&tmp_rem);

        for (i = 0; i < n_cl; i++) {
            if (!items[i].alive || items[i].lits.len < 2) continue;
            tmp_rem.len = 0;
            int sat = 0, all_pos = 1;
            for (j = 0; j < items[i].lits.len; j++) {
                int l = items[i].lits.data[j];
                int v = (l > 0) ? l : -l;
                int8_t vv = ctx.val[v];
                if (vv != 0) {
                    if ((l > 0 && vv == 1) || (l < 0 && vv == -1)) { sat = 1; break; }
                } else {
                    if (l < 0) all_pos = 0;
                    iv_push(&tmp_rem, l);
                }
            }
            if (sat) continue;
            if (tmp_rem.len == 0) {
                res->cp_rup_units = rup_units.len;
                write_cp_certificate(cert_path, &rup_units, items, NULL, NULL, 0, NULL, 0);
                cp_ret = TRI_UNSAT_CP;
                break;
            }
            if (all_pos && tmp_rem.len >= 2) {
                int *arr = (int *)malloc((size_t)tmp_rem.len * sizeof(int));
                memcpy(arr, tmp_rem.data, (size_t)tmp_rem.len * sizeof(int));
                qsort(arr, (size_t)tmp_rem.len, sizeof(int), cmp_int_asc);
                alos[n_alos].lits = arr;
                alos[n_alos].len = tmp_rem.len;
                alos[n_alos].item_idx = i;
                n_alos++;
            }
        }
        iv_free(&tmp_rem);

        /* Deduplicate ALOs (sorted by len, lex) */
        if (cp_ret == TRI_NONE && n_alos >= 2) {
            qsort(alos, (size_t)n_alos, sizeof(CpAloView), cmp_alo_view);
            int u_alos = 0;
            for (i = 0; i < n_alos; i++) {
                if (u_alos > 0 && alos[i].len == alos[u_alos - 1].len &&
                    memcmp(alos[i].lits, alos[u_alos - 1].lits, (size_t)alos[i].len * sizeof(int)) == 0) {
                    free(alos[i].lits);
                } else {
                    alos[u_alos++] = alos[i];
                }
            }
            n_alos = u_alos;
        }

        if (cp_ret == TRI_NONE && n_alos >= 2) {
            /* Build binary mutual-exclusion graph on positive vars: edge (u, v) iff reduced (-u v -v) exists */
            IntVec *excl = (IntVec *)calloc((size_t)(n_vars + 1), sizeof(IntVec));
            int has_excl = 0;
            for (i = 0; i < n_cl; i++) {
                const RawClause *rc = &cnf->clauses[i];
                int r0 = 0, r1 = 0, rcnt = 0, sat = 0;
                for (j = 0; j < rc->len; j++) {
                    int l = rc->lits[j];
                    int v = (l > 0) ? l : -l;
                    int8_t vv = ctx.val[v];
                    if (vv != 0) {
                        if ((l > 0 && vv == 1) || (l < 0 && vv == -1)) { sat = 1; break; }
                    } else {
                        rcnt++;
                        if (rcnt == 1) r0 = l;
                        else if (rcnt == 2) r1 = l;
                        else break;
                    }
                }
                if (!sat && rcnt == 2 && r0 < 0 && r1 < 0 && r0 != r1) {
                    int u = -r0, v = -r1;
                    iv_push(&excl[u], v);
                    iv_push(&excl[v], u);
                    has_excl = 1;
                }
            }

            if (has_excl) {
                /* Deduplicate excl adjacency lists and sort for O(log d) or bitset/stamp intersection */
                for (i = 1; i <= n_vars; i++) {
                    if (excl[i].len > 1) {
                        qsort(excl[i].data, (size_t)excl[i].len, sizeof(int), cmp_int_asc);
                        int w = 1;
                        for (j = 1; j < excl[i].len; j++) {
                            if (excl[i].data[j] != excl[i].data[w - 1]) excl[i].data[w++] = excl[i].data[j];
                        }
                        excl[i].len = w;
                    }
                }

                /* Test candidate disjoint ALO groups: each distinct length class + greedy shortest-first */
                int *grp_idx = (int *)malloc((size_t)n_alos * sizeof(int));
                int *uni = (int *)malloc((size_t)(n_vars + 2) * sizeof(int));
                uint8_t *in_unc = (uint8_t *)calloc((size_t)(n_vars + 1), sizeof(uint8_t));
                uint8_t *in_cand = (uint8_t *)calloc((size_t)(n_vars + 1), sizeof(uint8_t));
                int *cands = (int *)malloc((size_t)(n_vars + 2) * sizeof(int));
                int *next_cands = (int *)malloc((size_t)(n_vars + 2) * sizeof(int));

                /* Pass over distinct length groups [g_start..g_end), plus final pass over all lengths */
                int g_start = 0;
                int mode_all = 0;
                while (cp_ret == TRI_NONE && !mode_all) {
                    int g_end = g_start;
                    if (g_start < n_alos) {
                        int klen = alos[g_start].len;
                        while (g_end < n_alos && alos[g_end].len == klen) g_end++;
                    } else {
                        g_start = 0;
                        g_end = n_alos;
                        mode_all = 1;
                    }

                    /* Build maximal pairwise-disjoint ALO subset inside [g_start..g_end) */
                    int m_alo = 0, uni_len = 0;
                    for (i = g_start; i < g_end; i++) {
                        int clash = 0;
                        for (j = 0; j < alos[i].len; j++) {
                            if (vmark[alos[i].lits[j]]) { clash = 1; break; }
                        }
                        if (!clash) {
                            grp_idx[m_alo++] = i;
                            for (j = 0; j < alos[i].len; j++) {
                                int v = alos[i].lits[j];
                                vmark[v] = 1;
                                uni[uni_len++] = v;
                            }
                        }
                    }
                    for (i = 0; i < uni_len; i++) vmark[uni[i]] = 0;

                    if (m_alo >= 2) {
                        for (i = 0; i < uni_len; i++) in_unc[uni[i]] = 1;
                        int unc_rem = uni_len;

                        IntVec *cliques = (IntVec *)calloc((size_t)(m_alo + 1), sizeof(IntVec));
                        int n_clq = 0;

                        while (unc_rem > 0 && n_clq < m_alo) {
                            /* Pick uncovered vertex with highest degree inside uncovered */
                            int best_v = -1, best_d = -1;
                            for (i = 0; i < uni_len; i++) {
                                int u = uni[i];
                                if (!in_unc[u]) continue;
                                int d = 0;
                                for (j = 0; j < excl[u].len; j++) {
                                    if (in_unc[excl[u].data[j]]) d++;
                                }
                                if (d > best_d) { best_d = d; best_v = u; }
                            }
                            if (best_v == -1) break;

                            IntVec *cq = &cliques[n_clq++];
                            iv_init(cq);
                            iv_push(cq, best_v);
                            in_unc[best_v] = 0;
                            unc_rem--;

                            int nc = 0;
                            for (j = 0; j < excl[best_v].len; j++) {
                                int nb = excl[best_v].data[j];
                                if (in_unc[nb]) {
                                    cands[nc++] = nb;
                                    in_cand[nb] = 1;
                                }
                            }

                            while (nc > 0) {
                                int pick = cands[0], pick_d = -1;
                                for (i = 0; i < nc; i++) {
                                    int u = cands[i];
                                    int d = 0;
                                    for (j = 0; j < excl[u].len; j++) {
                                        if (in_cand[excl[u].data[j]]) d++;
                                    }
                                    if (d > pick_d) { pick_d = d; pick = u; }
                                }
                                iv_push(cq, pick);
                                in_unc[pick] = 0;
                                unc_rem--;

                                /* Intersect cands with excl[pick] */
                                int nnc = 0;
                                for (j = 0; j < excl[pick].len; j++) {
                                    int nb = excl[pick].data[j];
                                    if (in_cand[nb] && nb != pick) next_cands[nnc++] = nb;
                                }
                                for (i = 0; i < nc; i++) in_cand[cands[i]] = 0;
                                for (i = 0; i < nnc; i++) {
                                    cands[i] = next_cands[i];
                                    in_cand[cands[i]] = 1;
                                }
                                nc = nnc;
                            }
                        }

                        /* Clear any leftover in_unc flags */
                        for (i = 0; i < uni_len; i++) in_unc[uni[i]] = 0;

                        if (unc_rem == 0 && n_clq < m_alo) {
                            res->cp_rup_units = rup_units.len;
                            res->cp_alo_count = m_alo;
                            res->cp_amo_count = n_clq;
                            write_cp_certificate(cert_path, &rup_units, items, alos, grp_idx, m_alo, cliques, n_clq);
                            cp_ret = TRI_UNSAT_CP;
                        }

                        for (i = 0; i < n_clq; i++) iv_free(&cliques[i]);
                        free(cliques);
                    }

                    if (!mode_all) g_start = g_end;
                }

                free(grp_idx); free(uni); free(in_unc); free(in_cand);
                free(cands); free(next_cands);
            }

            for (i = 1; i <= n_vars; i++) iv_free(&excl[i]);
            free(excl);
        }

        for (i = 0; i < n_alos; i++) free(alos[i].lits);
        free(alos);
    }

    iv_free(&rup_units);
    free(vmark);
    for (i = 0; i < n_cl; i++) { iv_free(&items[i].lits); iv_free(&items[i].src_cids); }
    free(items);
    for (i = 1; i <= n_vars; i++) { iv_free(&ctx.pos_occ[i]); iv_free(&ctx.neg_occ[i]); }
    free(ctx.pos_occ); free(ctx.neg_occ); free(ctx.val); free(ctx.trail);

    if (cp_ret != TRI_NONE) res->status = cp_ret;
    res->cp_ms = get_time_ms() - t0;
    return cp_ret;
}

#endif /* NEXOVIUM_TRI_PARADIGM_L0_H */
