#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

#define GRID_SIZE 37
#define T_MAX 16
#define OFFSET 17

typedef struct {
    int cells[9][2];
    int count;
    int h, w;
    uint16_t norm_mask; // 3x3 normalized to (0,0)
} Seed;

static Seed seeds[85];
static int num_seeds = 0;

static uint16_t normalize_3x3(int cells[][2], int count, int *out_h, int *out_w) {
    int min_r = 10, min_c = 10, max_r = -10, max_c = -10;
    for (int i = 0; i < count; i++) {
        if (cells[i][0] < min_r) min_r = cells[i][0];
        if (cells[i][0] > max_r) max_r = cells[i][0];
        if (cells[i][1] < min_c) min_c = cells[i][1];
        if (cells[i][1] > max_c) max_c = cells[i][1];
    }
    *out_h = max_r - min_r + 1;
    *out_w = max_c - min_c + 1;
    uint16_t m = 0;
    for (int i = 0; i < count; i++) {
        int r = cells[i][0] - min_r;
        int c = cells[i][1] - min_c;
        m |= (1u << (r * 3 + c));
    }
    return m;
}

static uint16_t d4_canonical(int mask) {
    int cells[9][2];
    int count = 0;
    for (int i = 0; i < 9; i++) {
        if ((mask >> i) & 1) {
            cells[count][0] = i / 3;
            cells[count][1] = i % 3;
            count++;
        }
    }
    uint16_t best = 0xFFFF;
    for (int rot = 0; rot < 4; rot++) {
        for (int flip = 0; flip < 2; flip++) {
            int trans[9][2];
            for (int i = 0; i < count; i++) {
                int r = cells[i][0];
                int c = cells[i][1];
                for (int k = 0; k < rot; k++) {
                    int nr = c;
                    int nc = -r;
                    r = nr; c = nc;
                }
                if (flip) c = -c;
                trans[i][0] = r;
                trans[i][1] = c;
            }
            int h, w;
            uint16_t m = normalize_3x3(trans, count, &h, &w);
            if (m < best) best = m;
        }
    }
    return best;
}

static void generate_seeds(void) {
    uint8_t seen[512] = {0};
    for (int mask = 1; mask < 512; mask++) {
        uint16_t canon = d4_canonical(mask);
        if (!seen[canon]) {
            seen[canon] = 1;
            Seed *s = &seeds[num_seeds++];
            int cells[9][2];
            int count = 0;
            for (int i = 0; i < 9; i++) {
                if ((canon >> i) & 1) {
                    cells[count][0] = i / 3;
                    cells[count][1] = i % 3;
                    s->cells[count][0] = i / 3;
                    s->cells[count][1] = i % 3;
                    count++;
                }
            }
            s->count = count;
            s->norm_mask = normalize_3x3(cells, count, &s->h, &s->w);
        }
    }
}

int main(int argc, char **argv) {
    generate_seeds();
    if (num_seeds != 85) {
        fprintf(stderr, "Expected 85 seeds, got %d\n", num_seeds);
        return 1;
    }

    FILE *out = NULL;
    if (argc > 1) {
        out = fopen(argv[1], "w");
        if (!out) {
            perror("fopen");
            return 1;
        }
        fprintf(out, "B_mask,S_mask,psi,omega,phi\n");
    }

    uint64_t rules_psi = 0, rules_omega = 0, rules_phi = 0, rules_phi_and_omega = 0;
    uint8_t b_psi[512] = {0}, b_omega[512] = {0}, b_phi[512] = {0};

    for (int B = 0; B < 512; B++) {
        for (int S = 0; S < 512; S++) {
            int psi = 0, omega = 0, phi = 0;

            for (int si = 0; si < num_seeds; si++) {
                const Seed *sd = &seeds[si];
                uint8_t g0[GRID_SIZE][GRID_SIZE];
                uint8_t g1[GRID_SIZE][GRID_SIZE];
                memset(g0, 0, sizeof(g0));
                memset(g1, 0, sizeof(g1));

                for (int i = 0; i < sd->count; i++) {
                    g0[OFFSET + sd->cells[i][0]][OFFSET + sd->cells[i][1]] = 1;
                }

                // Bounding box of seed
                int min_r = OFFSET, max_r = OFFSET + sd->h - 1;
                int min_c = OFFSET, max_c = OFFSET + sd->w - 1;

                uint8_t (*cur)[GRID_SIZE] = g0;
                uint8_t (*nxt)[GRID_SIZE] = g1;

                for (int t = 1; t <= T_MAX; t++) {
                    int n_min_r = GRID_SIZE, n_max_r = -1;
                    int n_min_c = GRID_SIZE, n_max_c = -1;
                    int cnt = 0;

                    int r_lo = (min_r > 0) ? min_r - 1 : 0;
                    int r_hi = (max_r < GRID_SIZE - 1) ? max_r + 1 : GRID_SIZE - 1;
                    int c_lo = (min_c > 0) ? min_c - 1 : 0;
                    int c_hi = (max_c < GRID_SIZE - 1) ? max_c + 1 : GRID_SIZE - 1;

                    // If 0 in B, any cell with 0 neighbors turns on (even outside [r_lo..r_hi])
                    if (B & 1) {
                        // Infinite quiescent background turns on everywhere -> bbox > 9x9 immediately at t=1
                        cnt = GRID_SIZE * GRID_SIZE;
                        n_min_r = 0; n_max_r = GRID_SIZE - 1;
                        n_min_c = 0; n_max_c = GRID_SIZE - 1;
                    } else {
                        // Clear nxt in active region
                        for (int r = r_lo; r <= r_hi; r++) {
                            for (int c = c_lo; c <= c_hi; c++) {
                                int nb = 0;
                                for (int dr = -1; dr <= 1; dr++) {
                                    int rr = r + dr;
                                    if (rr < 0 || rr >= GRID_SIZE) continue;
                                    for (int dc = -1; dc <= 1; dc++) {
                                        if (dr == 0 && dc == 0) continue;
                                        int cc = c + dc;
                                        if (cc < 0 || cc >= GRID_SIZE) continue;
                                        nb += cur[rr][cc];
                                    }
                                }
                                uint8_t alive = cur[r][c] ? ((S >> nb) & 1) : ((B >> nb) & 1);
                                nxt[r][c] = alive;
                                if (alive) {
                                    cnt++;
                                    if (r < n_min_r) n_min_r = r;
                                    if (r > n_max_r) n_max_r = r;
                                    if (c < n_min_c) n_min_c = c;
                                    if (c > n_max_c) n_max_c = c;
                                }
                            }
                        }
                        // Zero out border of old region if needed (actually nxt outside [r_lo..r_hi] wasn't touched, so clear nxt fully or just memset)
                    }

                    if (cnt == 0) break; // extinct
                    int h = n_max_r - n_min_r + 1;
                    int w = n_max_c - n_min_c + 1;
                    if (h > 9 || w > 9) break; // escaped

                    if (cnt == sd->count && h == sd->h && w == sd->w) {
                        uint16_t m = 0;
                        for (int r = n_min_r; r <= n_max_r; r++) {
                            for (int c = n_min_c; c <= n_max_c; c++) {
                                if (nxt[r][c]) {
                                    m |= (1u << ((r - n_min_r) * 3 + (c - n_min_c)));
                                }
                            }
                        }
                        if (m == sd->norm_mask) {
                            if (n_min_r == OFFSET && n_min_c == OFFSET) {
                                if (t == 1) psi++;
                                else omega++;
                            } else {
                                phi++;
                            }
                            break;
                        }
                    }

                    // Prepare for next step: clear cur in [r_lo..r_hi] so it's clean when swapped
                    uint8_t (*tmp)[GRID_SIZE] = cur;
                    cur = nxt;
                    nxt = tmp;
                    memset(nxt, 0, sizeof(g0));
                    min_r = n_min_r; max_r = n_max_r;
                    min_c = n_min_c; max_c = n_max_c;
                }
            }

            if (psi > 0) { rules_psi++; b_psi[B] = 1; }
            if (omega > 0) { rules_omega++; b_omega[B] = 1; }
            if (phi > 0) { rules_phi++; b_phi[B] = 1; }
            if (phi > 0 && omega > 0) rules_phi_and_omega++;

            if (out) {
                fprintf(out, "%d,%d,%d,%d,%d\n", B, S, psi, omega, phi);
            }
        }
    }

    int bs_psi = 0, bs_omega = 0, bs_phi = 0;
    for (int B = 0; B < 512; B++) {
        bs_psi += b_psi[B];
        bs_omega += b_omega[B];
        bs_phi += b_phi[B];
    }

    printf("psi>0: %llu rules, %d birth sets\n", (unsigned long long)rules_psi, bs_psi);
    printf("omega>0: %llu rules, %d birth sets\n", (unsigned long long)rules_omega, bs_omega);
    printf("phi>0: %llu rules, %d birth sets\n", (unsigned long long)rules_phi, bs_phi);
    printf("phi>0 and omega>0: %llu rules\n", (unsigned long long)rules_phi_and_omega);

    if (out) fclose(out);
    return 0;
}
