#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/*
 * Independent 3D Finite-Volume solver for the courtroom airborne transmission
 * model (VIRIS-3D global deposition vs VIRIS-3D-L Robin boundary condition).
 *
 * Domain: [0, Lx] x [0, Ly] x [0, Lz] = 8.9 m x 5.6 m x 3.0 m
 */

#define NX 45
#define NY 28
#define NZ 15
#define NP 10

static inline int idx(int i, int j, int k) {
    return (i * NY + j) * NZ + k;
}

typedef struct {
    const char *name;
    double global_gamma;   /* s^-1 */
    double robin_coeff;    /* v_w * F / D in m^-1 */
} CaseConfig;

typedef struct {
    double x, y, z;
    int is_infectious;
} Person;

/* Check if person p (0-indexed: 0..9 for P1..P10) is present at time t (seconds) */
static int is_present(int p, double t) {
    /* Witness P10 (index 9): present only for the last 34 minutes (2040 s) */
    if (p == 9) {
        return (t >= 10800.0 - 2040.0);
    }
    /* Breaks: 2:00-2:05 (0-300), 2:23-2:30 (1380-1800),
       2:55-3:10 (3300-4200), 3:44-3:50 (6240-6600) */
    int in_break = (t < 300.0) ||
                   (t >= 1380.0 && t < 1800.0) ||
                   (t >= 3300.0 && t < 4200.0) ||
                   (t >= 6240.0 && t < 6600.0);
    if (in_break && p >= 4) {
        return 0; /* P5..P9 leave during breaks */
    }
    return 1;
}

int main(void) {
    const double Lx = 8.9, Ly = 5.6, Lz = 3.0;
    const double V = Lx * Ly * Lz; /* 149.52 m^3 */
    const double S = 2.0 * (Lx * Ly + Lx * Lz + Ly * Lz); /* 186.68 m^2 */

    const double dx = Lx / NX;
    const double dy = Ly / NY;
    const double dz = Lz / NZ;
    const double dV = dx * dy * dz;

    /* Physical parameters from Table 1 of EJAM-UserGuide.tex */
    const double lambda = 6.4e-5; /* s^-1 (Courtroom) */
    const double beta = 1.7e-4;   /* s^-1 */
    const double gamma_table = 1.1e-4; /* s^-1 */
    const double v_w_table = 7.6e-4;   /* m/s */
    const double D = 0.8 * lambda * pow(V, 2.0 / 3.0);

    const double mu = 0.325;
    const double d_m = 300.0;
    const double I_dose = -log(0.5) / d_m;

    /* Activity: Talking for all (or P1 talking, others talking/resting) */
    const double A_emit = 40.0;   /* particles/s (Talking) */
    const double rho_talk = 2.2e-4; /* m^3/s (Talking) */
    const double sigma = 0.2;     /* m, Gaussian kernel std dev */

    const double T_end = 10800.0; /* 3 hours */
    const double dt_step = 6.0;   /* 6 s breathing cycle */
    const int n_sub = 4;
    const double dt = dt_step / n_sub; /* 1.5 s */
    const int n_steps = (int)(T_end / dt_step);

    printf("Domain: %.2f x %.2f x %.2f m, V = %.4f m^3, S = %.4f m^2, S/V = %.6f m^-1\n",
           Lx, Ly, Lz, V, S, S / V);
    printf("Grid: %d x %d x %d (dx=%.4f, dy=%.4f, dz=%.4f), dt=%.2f s\n",
           NX, NY, NZ, dx, dy, dz, dt);
    printf("D = %.6e m^2/s, CFL_total = %.4f\n",
           D, D * dt * (1.0 / (dx * dx) + 1.0 / (dy * dy) + 1.0 / (dz * dz)));

    double k_matched = (gamma_table * V) / (D * S);
    double k_table_vw = v_w_table / D;
    printf("Matched v_w*F/D for gamma_eff=gamma: %.6f m^-1\n", k_matched);
    printf("Table F=1 v_w/D: %.6f m^-1\n\n", k_table_vw);

    /* Approximate seating positions from courtroom_agent_locs.png (>= 1.5 m apart) */
    Person people[NP] = {
        {5.6, 0.8, 1.8, 1}, /* P1 (infectious) */
        {4.1, 0.8, 1.8, 0}, /* P2 */
        {2.6, 0.8, 1.8, 0}, /* P3 */
        {7.1, 0.8, 1.8, 0}, /* P4 */
        {6.7, 3.4, 1.8, 0}, /* P5 */
        {8.0, 4.8, 1.8, 0}, /* P6 */
        {8.0, 3.3, 1.8, 0}, /* P7 */
        {2.2, 3.6, 1.8, 0}, /* P8 */
        {3.7, 4.8, 1.8, 0}, /* P9 */
        {4.7, 3.6, 1.8, 0}  /* P10 */
    };

    const int N = NX * NY * NZ;
    double *gauss[NP];
    for (int p = 0; p < NP; ++p) {
        gauss[p] = (double *)malloc(N * sizeof(double));
        double sum = 0.0;
        for (int i = 0; i < NX; ++i) {
            double x = (i + 0.5) * dx;
            for (int j = 0; j < NY; ++j) {
                double y = (j + 0.5) * dy;
                for (int k = 0; k < NZ; ++k) {
                    double z = (k + 0.5) * dz;
                    double r2 = (x - people[p].x) * (x - people[p].x) +
                                (y - people[p].y) * (y - people[p].y) +
                                (z - people[p].z) * (z - people[p].z);
                    double g = exp(-r2 / (2.0 * sigma * sigma));
                    gauss[p][idx(i, j, k)] = g;
                    sum += g * dV;
                }
            }
        }
        for (int n = 0; n < N; ++n) {
            gauss[p][n] /= sum;
        }
    }

    CaseConfig cases[4] = {
        {"VIRIS-3D (global gamma)", gamma_table, 0.0},
        {"(a) VIRIS-3D-L (paper v_w*F/D = 1.1e-4 m^-1)", 0.0, 1.1e-4},
        {"(b) VIRIS-3D-L (matched gamma_eff = gamma)", 0.0, k_matched},
        {"(c) VIRIS-3D-L (F=1, v_w = 7.6e-4 m/s)", 0.0, k_table_vw}
    };

    double *C = (double *)malloc(N * sizeof(double));
    double *C_next = (double *)malloc(N * sizeof(double));

    for (int c = 0; c < 4; ++c) {
        memset(C, 0, N * sizeof(double));
        double dose[NP] = {0};
        double total_emitted = 0.0;
        double total_bulk_loss = 0.0;
        double total_inhaled = 0.0;
        double total_surface_loss = 0.0;

        double kappa = beta + lambda + cases[c].global_gamma;
        double vwF = cases[c].robin_coeff * D;

        /* Effective Robin transfer coefficient h_eff = vwF / (1 + vwF * d / (2D)) */
        double hx = vwF / (1.0 + 0.5 * cases[c].robin_coeff * dx);
        double hy = vwF / (1.0 + 0.5 * cases[c].robin_coeff * dy);
        double hz = vwF / (1.0 + 0.5 * cases[c].robin_coeff * dz);

        double gamma_eff_end = 0.0;
        double c_wall_ratio_end = 0.0;
        double c_avg_end = 0.0;
        double c_std_ratio_end = 0.0;

        for (int step = 0; step < n_steps; ++step) {
            double t_mid = (step + 0.5) * dt_step;
            int present[NP];
            for (int p = 0; p < NP; ++p) {
                present[p] = is_present(p, t_mid);
            }

            for (int sub = 0; sub < n_sub; ++sub) {
                double surf_flux_rate = 0.0;
                double total_mass = 0.0;
                double c_wall_sum = 0.0;

                for (int i = 0; i < NX; ++i) {
                    for (int j = 0; j < NY; ++j) {
                        for (int k = 0; k < NZ; ++k) {
                            int id = idx(i, j, k);
                            double cc = C[id];
                            total_mass += cc * dV;

                            /* Diffusion fluxes */
                            double lap = 0.0;
                            /* X faces */
                            double flux_xm = (i > 0) ? D * (C[idx(i - 1, j, k)] - cc) / dx : -hx * cc;
                            double flux_xp = (i < NX - 1) ? D * (C[idx(i + 1, j, k)] - cc) / dx : -hx * cc;
                            lap += (flux_xm + flux_xp) / dx;

                            /* Y faces */
                            double flux_ym = (j > 0) ? D * (C[idx(i, j - 1, k)] - cc) / dy : -hy * cc;
                            double flux_yp = (j < NY - 1) ? D * (C[idx(i, j + 1, k)] - cc) / dy : -hy * cc;
                            lap += (flux_ym + flux_yp) / dy;

                            /* Z faces */
                            double flux_zm = (k > 0) ? D * (C[idx(i, j, k - 1)] - cc) / dz : -hz * cc;
                            double flux_zp = (k < NZ - 1) ? D * (C[idx(i, j, k + 1)] - cc) / dz : -hz * cc;
                            lap += (flux_zm + flux_zp) / dz;

                            /* Track surface loss and wall concentration */
                            if (i == 0) { surf_flux_rate += hx * cc * dy * dz; c_wall_sum += (cc / (1.0 + 0.5 * cases[c].robin_coeff * dx)) * dy * dz; }
                            if (i == NX - 1) { surf_flux_rate += hx * cc * dy * dz; c_wall_sum += (cc / (1.0 + 0.5 * cases[c].robin_coeff * dx)) * dy * dz; }
                            if (j == 0) { surf_flux_rate += hy * cc * dx * dz; c_wall_sum += (cc / (1.0 + 0.5 * cases[c].robin_coeff * dy)) * dx * dz; }
                            if (j == NY - 1) { surf_flux_rate += hy * cc * dx * dz; c_wall_sum += (cc / (1.0 + 0.5 * cases[c].robin_coeff * dy)) * dx * dz; }
                            if (k == 0) { surf_flux_rate += hz * cc * dx * dy; c_wall_sum += (cc / (1.0 + 0.5 * cases[c].robin_coeff * dz)) * dx * dy; }
                            if (k == NZ - 1) { surf_flux_rate += hz * cc * dx * dy; c_wall_sum += (cc / (1.0 + 0.5 * cases[c].robin_coeff * dz)) * dx * dy; }

                            /* Source and inhalation sink */
                            double src = A_emit * mu * gauss[0][id];
                            double sink_R = 0.0;
                            for (int p = 0; p < NP; ++p) {
                                if (present[p]) {
                                    sink_R += rho_talk * gauss[p][id];
                                }
                            }

                            double bulk_loss = kappa * cc;
                            double inh_loss = sink_R * cc;

                            C_next[id] = cc + dt * (lap - bulk_loss - inh_loss + src);
                            if (C_next[id] < 0.0) C_next[id] = 0.0;

                            total_emitted += src * dV * dt;
                            total_bulk_loss += bulk_loss * dV * dt;
                            total_inhaled += inh_loss * dV * dt;
                        }
                    }
                }
                total_surface_loss += surf_flux_rate * dt;

                if (step == n_steps - 1 && sub == n_sub - 1 && total_mass > 0.0) {
                    gamma_eff_end = surf_flux_rate / total_mass;
                    double c_avg = total_mass / V;
                    double c_wall_avg = c_wall_sum / S;
                    c_wall_ratio_end = c_wall_avg / c_avg;
                    c_avg_end = c_avg;
                    double var = 0.0;
                    for (int n = 0; n < N; ++n) {
                        var += (C[n] - c_avg) * (C[n] - c_avg) * dV;
                    }
                    c_std_ratio_end = sqrt(var / V) / c_avg;
                }

                memcpy(C, C_next, N * sizeof(double));

                /* Integrate inhaled dose for susceptible individuals */
                for (int p = 1; p < NP; ++p) {
                    if (present[p]) {
                        double c_at_p = 0.0;
                        for (int n = 0; n < N; ++n) {
                            c_at_p += C[n] * gauss[p][n] * dV;
                        }
                        dose[p] += rho_talk * c_at_p * dt;
                    }
                }
            }
        }

        double mass_end = 0.0;
        for (int n = 0; n < N; ++n) mass_end += C[n] * dV;
        double mass_balance_err = fabs(total_emitted - (mass_end + total_bulk_loss + total_inhaled + total_surface_loss)) / total_emitted;

        double risk_sum = 0.0;
        printf("=== %s ===\n", cases[c].name);
        printf("  C_avg(3h) = %.2f #/m^3, rel_std(C) = %.3f, C_wall/C_avg = %.4f, gamma_eff(3h) = %.3e s^-1\n",
               c_avg_end, c_std_ratio_end, c_wall_ratio_end, gamma_eff_end);
        printf("  Mass balance rel err = %.3e (emitted=%.1f, end=%.1f, bulk=%.1f, surf=%.1f, inh=%.1f)\n",
               mass_balance_err, total_emitted, mass_end, total_bulk_loss, total_surface_loss, total_inhaled);
        printf("  Individual risks P2..P10:");
        for (int p = 1; p < NP; ++p) {
            double risk = 1.0 - exp(-I_dose * dose[p]);
            risk_sum += risk;
            printf(" P%d=%.1f%%", p + 1, 100.0 * risk);
        }
        printf("\n  Average risk (P2..P10): %.2f%%\n\n", 100.0 * risk_sum / (NP - 1));
    }

    for (int p = 0; p < NP; ++p) free(gauss[p]);
    free(C);
    free(C_next);
    return 0;
}
