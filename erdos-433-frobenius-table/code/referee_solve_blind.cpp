// Referee program (written blind by a separate agent instance) for Erdos #433.
// Edited for publication: output files are written to the current directory, the
// residue-table width was raised from 64 to 256 (so a1 up to 255 is allowed), and the
// k=3..6 ranges were extended to n=70, 70, 128, 90 to cover the published tables.
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <vector>

struct Range {
    int k;
    int min_n;
    int max_n;
};

static constexpr int INF = 1000000000;

int dixmier_lower(int k, int n) {
    return ((n - 2) / (k - 1)) * (n - k + 1) - 1;
}

int dixmier_upper(int k, int n) {
    int ceil_val = (n - 1 + (k - 1) - 1) / (k - 1);
    return (ceil_val - 1) * n - 1;
}

// Update residue table d (length a1) with generator a
inline void add_generator(int a1, int a, int* d) {
    int step = a % a1;
    if (step == 0) return;
    int g = std::gcd(a1, step);
    int L = a1 / g;
    int steps = 2 * L - 1;
    for (int s = 0; s < g; ++s) {
        int cur = s;
        for (int t = 0; t < steps; ++t) {
            int nxt = cur + step;
            if (nxt >= a1) nxt -= a1;
            int cand = d[cur] + a;
            if (cand < d[nxt]) {
                d[nxt] = cand;
            }
            cur = nxt;
        }
    }
}

// Direct verification of G(A) from scratch (no recursion state)
int frobenius_direct(const std::vector<int>& A) {
    int a1 = A[0];
    std::vector<int> d(a1, INF);
    d[0] = 0;
    for (size_t i = 1; i < A.size(); ++i) {
        add_generator(a1, A[i], d.data());
    }
    int mx = 0;
    for (int r = 0; r < a1; ++r) {
        if (d[r] > mx) mx = d[r];
    }
    return mx - a1;
}

struct Solver {
    int k;
    int n;
    int best_g;
    std::vector<int> best_set;
    std::vector<int> cur_set;
    // Stack of residue tables: d_stack[depth * 256 + r]
    std::vector<int> d_stack;

    void dfs(int depth, int min_next, int cur_gcd) {
        int a1 = cur_set[0];
        int rem = k - depth;
        if (rem == 1) {
            // Last element must be n
            if (min_next > n) return;
            if (std::gcd(cur_gcd, n) != 1) return;
            int* d_cur = &d_stack[depth * 256];
            const int* d_prev = &d_stack[(depth - 1) * 256];
            std::copy(d_prev, d_prev + a1, d_cur);
            add_generator(a1, n, d_cur);
            int mx = 0;
            for (int r = 0; r < a1; ++r) {
                if (d_cur[r] > mx) mx = d_cur[r];
            }
            int gval = mx - a1;
            if (gval > best_g) {
                best_g = gval;
                cur_set[depth] = n;
                best_set = cur_set;
            }
            return;
        }

        int max_a = n - rem + 1; // since a_k = n and elements strictly increase
        int* d_cur = &d_stack[depth * 256];
        const int* d_prev = &d_stack[(depth - 1) * 256];

        for (int a = min_next; a <= max_a; ++a) {
            int ng = std::gcd(cur_gcd, a);
            // If ng > 1 and ng divides n and rem == 2? Handled by rem == 1 or gcd check:
            // Actually if ng > 1 and rem == 2, next is n, wait: no, rem == 2 means one more before n.
            std::copy(d_prev, d_prev + a1, d_cur);
            add_generator(a1, a, d_cur);

            // Compute M_i = max_{r % ng == 0} d_cur[r]
            int Mi = 0;
            for (int r = 0; r < a1; r += ng) {
                if (d_cur[r] > Mi) Mi = d_cur[r];
            }
            // Proven upper bound: G(A) <= Mi - a1 + (ng - 1) * n
            int ub = Mi - a1 + (ng - 1) * n;
            if (ub <= best_g) continue;

            cur_set[depth] = a;
            dfs(depth + 1, a + 1, ng);
        }
    }

    int solve_exact_max_n(int k_in, int n_in, int prev_best, std::vector<int>& out_set) {
        k = k_in;
        n = n_in;
        best_g = std::max(prev_best, dixmier_lower(k, n) - 1);
        cur_set.assign(k, 0);
        best_set.clear();
        d_stack.assign(k * 256, INF);

        // a1 >= 2; also (a1 - 1) * n - a1 > best_g => a1 * (n - 1) > best_g + n
        int min_a1 = std::max(2, (best_g + n) / (n - 1) + 1);
        int max_a1 = n - k + 1;
        for (int a1 = min_a1; a1 <= max_a1; ++a1) {
            if ((a1 - 1) * n - a1 <= best_g) continue;
            cur_set[0] = a1;
            std::fill(d_stack.begin(), d_stack.begin() + a1, INF);
            d_stack[0] = 0;
            dfs(1, a1 + 1, a1);
        }
        out_set = best_set;
        return best_g;
    }
};

// Unpruned brute-force for small n sanity check
int brute_force_unpruned(int k, int n) {
    std::vector<int> comb(k);
    int best = -1;
    auto rec = [&](auto& self, int idx, int start, int g) -> void {
        if (idx == k) {
            if (g == 1) {
                int val = frobenius_direct(comb);
                if (val > best) best = val;
            }
            return;
        }
        for (int v = start; v <= n - (k - 1 - idx); ++v) {
            comb[idx] = v;
            int ng = (idx == 0) ? v : std::gcd(g, v);
            self(self, idx + 1, v + 1, ng);
        }
    };
    rec(rec, 0, 1, 0);
    return best;
}

int main() {
    auto t0 = std::chrono::steady_clock::now();

    // 1. Sanity check k=2 for 3 <= n <= 20
    for (int n = 3; n <= 20; ++n) {
        int bf = brute_force_unpruned(2, n);
        int expected = (n - 1) * (n - 2) - 1;
        if (bf != expected) {
            std::cerr << "FAIL k=2 n=" << n << " got " << bf << " expected " << expected << "\n";
            return 1;
        }
    }
    std::cout << "Sanity check k=2 (3<=n<=20) PASSED: g(2,n) = (n-1)(n-2)-1\n";

    // 2. Unpruned cross-check on small ranges for k=3..8
    Solver solver;
    for (int k = 3; k <= 8; ++k) {
        int cur_best = -1;
        for (int n = k + 1; n <= std::min(22, k + 15); ++n) {
            std::vector<int> aset;
            int g_pruned = solver.solve_exact_max_n(k, n, cur_best, aset);
            cur_best = g_pruned;
            int g_bf = brute_force_unpruned(k, n);
            if (g_pruned != g_bf) {
                std::cerr << "CROSS-CHECK FAIL k=" << k << " n=" << n
                          << " pruned=" << g_pruned << " bf=" << g_bf << "\n";
                return 1;
            }
        }
    }
    std::cout << "Unpruned brute-force cross-check PASSED for k=3..8, small n\n";

    // 3. Full Task 1 ranges
    std::vector<Range> ranges = {
        {3, 4, 70},
        {4, 5, 70},
        {5, 6, 128},
        {6, 7, 90},
        {7, 8, 36},
        {8, 9, 30},
    };

    std::ofstream fout("ref_values.txt");
    std::ofstream fsets("ref_sets.txt");
    for (const auto& rg : ranges) {
        auto tk0 = std::chrono::steady_clock::now();
        int cur_best = -1;
        std::vector<int> best_set_overall;
        for (int n = rg.min_n; n <= rg.max_n; ++n) {
            std::vector<int> aset;
            int g_val = solver.solve_exact_max_n(rg.k, n, cur_best, aset);
            if (g_val > cur_best) {
                cur_best = g_val;
                best_set_overall = aset;
            }
            int lb = dixmier_lower(rg.k, n);
            int ub = dixmier_upper(rg.k, n);
            if (cur_best < lb || cur_best > ub) {
                std::cerr << "DIXMIER BOUND VIOLATION k=" << rg.k << " n=" << n
                          << " val=" << cur_best << " [" << lb << ", " << ub << "]\n";
                return 1;
            }
            // Also verify direct Frobenius computation of the winning set
            if (!best_set_overall.empty()) {
                int check = frobenius_direct(best_set_overall);
                if (check != cur_best) {
                    std::cerr << "SET VERIFY FAIL k=" << rg.k << " n=" << n << "\n";
                    return 1;
                }
            }
            fout << rg.k << " " << n << " " << cur_best << "\n";
            fsets << rg.k << " " << n << " " << cur_best << " {";
            for (size_t i = 0; i < best_set_overall.size(); ++i) {
                if (i) fsets << ",";
                fsets << best_set_overall[i];
            }
            fsets << "}\n";
        }
        auto tk1 = std::chrono::steady_clock::now();
        double secs = std::chrono::duration<double>(tk1 - tk0).count();
        std::cout << "Finished k=" << rg.k << " (" << rg.min_n << ".." << rg.max_n << ") in "
                  << secs << " s\n";
    }

    auto t1 = std::chrono::steady_clock::now();
    double total_secs = std::chrono::duration<double>(t1 - t0).count();
    std::cout << "Total runtime: " << total_secs << " s\n";
    return 0;
}
