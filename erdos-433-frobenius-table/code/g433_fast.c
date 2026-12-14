/* g(k,n) for Erdos #433, single k, with exact pruning.
 * Method: Frobenius number by round-robin shortest paths mod min(A) (as g433.c), but the
 * search over A = {a1<...<ak} is pruned with Schur's bound G(A) <= (a1-1)(ak-1)-1 (gcd(A)=1):
 * a branch with smallest element a1 cannot beat the current best once (a1-1)(N-1)-1 <= best.
 * The search is seeded with the consecutive set {N-K+1..N}. Ties: reports the
 * lexicographically first maximiser and the number of maximisers.
 * Usage: g433_fast K NMIN NMAX
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static long long distv[8192];
static int gcd(int a, int b) { while (b) { int t = a % b; a = b; b = t; } return a; }

static long long frob(const int *A, int k) {
    int a1 = A[0];
    if (a1 == 1) return -1;
    for (int r = 0; r < a1; r++) distv[r] = -1;
    distv[0] = 0;
    for (int i = 1; i < k; i++) {
        int a = A[i], d = gcd(a1, a);
        for (int p = 0; p < d; p++) {
            long long mn = -1; int start = -1;
            for (int q = p, c = 0; c < a1 / d; c++, q = (q + a) % a1)
                if (distv[q] >= 0 && (mn < 0 || distv[q] < mn)) { mn = distv[q]; start = q; }
            if (start < 0) continue;
            int q = start;
            for (int c = 0; c < a1 / d; c++) {
                int nq = (q + a) % a1;
                long long cand = distv[q] + a;
                if (distv[nq] < 0 || cand < distv[nq]) distv[nq] = cand;
                q = nq;
            }
        }
    }
    long long mx = 0;
    for (int r = 0; r < a1; r++) { if (distv[r] < 0) return -2; if (distv[r] > mx) mx = distv[r]; }
    return mx - a1;
}

static int K, N, cur[64], best[64];
static long long bestG, nbest;

static void rec(int pos, int from, int g) {
    if (pos == K) {
        if (g != 1) return;
        long long G = frob(cur, K);
        if (G > bestG) { bestG = G; nbest = 1; memcpy(best, cur, sizeof(int) * K); }
        else if (G == bestG) nbest++;
        return;
    }
    for (int x = from; x <= N - (K - pos - 1); x++) {
        if (pos == 0 && (long long)(x - 1) * (N - 1) - 1 < bestG) continue; /* Schur bound */
        cur[pos] = x;
        rec(pos + 1, x + 1, pos == 0 ? x : gcd(g, x));
    }
}

int main(int argc, char **argv) {
    K = atoi(argv[1]);
    int nmin = atoi(argv[2]), nmax = atoi(argv[3]);
    for (N = nmin; N <= nmax; N++) {
        int E[64];
        for (int i = 0; i < K; i++) E[i] = N - K + 1 + i;
        long long GE = frob(E, K);
        bestG = GE - 1; nbest = 0; /* seed just below G(E) so E itself is counted */
        rec(0, 1, 0);
        printf("%d %d %lld %lld %lld {", K, N, bestG, nbest, GE);
        for (int i = 0; i < K; i++) printf(i ? ",%d" : "%d", best[i]);
        printf("}\n");
        fflush(stdout);
    }
    return 0;
}
