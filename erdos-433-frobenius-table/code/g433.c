/* g(k,n) = max Frobenius number G(A) over A subset {1..n}, |A| = k, gcd(A) = 1.
 * Frobenius number via shortest paths on residues mod a1 = min(A) (Dijkstra-free
 * round-robin of Boecker & Liptak): dist[r] = least representable number = r mod a1;
 * G(A) = max_r dist[r] - a1.
 * Usage: g433 KMAX NMAX  -> prints "k n g(k,n) argmax-set" for 2<=k<=KMAX, k<n<=NMAX.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static long long distv[4096];

static int gcd(int a, int b) { while (b) { int t = a % b; a = b; b = t; } return a; }

/* round-robin algorithm: process generators one at a time; for each generator a,
 * relax along cycles of the residue graph mod a1. */
static long long frob(const int *A, int k) {
    int a1 = A[0];
    if (a1 == 1) return -1;
    for (int r = 0; r < a1; r++) distv[r] = -1; /* -1 = infinity */
    distv[0] = 0;
    for (int i = 1; i < k; i++) {
        int a = A[i];
        int d = gcd(a1, a);
        for (int p = 0; p < d; p++) {
            /* find min on the cycle through residue p */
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
static long long bestG;

static void rec(int pos, int from, int g) {
    if (pos == K) {
        if (g != 1) return;
        long long G = frob(cur, K);
        if (G > bestG) { bestG = G; memcpy(best, cur, sizeof(int) * K); }
        return;
    }
    for (int x = from; x <= N - (K - pos - 1); x++) {
        cur[pos] = x;
        rec(pos + 1, x + 1, pos == 0 ? x : gcd(g, x));
    }
}

int main(int argc, char **argv) {
    int KMAX = atoi(argv[1]), NMAX = atoi(argv[2]);
    for (K = 2; K <= KMAX; K++)
        for (N = K + 1; N <= NMAX; N++) {
            bestG = -100;
            rec(0, 1, 0);
            printf("%d %d %lld {", K, N, bestG);
            for (int i = 0; i < K; i++) printf(i ? ",%d" : "%d", best[i]);
            printf("}\n");
            fflush(stdout);
        }
    return 0;
}
