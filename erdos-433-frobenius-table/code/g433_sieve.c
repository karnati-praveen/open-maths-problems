/* Independent check of g(k,n) (Erdos #433) by a different Frobenius algorithm.
 * For each A (|A| = k, A in {1..n}, gcd 1): boolean sieve of representable integers up to
 * the Schur bound L = (a1-1)(ak-1); G(A) = largest non-representable integer <= L.
 * Pruning: Schur's bound (a1-1)(n-1)-1 < best  => skip that a1.
 * Usage: g433_sieve K NMIN NMAX   -> "k n g(k,n)"
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static unsigned char *rep;
static int K, N, cur[64];
static long long best;

static int gcd(int a, int b) { while (b) { int t = a % b; a = b; b = t; } return a; }

static long long G_sieve(void) {
    long long L = (long long)(cur[0] - 1) * (cur[K - 1] - 1);
    if (cur[0] == 1) return -1;
    memset(rep, 0, L + 1);
    rep[0] = 1;
    for (long long x = 1; x <= L; x++)
        for (int i = 0; i < K; i++)
            if (x >= cur[i] && rep[x - cur[i]]) { rep[x] = 1; break; }
    for (long long x = L; x >= 0; x--) if (!rep[x]) return x;
    return -1;
}

static void rec(int pos, int from, int g) {
    if (pos == K) {
        if (g != 1) return;
        long long v = G_sieve();
        if (v > best) best = v;
        return;
    }
    if (pos == 0) { /* largest a1 first, so the bound bites early */
        for (int x = N - K + 1; x >= 1; x--) {
            if ((long long)(x - 1) * (N - 1) - 1 < best) break; /* bound decreases with x */
            cur[0] = x;
            rec(1, x + 1, x);
        }
        return;
    }
    for (int x = from; x <= N - (K - pos - 1); x++) {
        cur[pos] = x;
        rec(pos + 1, x + 1, gcd(g, x));
    }
}

int main(int argc, char **argv) {
    K = atoi(argv[1]);
    int nmin = atoi(argv[2]), nmax = atoi(argv[3]);
    rep = malloc((size_t)nmax * nmax + 16);
    for (N = nmin; N <= nmax; N++) {
        best = -100;
        rec(0, 1, 0);
        printf("%d %d %lld\n", K, N, best);
        fflush(stdout);
    }
    return 0;
}
