"""For k = 3, 4 Dixmier's theorem determines g(k,n) exactly for every n (k-1 always divides one
of n, n-1, n-2), with an explicit extremal set. Evaluate G of that set for all n up to NMAX and
compare with the OEIS closed forms:
  k=3: A047838(m) = floor(m^2/2) - 1,        g(3,n) = A047838(n-2)
  k=4: A183859(m) = m - 1 + ceil(m^2/3),     g(4,n) = A183859(n-4)
Frobenius numbers are computed by the round-robin shortest-path method mod min(A)."""
import sys
from math import gcd


def frob(A):
    A = sorted(A)
    a1 = A[0]
    INF = float('inf')
    d = [INF] * a1
    d[0] = 0
    for a in A[1:]:
        g = gcd(a1, a)
        for p in range(g):
            cyc = []
            q = p
            for _ in range(a1 // g):
                cyc.append(q)
                q = (q + a) % a1
            s = min(range(len(cyc)), key=lambda i: d[cyc[i]])
            if d[cyc[s]] == INF:
                continue
            for i in range(len(cyc)):
                u = cyc[(s + i) % len(cyc)]
                v = (u + a) % a1
                if d[u] + a < d[v]:
                    d[v] = d[u] + a
    return max(d) - a1


def dixmier_set(k, n):
    if n % (k - 1) == 0:
        q = n // (k - 1)
        return [q * i for i in range(1, k - 1)] + [n - 1, n]
    if (n - 1) % (k - 1) == 0:
        q = (n - 1) // (k - 1)
        return [q * i for i in range(1, k)] + [n]
    if (n - 2) % (k - 1) == 0:
        return list(range(n - k + 1, n + 1))
    return None


def A047838(m):
    return m * m // 2 - 1


def A183859(m):
    return m - 1 + -(-m * m // 3)


nmax = int(sys.argv[1]) if len(sys.argv) > 1 else 3000
bad = 0
for k, f, off, n0 in [(3, A047838, 2, 4), (4, A183859, 4, 5)]:
    for n in range(n0, nmax + 1):
        A = dixmier_set(k, n)
        assert A is not None and len(set(A)) == k and max(A) <= n
        assert gcd(*A) == 1
        v = frob(A)
        if v != f(n - off):
            bad += 1
            if bad < 10:
                print('mismatch', k, n, A, v, f(n - off))
    print(f'k={k}: checked {n0}<=n<={nmax}, G(Dixmier set) vs OEIS formula')
print('mismatches:', bad)
# cross-check against brute-force files
for k, f, off in [(3, A047838, 2), (4, A183859, 4)]:
    for line in open(f'data/g_k{k}.txt'):
        if line.startswith('#'):
            continue
        kk, n, g = map(int, line.split()[:3])
        assert g == f(n - off) == frob(dixmier_set(k, n)), (k, n)
print('published rows k=3 and k=4 (n<=70) equal both')
