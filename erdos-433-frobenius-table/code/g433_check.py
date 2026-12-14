"""Independent check of g(k,n) for Erdos #433 by a different method:
for each k-subset A of {1..n} with gcd 1, mark representable integers with a boolean sieve up to
an a-priori bound and take the largest non-representable one.
Bound: G(A) <= (a1-1)(a_k)-... ; we use the simple Schur-type bound G(A) < a1*a_k <= n*n, so the
sieve runs to n*n + n, which is safely past any gap."""
import sys
from itertools import combinations
from math import gcd
from functools import reduce


def G(A, L):
    rep = bytearray(L + 1)
    rep[0] = 1
    for a in A:  # unbounded knapsack: order of loops makes each a reusable
        for x in range(a, L + 1):
            if rep[x - a]:
                rep[x] = 1
    for x in range(L, -1, -1):
        if not rep[x]:
            return x
    return -1


def g(k, n):
    L = n * n + n
    best, arg = -100, None
    for A in combinations(range(1, n + 1), k):
        if reduce(gcd, A) != 1:
            continue
        v = G(A, L)
        if v > best:
            best, arg = v, A
    return best, arg


if __name__ == '__main__':
    kmax, nmax = int(sys.argv[1]), int(sys.argv[2])
    for k in range(2, kmax + 1):
        for n in range(k + 1, nmax + 1):
            b, a = g(k, n)
            print(k, n, b, '{' + ','.join(map(str, a)) + '}', flush=True)
