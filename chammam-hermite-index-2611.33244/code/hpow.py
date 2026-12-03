"""Independent check: Hankel determinants of real Cauchy powers H^lam of the
Hermite functional (Chammam, arXiv:2611.33244v1). Moments = coefficients of
G(t)^lam, G(t) = sum_k (1/2)_k t^{2k}. Exact rationals throughout."""
import sys
from fractions import Fraction as F

def moments(lam, N):
    G = [F(0)]*(N+1); c = F(1)
    for k in range(0, N//2+1):
        G[2*k] = c; c *= F(2*k+1, 2)          # (1/2)_{k+1} = (1/2)_k (k+1/2)
    Fm = [F(0)]*(N+1); Fm[0] = F(1)
    for n in range(1, N+1):                    # Miller recurrence, G0 = 1
        s = F(0)
        for k in range(1, n+1):
            if G[k]: s += ((lam+1)*k - n) * G[k] * Fm[n-k]
        Fm[n] = s / n
    return Fm

def first_nonpositive(lam, kmax):
    m = moments(lam, 2*kmax)
    # leading principal minors of Hankel matrix via fraction-exact elimination:
    # Delta_k = prod of pivots 0..k (no pivoting; a zero/negative pivot = first failure)
    n = kmax+1
    M = [[m[i+j] for j in range(n)] for i in range(n)]
    for i in range(n):
        p = M[i][i]
        if p <= 0: return i, p       # Delta_i = Delta_{i-1} * p, Delta_{i-1} > 0
        for r in range(i+1, n):
            f = M[r][i] / p
            if f:
                Mi = M[i]; Mr = M[r]
                for c in range(i, n): Mr[c] -= f * Mi[c]
    return None, None

for s in sys.argv[1:]:
    lam_s, kmax = s.split(':'); lam = F(lam_s); kmax = int(kmax)
    k, p = first_nonpositive(lam, kmax)
    print(f"lambda={lam_s}: first Delta_k <= 0 at k={k}" if k is not None
          else f"lambda={lam_s}: all Delta_k > 0 for k <= {kmax}", flush=True)
