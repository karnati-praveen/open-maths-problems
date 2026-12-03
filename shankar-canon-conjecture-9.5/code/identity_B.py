"""Exact checks of B_k = C(3k+2,k)/9 + (8/9) C(3k,k)/((k+1)(2k+1)).

Checks against Shankar's closed form and against brute-force counting of
lattice words from the definition. Also checks the generating-function
identity symbolically.
"""
from fractions import Fraction as F
from math import comb
import sympy as sp

def C(n, k):
    return comb(n, k) if 0 <= k <= n else 0

def B_closed(k):  # Shankar, Theorem 6.2
    return C(3*k, k) - 2*C(3*k, k-1) + C(3*k, k-2)

def B_dec(k):
    return F(C(3*k+2, k), 9) + F(8, 9) * F(C(3*k, k), (k+1)*(2*k+1))

def B_brute(k):
    """Count words with k each of 1,2,3, every prefix #1>=#2>=#3,
    and every 1 before every 3."""
    cnt = 0
    def rec(a, b, c, seen3):
        nonlocal cnt
        if a == b == c == k:
            cnt += 1
            return
        if a < k and not seen3:
            rec(a+1, b, c, seen3)
        if b < a:
            rec(a, b+1, c, seen3)
        if c < b:
            rec(a, b, c+1, True)
    rec(0, 0, 0, False)
    return cnt

assert all(F(B_closed(k)) == B_dec(k) for k in range(500))
assert [B_brute(k) for k in range(8)] == [B_closed(k) for k in range(8)]

T = sp.symbols('T')
assert sp.simplify(T**3/(9*(3-2*T)) + sp.Rational(8, 9)*T*(3-T)/2
                   - T*(T-2)**2/(3-2*T)) == 0

print("identity OK for k<500; brute force OK for k<8; GF identity OK")
