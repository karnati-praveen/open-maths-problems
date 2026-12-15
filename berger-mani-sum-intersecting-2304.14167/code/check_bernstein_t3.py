import math
from fractions import Fraction

# Exact degree-12 Bernstein certificate for 1 - R(u) on [1/2, 1],
# matching R_poly_le_one in lean/R4_T3_Poly.lean:
#   R(u) = (u - 1/2) * S(u)^2,
#   S(u) = (-17 u^4 - 8 u^3 + 22 u^2 + 15 u + 1) / 10.
S_desc = [Fraction(-17, 10), Fraction(-4, 5), Fraction(11, 5), Fraction(3, 2), Fraction(1, 10)]
S_asc = S_desc[::-1]
d = len(S_asc) - 1
SS = [Fraction(0)] * (2 * d + 1)
for i in range(d + 1):
    for j in range(d + 1):
        SS[i + j] += S_asc[i] * S_asc[j]

R_asc = [Fraction(0)] * (2 * d + 2)
for i, c in enumerate(SS):
    R_asc[i + 1] += c
    R_asc[i] -= Fraction(1, 2) * c

P_asc = [-c for c in R_asc]
P_asc[0] += Fraction(1)

# Substitute a = 2*(1 - u), b = 2*u - 1 (so a + b = 1, u = a/2 + b)
# and elevate degree 9 -> 12 via multiplication by (a + b)^3.
N = 12
bern = [Fraction(0)] * (N + 1)
for k, pk in enumerate(P_asc):
    if pk == 0:
        continue
    p1 = [Fraction(math.comb(k, r), 2 ** (k - r)) for r in range(k + 1)]
    m = N - k
    p2 = [Fraction(math.comb(m, s)) for s in range(m + 1)]
    for r, c1 in enumerate(p1):
        for s, c2 in enumerate(p2):
            bern[r + s] += pk * c1 * c2

print("Bernstein coefficients of (a + b)^3 * (1 - R(u)) on [1/2, 1] (deg 12):")
for j, bj in enumerate(bern):
    print(f"  a^{N - j} b^{j}: {bj} = {float(bj):.6f}")
assert all(b >= 0 for b in bern), "Negative Bernstein coefficient found!"
print("ALL >= 0? True")
