import math
from fractions import Fraction

# Take exact degree-9 polynomial S(u) with denom=10:
# qa_desc = [-17/10, -4/5, 11/5, 3/2, 1/10]
#Wait: let's check both denom=10 and exact Chebyshev expansion of R(cos(2*pi*t))!
# R(u) = (u - 1/2) * S(u)^2, with u = cos(2*pi*t) = -cos(2*pi*x) (since t = x - 1/2)!
# Convert monomial u^k into Chebyshev T_m(u) = cos(2*pi*m*t) = (-1)^m cos(2*pi*m*x)!
qa_desc = [Fraction(-17, 10), Fraction(-4, 5), Fraction(11, 5), Fraction(3, 2), Fraction(1, 10)]
S_asc = qa_desc[::-1]
d = len(S_asc) - 1
R_asc = [Fraction(0)] * (2*d + 2)
SS = [Fraction(0)] * (2*d + 1)
for i in range(d+1):
    for j in range(d+1):
        SS[i+j] += S_asc[i]*S_asc[j]
for i, c in enumerate(SS):
    R_asc[i+1] += c
    R_asc[i] -= Fraction(1, 2) * c

# Express monomials 1, u, ..., u^9 in Chebyshev basis T_0, ..., T_9
# u * T_m = (T_{m+1} + T_{|m-1|})/2
T_in_u = [[Fraction(1)]] # T_0 = 1
u_in_T = [[Fraction(1)]] # u^0 = T_0
for k in range(1, 2*d + 2):
    prev = u_in_T[-1]
    nxt = [Fraction(0)] * (k + 1)
    for m, cm in enumerate(prev):
        if cm == 0: continue
        nxt[m+1] += cm / 2
        nxt[abs(m-1)] += cm / 2
    u_in_T.append(nxt)

R_cheb = [Fraction(0)] * (2*d + 2)
for k, ck in enumerate(R_asc):
    for m, tm in enumerate(u_in_T[k]):
        R_cheb[m] += ck * tm

print("R(cos 2pi t) = c0 + sum_{m=1}^9 a_m cos(2pi m t):")
for m, am in enumerate(R_cheb):
    print(f"  m={m}: {am} = {float(am):.6f}")

# So in P(x) = R(-cos 2pi x) = c0 + sum_{m=1}^9 a_m (-1)^m cos(2pi m x):
# The Fourier coefficient hat{P}(m) for m != 0 is hat{P}(m) = ((-1)^m * a_{|m|}) / 2!
# Now for any pair (u, v) with n_int intervals, and any g in 1..9, c >= 1 with gcd(g, c) = 1:
# |int f_{uv}(g theta) P(c theta) dtheta - c0 * p_{uv}| <= sum_{1 <= t <= 9//g} 2 * |hat{P}(g*t)| * (n_int / (pi * c * t))
# Wait: |hat{P}(m)| * 2 = |a_m|! Wait: 2 (for +-t) * |hat{P}(gt)| * (n_int / (pi * c * t)) = |a_{g*t}| * n_int / (pi * c * t)!
bad_pairs = [(1,4,2, Fraction(1,6), 167.17), (1,7,3, Fraction(1,7), 152.00), (1,10,4, Fraction(2,15), 141.87), (2,5,2, Fraction(2,15), 139.60), (1,13,5, Fraction(5,39), 136.41)]
c0 = float(R_cheb[0])
for u, v, n_int, p_uv, max_c in bad_pairs:
    # Need q >= (max_c + 266 - 400) / 998 = q_need!
    # Check both g >= 10 (where tail = 0 AND we need gc >= 16*v) and 1 <= g <= 9!
    q_need = (max_c + 266 - 400) / 998.0
    rhs_val = c0 * float(p_uv)
    print(f"\nPair ({u},{v}): rhs_main = {rhs_val:.5f} vs q_need = {q_need:.5f} (margin = {rhs_val - q_need:.5f})")
    max_c_needed = 0
    for g in range(1, 10):
        # Error = sum_{t=1}^{9//g} |a_{g*t}| * n_int / (pi * c * t)
        err_coeff = sum(abs(float(R_cheb[g*t])) * n_int / (math.pi * t) for t in range(1, 9//g + 1))
        # Need rhs_val - err_coeff / c >= q_need AND g * c >= 16 * v
        c1 = math.ceil(err_coeff / (rhs_val - q_need))
        c2 = math.ceil(16 * v / g)
        c_req = max(c1, c2)
        if c_req > max_c_needed: max_c_needed = c_req
        print(f"  g={g}: err_coeff={err_coeff:.4f}, c_fourier={c1}, c_16v={c2} => c >= {c_req}")
    print(f"  Max finite c for g<=9: {max_c_needed}")
