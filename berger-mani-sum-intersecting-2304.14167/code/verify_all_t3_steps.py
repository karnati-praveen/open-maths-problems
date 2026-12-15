import math
from fractions import Fraction

w2_tab = {(1,3):95,(1,4):103,(1,5):271,(1,6):93,(1,8):102,(2,3):62,(2,5):147,(3,4):192,(3,5):295,(3,7):178,(5,6):11,(5,7):67,(5,8):111,(6,7):234}
w3_tab = {(1,3,5):235,(1,4,7):96,(2,3,7):-125,(2,3,8):178,(3,4,5):-65,(3,5,7):-226,(4,5,6):174,(5,6,8):-21}
def chi3(x): return 0 if x%3==0 else (1 if x%3==1 else -1)
def p_pair(a, b):
    g = math.gcd(a, b)
    u, v = a//g, b//g
    return Fraction(1,9) + Fraction(2*chi3(u)*chi3(v), 9*u*v)
def w2(a, b):
    g = math.gcd(a, b)
    u, v = sorted((a//g, b//g))
    return w2_tab.get((u, v), 164)
def w3(a, b, c):
    g = math.gcd(a, math.gcd(b, c))
    R = tuple(sorted((a//g, b//g, c//g)))
    return w3_tab.get(R, 0)

bad5 = {(1,4),(1,7),(1,10),(2,5),(1,13)}
for u in range(1, 50):
    for v in range(u+1, 50):
        if math.gcd(u, v) != 1 or (u, v) in bad5: continue
        val = (900 + w2(u, v)) * p_pair(u, v)
        assert val <= 133, f"Fail at {u},{v}: {val}"
print("Lemma pair_le_133 verified for all coprime pairs < 50 outside Bad5!")

am = [Fraction(1113,5120), Fraction(5207,12800), Fraction(937,3200), Fraction(821,6400),
      Fraction(-143,6400), Fraction(-23,256), Fraction(-53,640), Fraction(-679,25600),
      Fraction(51,5120), Fraction(289,25600)]
for i in range(10001):
    x = i / 10000.0
    val = float(am[0]) + sum(((-1)**m)*float(am[m])*math.cos(2*math.pi*m*x) for m in range(1, 10))
    ind = 1.0 if (1/3.0 < x < 2/3.0) else 0.0
    assert val <= ind + 1e-12, f"P({x}) = {val} > {ind}"
print("Lemma P(x) <= 1_{(1/3,2/3)}(x) verified on dense grid!")

c_fouriers = {
    (1,4): (2, Fraction(1,6), 1003/6),
    (1,7): (3, Fraction(1,7), 1064/7),
    (1,10): (4, Fraction(2,15), 2128/15),
    (2,5): (2, Fraction(2,15), 2094/15),
    (1,13): (5, Fraction(5,39), 5320/39),
}
c0 = float(am[0])
need_q = []
seen = set()
for (u, v), (n_int, p_uv, c_uv) in c_fouriers.items():
    slack = (400 - c_uv - 2128/9) + 998 * c0 * float(p_uv)
    for g in range(1, 16*v + 1):
        c_16 = (16*v + g - 1)//g
        err_f = sum(abs(float(am[g*t])) * n_int / (math.pi * t) for t in range(1, 9//g + 1)) if g <= 9 else 0.0
        lhs = 2128*(u+v)/(9*g) + 998*err_f
        c_req = max(c_16, math.ceil(lhs / slack))
        for c in range(1, c_req):
            if math.gcd(g, c) != 1 or len({g*u, g*v, c}) < 3: continue
            T = tuple(sorted([g*u, g*v, c]))
            if T in seen: continue
            seen.add(T)
            s = sum((900 + w2(T[i], T[j])) * p_pair(T[i], T[j]) for i in range(3) for j in range(i+1,3))
            if s > 400:
                L = 1
                for x in T: L = L * x // math.gcd(L, x)
                D0 = 3 * L
                q_hits = 0
                for j in range(D0):
                    ok = True
                    for x in T:
                        r = ((2*j+1)*x) % (2*D0)
                        if not (2*D0 < 3*r < 4*D0):
                            ok = False; break
                    if ok: q_hits += 1
                C3 = 1200 + w2(T[0],T[1]) + w2(T[0],T[2]) + w2(T[1],T[2]) - w3(T[0],T[1],T[2])
                lhs_exact = s * D0 - C3 * q_hits
                assert lhs_exact <= 400 * D0, f"FAIL exact at {T}: {lhs_exact} > {400*D0}"
                need_q.append((T, D0, q_hits, float(s - 400)))
min_slack = min(400 - (float(sum((900+w2(T[i],T[j]))*p_pair(T[i],T[j]) for i in range(3) for j in range(i+1,3))) - (1200+w2(T[0],T[1])+w2(T[0],T[2])+w2(T[1],T[2])-w3(*T))*q_hits/D0) for T, D0, q_hits, _ in need_q)
print(f"ALL {len(need_q)} finite triples verified EXACTLY <= 400*D0! Min slack ratio: {min_slack:.6f}")
