"""Generate a Lean certificate file for <H^lam, p^2> < 0."""
import sys
from fractions import Fraction as F
from math import lcm, gcd
lam_s, k = sys.argv[1], int(sys.argv[2]); out = sys.argv[3]
sys.argv=[sys.argv[0]]
exec(open('hpow.py').read().split("for s in sys.argv")[0])
lam=F(lam_s); m=moments(lam,2*k)
n=k
A=[[m[i+j] for j in range(n)]+[-m[i+k]] for i in range(n)]
for i in range(n):
    piv=A[i][i]; A[i]=[x/piv for x in A[i]]
    for r in range(n):
        if r!=i and A[r][i]:
            f=A[r][i]; A[r]=[a-f*b for a,b in zip(A[r],A[i])]
a=[A[i][n] for i in range(n)]+[F(1)]
D=1
for x in a: D=lcm(D,x.denominator)
c=[int(x*D) for x in a]; g=0
for x in c: g=gcd(g,x)
c=[x//g for x in c]
assert sum(c[i]*c[j]*m[i+j] for i in range(k+1) for j in range(k+1)) < 0
N=2*k
L=f'''import Mathlib

/-! Certificate: the real Cauchy power H^λ of the Hermite functional, λ = {lam_s},
is not a positive functional (Chammam, arXiv:2611.33244v1, §2 and §7).

Moments of H: (H)_(2j) = (1/2)_j, odd moments 0.  Its generating series is G.
The moments F of H^λ are the coefficients of G^λ.  With F 0 = 1 they are
determined by the coefficient form of the formal ODE  G·F' = λ·G'·F.
We list F explicitly, then check in the kernel:
  (1) F 0 = 1 and the ODE coefficient identities for n < {N};
  (2) Σ c_i c_j F(i+j) < 0 for an explicit integer polynomial p = Σ c_i x^i.
(2) says ⟨H^λ, p²⟩ < 0 with p² ≥ 0, so H^λ is not positive. -/

def lam : ℚ := {lam.numerator}/{lam.denominator}

/-- moments of the Hermite functional: (1/2)_j at 2j, 0 at odd indices -/
def Gc : ℕ → ℚ
  | 0 => 1
  | 1 => 0
  | (n+2) => Gc n * ((n+1 : ℚ)/2)

/-- the claimed moments F_0..F_N of H^λ, as literals; certified by `F_zero` and
`ode_holds` below, which determine them uniquely (coefficient of F_(n+1) in
identity n is n+1 ≠ 0) -/
def Mlist : List ℚ := [{", ".join("(%d : ℚ)/%d" % (x.numerator, x.denominator) for x in m[:N+1])}]

def F (i : ℕ) : ℚ := Mlist.getD i 0

/-- coefficient of t^n in G·F' − λ·G'·F -/
def odeCoeff (n : ℕ) : ℚ :=
  (List.range (n+1)).foldl (fun acc j =>
    acc + Gc j * ((n-j+1 : ℕ) : ℚ) * F (n-j+1)
        - lam * ((j+1 : ℕ) : ℚ) * Gc (j+1) * F (n-j)) 0

def c : List ℤ := {c}

def quad : ℚ :=
  (List.range {k+1}).foldl (fun acc i =>
    (List.range {k+1}).foldl (fun acc2 j =>
      acc2 + (c.getD i 0 : ℚ) * (c.getD j 0 : ℚ) * F (i+j)) acc) 0

theorem F_zero : F 0 = 1 := by decide +kernel

theorem ode_holds : ∀ n ∈ List.range {N}, odeCoeff n = 0 := by decide +kernel

theorem not_positive_certificate : quad < 0 := by decide +kernel

#print axioms ode_holds
#print axioms not_positive_certificate
'''
open(out,'w',encoding='utf8',newline='\n').write(L)
print("wrote",out,"k=",k)
