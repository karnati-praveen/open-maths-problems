import sys
from fractions import Fraction as F
from math import lcm
sys.argv=[sys.argv[0]]
exec(open('hpow.py').read().split("for s in sys.argv")[0])
lam=F(5,2); k=28
m=moments(lam,2*k)
D=1
for x in m: D=lcm(D,x.denominator)
M=[[int(m[i+j]*D) for j in range(k+1)] for i in range(k+1)]
def bareiss(M):
    n=len(M); M=[r[:] for r in M]; prev=1; sign=1
    for i in range(n-1):
        if M[i][i]==0:
            for r in range(i+1,n):
                if M[r][i]: M[i],M[r]=M[r],M[i]; sign=-sign; break
            else: return 0
        for r in range(i+1,n):
            for c in range(i+1,n): M[r][c]=(M[r][c]*M[i][i]-M[r][i]*M[i][c])//prev
        prev=M[i][i]
    return sign*M[-1][-1]
d=F(bareiss(M), D**(k+1))
print("Delta_28(H^{5/2}) =", float(d), " sign:", (d>0)-(d<0))
print("Delta_27 sign:", (lambda x:(x>0)-(x<0))(F(bareiss([r[:28] for r in M[:28]]), D**28)))
open('delta28_lam5over2.txt','w').write(str(d)+"\n")
print("numerator digits", len(str(abs(d.numerator))), "denominator", d.denominator)
