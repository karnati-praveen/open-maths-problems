import sys
from fractions import Fraction as F
from math import lcm, gcd
sys.argv=[sys.argv[0]]
exec(open('hpow.py').read().split("for s in sys.argv")[0])
lam=F(5,2); k=28
m=moments(lam,2*k)
# solve H_{27} a = -h, where h_i = m[i+28]; p(x)=x^28 + sum a_i x^i
n=k
A=[[m[i+j] for j in range(n)]+[-m[i+k]] for i in range(n)]
for i in range(n):                         # Gauss-Jordan, exact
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
val=sum(c[i]*c[j]*m[i+j] for i in range(k+1) for j in range(k+1))
print("deg p =",k,"; <H^{5/2}, p^2> sign:",(val>0)-(val<0),"; log10|val| ~",len(str(abs(val.numerator)))-len(str(val.denominator)))
open('p_cert_lam5over2.txt','w').write("# integer coefficients c_0..c_28 of p(x)=sum c_i x^i\n"+"\n".join(map(str,c))+"\n")
print("max coefficient digits:",max(len(str(abs(x))) for x in c))
