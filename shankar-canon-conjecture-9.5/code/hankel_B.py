from fractions import Fraction
from math import comb
import sys
def B(k): return comb(3*k,k)-2*comb(3*k,k-1)+(comb(3*k,k-2) if k>=2 else 0) if k>=1 else 1
seq=[B(k) for k in range(130)]
print(seq[:10])
def det(M):
    # Bareiss exact integer determinant
    n=len(M); M=[r[:] for r in M]; prev=1; sign=1
    for i in range(n-1):
        if M[i][i]==0:
            for j in range(i+1,n):
                if M[j][i]!=0: M[i],M[j]=M[j],M[i]; sign=-sign; break
            else: return 0
        for j in range(i+1,n):
            for l in range(i+1,n):
                M[j][l]=(M[j][l]*M[i][i]-M[j][i]*M[i][l])//prev
        prev=M[i][i]
    return sign*M[n-1][n-1]
N=int(sys.argv[1])
bad=[]
for n in range(1,N+1):
    for s in (0,1):
        d=det([[seq[i+j+s] for j in range(n)] for i in range(n)])
        if d<=0: bad.append((n,s,d))
print("checked n<=",N,"nonpositive:",bad[:5])
