from math import comb
def C(n,k): return comb(n,k) if 0<=k<=n else 0
def Q(k):
    if k==0: return 1
    s=comb(2*k,k)//(k+1)
    for b in range(1,k):
        for c in range(0,b+1):
            H=C(2*k-b-c,k-b)-C(2*k-b-c,k-b-1)
            inner=sum((C(r+b-1,b-1)-C(r+b-1,b-2))*C(k-1-r+c,c) for r in range(b,k))
            s+=H*inner
    return s
q=[Q(k) for k in range(70)]
print(q[:8])
# brute-force check small k from definition: lattice words on {1,2,3}, k each, avoiding 321
from itertools import combinations
def brute(k):
    cnt=0
    def rec(w,a,b,c):
        nonlocal cnt
        if a==b==c==k:
            n=len(w)
            # 321 avoidance as subsequence: exists i<j<l with w_i=3,w_j=2,w_l=1
            seen3=False; seen32=False
            for x in w:
                if x==3: seen3=True
                elif x==2 and seen3: seen32=True
                elif x==1 and seen32: return
            cnt+=1; return
        if a<k: rec(w+[1],a+1,b,c)
        if b<a: rec(w+[2],a,b+1,c)
        if c<b: rec(w+[3],a,b,c+1)
    rec([],0,0,0); return cnt
print([brute(k) for k in range(6)])
def det(M):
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
for n in range(1,34):
    for s in (0,1):
        d=det([[q[i+j+s] for j in range(n)] for i in range(n)])
        if d<=0: print("Q Hankel nonpositive: n=",n,"shift",s,"det sign",(d>0)-(d<0)); break
    else: continue
    break
else: print("Q Hankel all positive to n=33")

from functools import lru_cache
def Qdp(k):
    @lru_cache(None)
    def f(a,b,c,s3,s32):
        if a==b==c==k: return 1
        t=0
        if a<k and not s32: t+=f(a+1,b,c,s3,s32)
        if b<a: t+=f(a,b+1,c,s3,s32 or s3)
        if c<b: t+=f(a,b,c+1,True,s32)
        return t
    return f(0,0,0,False,False)
dp=[Qdp(k) for k in range(30)]
print("DP == multisum for k<30:", dp==q[:30])
n=12; print("shifted 12x12 det:", det([[dp[i+j+1] for j in range(n)] for i in range(n)]))
