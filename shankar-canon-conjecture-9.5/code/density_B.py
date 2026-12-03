import numpy as np
from math import comb
from scipy.integrate import quad
def B(k): return 1 if k==0 else comb(3*k,k)-2*comb(3*k,k-1)+(comb(3*k,k-2) if k>=2 else 0)
def X(p): return np.sin(3*p)**3/(np.sin(p)*np.sin(2*p)**2)
def Tc(p): return np.sin(3*p)/np.sin(2*p)*np.exp(1j*p)
def Bv(T): return T*(T-2)**2/(3-2*T)
def tv(T): return T
# density candidates: f(x) = s * Im(F(T))/(pi x) ; determine sign via normalization
for name,F in [("t",tv),("B",Bv)]:
    # integrate over x by changing variables to phi in (0,pi/3); dx/dphi numeric
    def integrand(p,k):
        h=1e-7; dx=(X(p+h)-X(p-h))/(2*h)
        x=X(p); f=np.imag(F(Tc(p)))/(np.pi*x)
        return x**k*f*abs(dx)
    m=[quad(integrand,1e-9,np.pi/3-1e-9,args=(k,),limit=400)[0] for k in range(6)]
    print(name,np.round(m,6))
print([B(k) for k in range(6)])
ps=np.linspace(1e-4,np.pi/3-1e-4,200001)
im=np.imag(Bv(Tc(ps)))
print("Im B sign range:",im.min(),im.max(), "min at phi",ps[im.argmin()])
