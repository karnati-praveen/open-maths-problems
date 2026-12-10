"""Claude's independent check of arXiv:2610.08856v2 Sec. 3.1 and 4.1 (model HumanE-MosE as printed)."""
import numpy as np, sympy as sp
from scipy.integrate import solve_ivp
bhm,bmh,p,ga,gs,mu,Nh=0.7,0.5,0.7,0.1,1/7,0.1,1000.0
def rhs(t,y,L,q):
    Sh,Ia,Is,Rh,Sm,Im=y
    lam=bhm*Im/Nh*Sh; inf_m=bmh*(1-q)*Ia/Nh*Sm
    return [-lam,(1-p)*lam-ga*Ia,p*lam-gs*Is,ga*Ia+gs*Is,L-inf_m-mu*Sm,inf_m-mu*Im]
y0=[995,5,0,0,480,20]
def rk4(L,q,T=100,h=1e-3):
    y=np.array(y0,float); t=0; best=(0,0); out={}
    n=int(round(T/h))
    for k in range(n):
        f=lambda yy:np.array(rhs(0,yy,L,q))
        k1=f(y);k2=f(y+h/2*k1);k3=f(y+h/2*k2);k4=f(y+h*k3); y=y+h/6*(k1+2*k2+2*k3+k4); t=(k+1)*h
        I=y[1]+y[2]
        if I>best[0]: best=(I,t)
        if abs(t-17.69)<h/2: out['Nm1769']=y[4]+y[5]; out['cum1769']=Nh-y[0]
    out['peak']=best; out['Rh100']=y[3]; out['inf100']=Nh-y[0]; return out
def scipy_run(L,q):
    s=solve_ivp(rhs,(0,100),y0,args=(L,q),method='DOP853',rtol=1e-12,atol=1e-12,dense_output=True)
    ts=np.linspace(0,100,1000001); Y=s.sol(ts); I=Y[1]+Y[2]; i=I.argmax()
    return dict(peak=(I[i],ts[i]),Nm1769=float(sum(s.sol(17.69)[4:6])),Rh100=Y[3,-1],inf100=Nh-Y[0,-1])
R0=lambda q:np.sqrt(bhm*bmh*(1-q)*(1-p)*(50/mu)/(ga*mu*Nh))
for L,q,claim in [(5,0,'peak ~366 on day 17.69; Nm ~127'),(50,0,'R0 2.29, tp 25.4, Ip 227.2, final 986.8'),(50,0.4,'R0 1.62, tp 34.5, Ip 152.0, final 935.7'),(50,0.9,'R0 0.72, tp 9.8, Ip 49.1, final 240.6')]:
    a=rk4(L,q); b=scipy_run(L,q)
    print(f'L={L} q={q}  paper: {claim}')
    print(f'   R0(formula, Lambda=50 carrying capacity)={R0(q):.4f}')
    print(f'   RK4 h=1e-3 : peak I={a["peak"][0]:.3f} at t={a["peak"][1]:.3f}; R_h(100)={a["Rh100"]:.2f}; N_h-S_h(100)={a["inf100"]:.2f}' + (f'; N_m(17.69)={a["Nm1769"]:.2f}; cum(17.69)={a["cum1769"]:.2f}' if 'Nm1769' in a else ''))
    print(f'   DOP853 1e-12: peak I={b["peak"][0]:.3f} at t={b["peak"][1]:.3f}; R_h(100)={b["Rh100"]:.2f}; N_h-S_h(100)={b["inf100"]:.2f}; N_m(17.69)={b["Nm1769"]:.2f}')
# Equilibria of the model as printed
Sh,Ia,Is,Rh,Sm,Im,L,q_=sp.symbols('S_h I_ha I_hs R_h S_m I_m Lambda_m q',nonnegative=True)
B,Bm,P,GA,GS,MU,N=sp.symbols('beta_hm beta_mh p gamma_a gamma_s mu_m N_h',positive=True)
lam=B*Im/N*Sh; im=Bm*(1-q_)*Ia/N*Sm
eqs=[-lam,(1-P)*lam-GA*Ia,P*lam-GS*Is,GA*Ia+GS*Is,L-im-MU*Sm,im-MU*Im]
print('equilibria (generic symbols):',sp.solve(eqs,[Sh,Ia,Is,Rh,Sm,Im],dict=True))
