import numpy as np
from scipy.integrate import solve_ivp
import sympy as sp

# Model (HumanE)-(MosE)
def make_rhs(beta_hm, beta_mh, p, gamma_a, gamma_s, mu_m, Lambda_m, q, N_h):
    def rhs(t, y):
        S_h, I_ha, I_hs, R_h, S_m, I_m = y
        inf_h = beta_hm * (I_m / N_h) * S_h
        inf_m = beta_mh * ((1.0 - q) * I_ha / N_h) * S_m
        dSh = -inf_h
        dIha = (1.0 - p) * inf_h - gamma_a * I_ha
        dIhs = p * inf_h - gamma_s * I_hs
        dRh = gamma_a * I_ha + gamma_s * I_hs
        dSm = Lambda_m - inf_m - mu_m * S_m
        dIm = inf_m - mu_m * I_m
        return [dSh, dIha, dIhs, dRh, dSm, dIm]
    return rhs

def solve_model(y0, params, t_span=(0.0, 100.0), rtol=1e-11, atol=1e-13):
    N_h = sum(y0[:4])
    rhs = make_rhs(**params, N_h=N_h)
    t_eval = np.linspace(t_span[0], t_span[1], 10001)
    sol = solve_ivp(rhs, t_span, y0, t_eval=t_eval, method='DOP853', rtol=rtol, atol=atol)
    # Also find exact peak using dense output
    sol_dense = solve_ivp(rhs, t_span, y0, method='DOP853', rtol=rtol, atol=atol, dense_output=True)
    I_h = sol.y[1] + sol.y[2]
    idx_max = int(np.argmax(I_h))
    t_lo = sol.t[max(0, idx_max - 2)]
    t_hi = sol.t[min(len(sol.t) - 1, idx_max + 2)]
    # Golden section / fine grid for peak
    t_fine = np.linspace(t_lo, t_hi, 10001)
    y_fine = sol_dense.sol(t_fine)
    I_h_fine = y_fine[1] + y_fine[2]
    idx_fine = int(np.argmax(I_h_fine))
    t_peak = t_fine[idx_fine]
    I_peak = I_h_fine[idx_fine]
    return sol, sol_dense, t_peak, I_peak

# Parameters (para3) and initial conditions (ini3)
ini3 = [995.0, 5.0, 0.0, 0.0, 480.0, 20.0]
para3 = dict(
    beta_hm=0.7,
    beta_mh=0.5,
    p=0.7,
    gamma_a=1.0/10.0,
    gamma_s=1.0/7.0,
    mu_m=1.0/10.0,
    Lambda_m=50.0,
    q=0.0,
)

def calc_R0(params, N_h=1000.0):
    N_m = params['Lambda_m'] / params['mu_m']
    val = params['beta_hm'] * params['beta_mh'] * (1.0 - params['q']) * (1.0 - params['p']) * N_m / (params['gamma_a'] * params['mu_m'] * N_h)
    return np.sqrt(val), val

print("=== CLAIM 1: Symbolic equilibria check ===")
Sh, Iha, Ihs, Rh, Sm, Im = sp.symbols('S_h I_ha I_hs R_h S_m I_m', nonnegative=True)
bhm, bmh, p_s, ga, gs, mum, Lm, q_s, Nh = sp.symbols('beta_hm beta_mh p gamma_a gamma_s mu_m Lambda_m q N_h', positive=True)
eqs = [
    -bhm * Im / Nh * Sh,
    (1 - p_s) * bhm * Im / Nh * Sh - ga * Iha,
    p_s * bhm * Im / Nh * Sh - gs * Ihs,
    ga * Iha + gs * Ihs,
    Lm - bmh * (1 - q_s) * Iha / Nh * Sm - mum * Sm,
    bmh * (1 - q_s) * Iha / Nh * Sm - mum * Im,
]
sols = sp.solve(eqs, [Sh, Iha, Ihs, Rh, Sm, Im], dict=True)
print("Symbolic equilibria:", sols)

print("\n=== CLAIM 2: Strong vector control (Lambda_m = 5, q = 0) ===")
p_vc = dict(para3, Lambda_m=5.0, q=0.0)
sol_vc, dense_vc, tp_vc, Ip_vc = solve_model(ini3, p_vc)
y_1769 = dense_vc.sol(17.69)
Nm_1769 = y_1769[4] + y_1769[5]
cum_inf_1769 = 1000.0 - y_1769[0]
Iha_1769, Ihs_1769, Rh_1769 = y_1769[1], y_1769[2], y_1769[3]
print(f"Peak I_ha+I_hs: {Ip_vc:.6f} at t_p = {tp_vc:.6f}")
print(f"At t=17.69: I_ha+I_hs = {Iha_1769+Ihs_1769:.6f}, N_m = {Nm_1769:.6f}, R_h = {Rh_1769:.6f}, N_h - S_h = {cum_inf_1769:.6f}")
R0_vc, R0sq_vc = calc_R0(p_vc)
print(f"R0 for Lambda_m=5, q=0: R0 = {R0_vc:.6f} (R0^2 = {R0sq_vc:.6f})")

# Baseline no control (Lambda_m = 50, q = 0)
sol_base, dense_base, tp_base, Ip_base = solve_model(ini3, para3)
y_base_100 = dense_base.sol(100.0)
print(f"\nBaseline (Lambda_m=50, q=0): Peak I_ha+I_hs = {Ip_base:.6f} at t_p = {tp_base:.6f}")
print(f"At t=100: R_h(100) = {y_base_100[3]:.6f}, N_h - S_h(100) = {1000.0 - y_base_100[0]:.6f}, I_h(100) = {y_base_100[1]+y_base_100[2]:.6f}")

print("\n=== CLAIM 3 & 4: Varying q with Lambda_m = 50 ===")
for q_val in [0.0, 0.4, 0.5, 0.9]:
    p_q = dict(para3, q=q_val)
    R0_val, R0sq_val = calc_R0(p_q)
    sol_q, dense_q, tp_q, Ip_q = solve_model(ini3, p_q)
    y_100 = dense_q.sol(100.0)
    print(f"q = {q_val}: R0 = {R0_val:.6f} (R0^2 = {R0sq_val:.6f}), t_p = {tp_q:.6f}, I_p = {Ip_q:.6f}, R_h(100) = {y_100[3]:.6f}, N_h - S_h(100) = {1000.0 - y_100[0]:.6f}")
