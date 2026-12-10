import numpy as np
from scipy.integrate import solve_ivp

def make_rhs(beta_hm, beta_mh, p, gamma_a, gamma_s, mu_m, Lambda_m, q, N_h):
    def rhs(t, y):
        S_h, I_ha, I_hs, R_h, S_m, I_m = y
        inf_h = beta_hm * (I_m / N_h) * S_h
        inf_m = beta_mh * ((1.0 - q) * I_ha / N_h) * S_m
        return [
            -inf_h,
            (1.0 - p) * inf_h - gamma_a * I_ha,
            p * inf_h - gamma_s * I_hs,
            gamma_a * I_ha + gamma_s * I_hs,
            Lambda_m - inf_m - mu_m * S_m,
            inf_m - mu_m * I_m,
        ]
    return rhs

ini3 = [995.0, 5.0, 0.0, 0.0, 480.0, 20.0]
para3 = dict(beta_hm=0.7, beta_mh=0.5, p=0.7, gamma_a=0.1, gamma_s=1.0/7.0, mu_m=0.1, Lambda_m=50.0, q=0.0)

t_eval = np.linspace(0, 100, 10001)
sol5 = solve_ivp(make_rhs(**dict(para3, Lambda_m=5.0), N_h=1000.0), (0, 100), ini3, t_eval=t_eval, method='DOP853', rtol=1e-11, atol=1e-13)
sol50 = solve_ivp(make_rhs(**para3, N_h=1000.0), (0, 100), ini3, t_eval=t_eval, method='DOP853', rtol=1e-11, atol=1e-13)

Ih5 = sol5.y[1] + sol5.y[2]
Ih50 = sol50.y[1] + sol50.y[2]
diff = Ih5 - Ih50
print("max(Ih(Lambda=5) - Ih(Lambda=50)) over [0, 100]:", np.max(diff), "at t =", t_eval[np.argmax(diff)])
print("min(Ih(Lambda=5) - Ih(Lambda=50)) over [0, 100]:", np.min(diff), "at t =", t_eval[np.argmin(diff)])
print("Does Ih(Lambda=5) ever exceed Ih(Lambda=50)?", np.any(diff > 1e-12))

# Check if N_m(t) = 127 gives t = 17.69
t_127 = -10.0 * np.log((127.0 - 50.0) / 450.0)
print(f"Time when N_m(t) = 127: t = {t_127:.6f}")
t_1267 = -10.0 * np.log((126.7 - 50.0) / 450.0)
print(f"Time when N_m(t) = 126.7: t = {t_1267:.6f}")

# Check Claim 4: what if q=0.9 final size 240.6 came from a larger t_end, e.g. t=200 or t=500?
sol9 = solve_ivp(make_rhs(**dict(para3, q=0.9), N_h=1000.0), (0, 500), ini3, method='DOP853', rtol=1e-11, atol=1e-13, dense_output=True)
for t_end in [100, 120, 150, 200, 500]:
    y_end = sol9.sol(t_end)
    print(f"q=0.9 at t={t_end}: R_h = {y_end[3]:.4f}, N_h - S_h = {1000.0 - y_end[0]:.4f}")

# Check Claim 4: what if q=0.9 had R0 = 0.72?
# Note R0(q=0.9) = 0.724569 -> rounds to 0.72!
# What about q=0? R0(q=0) = 2.291288 -> rounds to 2.29!
# What about q=0.4? R0(q=0.4) = 1.774824 -> paper says 1.62!
# And R0(q=0.5) = 1.620185 -> rounds to 1.62!
