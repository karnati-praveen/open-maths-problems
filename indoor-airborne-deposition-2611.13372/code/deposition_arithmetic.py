"""Size of surface deposition in VIRIS-3D-L (arXiv:2611.13372v3), courtroom setting.

For a Robin condition D dC/dn = -v_w F C on all walls, integrating over the room gives a
total surface loss rate of v_w F * (integral of C over the walls). When the wall concentration
is close to the room average, this equals a volume-averaged first-order rate
    gamma_eff = v_w F * S / V = D * (v_w F / D) * S / V,
which can be compared directly with the global rate gamma it replaces.
All inputs are taken from the paper (Table 1, Sec. 2.1, Eq. for v_w F / D, Appendix A.1)."""
import math

Lx, Ly, Lz = 8.9, 5.6, 3.0              # courtroom dimensions (m)
V = Lx * Ly * Lz                        # 149.52 m^3
S = 2 * (Lx * Ly + Lx * Lz + Ly * Lz)   # 186.68 m^2
lam = 6.4e-5                            # air change rate, courtroom (1/s)
beta = 1.7e-4                           # virus deactivation rate (1/s)
gamma = 1.1e-4                          # surface deposition rate used by VIRIS / VIRIS-3D (1/s)
v_w = 7.6e-4                            # deposition velocity (m/s)
k_paper = 1.1e-4                        # v_w F / D used by VIRIS-3D-L (1/m)

D = 0.8 * lam * V ** (2 / 3)
vwF = k_paper * D
gamma_eff = vwF * S / V
print(f"V = {V:.2f} m^3, S = {S:.2f} m^2, S/V = {S / V:.6f} 1/m")
print(f"D = 0.8 lambda V^(2/3) = {D:.4e} m^2/s")
print(f"v_w F = {vwF:.4e} m/s, so F = {vwF / v_w:.4e}")
print(f"gamma_eff = v_w F S / V = {gamma_eff:.4e} 1/s  vs  gamma = {gamma:.1e} 1/s  (ratio {gamma / gamma_eff:.1f})")
print(f"deposition time scale 1/gamma_eff = {1 / gamma_eff / 86400:.1f} days  vs  1/gamma = {1 / gamma / 3600:.2f} h")

k_v = beta + lam + gamma
k_l = beta + lam + gamma_eff
print(f"total removal: VIRIS(-3D) {k_v:.3e} 1/s, VIRIS-3D-L {k_l:.3e} 1/s; steady-state ratio {k_v / k_l:.4f}")
T = 3 * 3600
r3 = (1 - math.exp(-k_l * T)) / (1 - math.exp(-k_v * T)) * k_v / k_l
print(f"well-mixed concentration ratio at t = 3 h: {r3:.4f}")

k_match = gamma * V / (D * S)
print(f"v_w F / D needed for gamma_eff = gamma: {k_match:.5f} 1/m (F = {k_match * D / v_w:.4f})")
print(f"v_w F / D with F = 1 and the table v_w: {v_w / D:.5f} 1/m")
print(f"note: paper value 1.1e-4 1/m equals gamma = 1.1e-4 1/s numerically")
