# Independent Referee Report: arXiv:2610.08856v2

**Paper:** arXiv:2610.08856v2, LaTeX source `SCM-2025-0767-R-arXiv.tex` (line numbers below refer to this file)  
**Verification code:**
- [`code/referee_check.py`](code/referee_check.py)
- [`code/check_comparison.py`](code/check_comparison.py)

---

## Claim 1: No endemic equilibrium exists for any $R_0$

- **Verdict:** **CONFIRMED**
- **Paper statement (Sec. 3.1, line 248):** *"When $R_0 > 1$, there is a unique stable endemic equilibrium, meaning the disease will become endemic over time."*
- **Check:** Model (`HumanE`)–(`MosE`) (lines 108–125) has no human birth or death terms ($N_h = S_h + I_{ha} + I_{hs} + R_h$ is constant, as stated on line 107). Setting all derivatives to zero (verified symbolically with `sympy.solve`):
  - $dR_h/dt = \gamma_a I_{ha} + \gamma_s I_{hs} = 0$ with $\gamma_a, \gamma_s > 0$ and non-negative compartments forces $I_{ha} = I_{hs} = 0$.
  - $dI_m/dt = -\mu_m I_m = 0$ with $\mu_m > 0$ forces $I_m = 0$.
  - $dS_m/dt = \Lambda_m - \mu_m S_m = 0$ forces $S_m = \Lambda_m / \mu_m$.
  - $dS_h/dt = 0$ is then satisfied for any $S_h \in [0, N_h]$ with $R_h = N_h - S_h$.
  Thus, the only equilibria form a one-dimensional continuum of disease-free states $(S_h^*, 0, 0, N_h - S_h^*, \Lambda_m/\mu_m, 0)$, and **no endemic equilibrium exists for any $R_0$**. (Similarly, when $R_0 < 1$ and infections are initially present, trajectories converge to a state with $R_h(\infty) > 0$, not back to $E_0 = (N_h, 0, 0, 0, \Lambda_m/\mu_m, 0)$.)
- **Impact on conclusions / policy message:** **Minor on core policy, moderate on mathematical/qualitative interpretation.** The paper's main policy conclusions (that asymptomatic screening $q$ is needed alongside vector control, that peak time $t_p(q)$ is non-monotonic, and that mosquito rebound can trigger a second wave) are transient-dynamics results and do not rely on an endemic equilibrium. However, the claim that *"the disease will become endemic over time"* when $R_0 > 1$ is qualitatively false for this closed-population model: even for $R_0 > 1$, the epidemic burns through susceptibles and dies out ($I_{ha}, I_{hs}, I_m \to 0$, e.g., $I_h(100) = 1.08$ for $q=0, R_0=2.29$).

---

## Claim 2: Strong vector control ($\Lambda_m = 5, q = 0$) peak is $96.22$ on day $17.52$, not $\approx 366$ on day $17.69$

- **Verdict:** **CONFIRMED (with a caveat on the pointwise comparison argument)**
- **Paper statement (Sec. 4.1, line 295):** Under (`ini3`) and (`para3`) with $\Lambda_m = 5$ and $q = 0$, *"the total number of infected individuals, $I_{ha}+I_{hs}$, reaches a peak of approximately $366$ on day $17.69$. Meanwhile, the total mosquito population decreases from its initial value of $500$ to approximately $127$..."*
- **Numbers checked (`DOP853`, `rtol=1e-11, atol=1e-13`):**
  - Peak of $I_{ha} + I_{hs}$ for $\Lambda_m = 5, q = 0$: **$96.2158$** at **$t_p = 17.5207$** days.
  - At $t = 17.69$: $I_{ha} + I_{hs} = 96.2093$, $N_m(17.69) = 126.7265 \approx 127$, $R_h(17.69) = 153.1833$, and cumulative infections $N_h - S_h(17.69) = 249.3926 \approx 249.4$.
  - No-control baseline ($\Lambda_m = 50, q = 0$): peak $I_{ha} + I_{hs} = 227.1930$ at $t_p = 25.4214$ days.
  - Note also that $R_0 = 0.7246 < 1$ when $\Lambda_m = 5, q = 0$.
- **Check of the comparison argument:**
  - As a **pointwise** statement ($I_h(t; \Lambda_m=5) \le I_h(t; \Lambda_m=50)$ for all $t \ge 0$), the comparison argument is **FALSE**: a naive Kamke–Müller comparison fails because higher $I_m$ depletes $S_h$ faster, and numerically $I_h(t; \Lambda_m=5)$ actually exceeds $I_h(t; \Lambda_m=50)$ in the epidemic tail (e.g., at $t = 87.94$, $I_h(87.94; \Lambda_m=5) = 4.5407 > 2.7881 = I_h(87.94; \Lambda_m=50)$).
  - However, **$366$ on day $17.69$ is still mathematically impossible** under the stated model and parameters: even ignoring recovery, total cumulative infections by day $17.69$ are only $N_h - S_h(17.69) = 249.39 < 366$ (and $I_{ha} + I_{hs} \le N_h - S_h$). Moreover, the $\Lambda_m=5$ peak ($96.22$) is less than half the $\Lambda_m=50$ peak ($227.19$).
- **Impact on conclusions / policy message:** **Substantive for the quantitative argument, though qualitative direction survives.** The paper uses the $\approx 366$ figure to argue that *"despite the substantial decline in the mosquito population, the epidemic continues to develop."* In reality, with $R_0 = 0.725 < 1$, strong vector control ($\Lambda_m = 5$) cuts the peak from $227.2$ to $96.2$ (still a substantial transient wave driven by initial $I_m(0)=20, I_{ha}(0)=5$, so the qualitative point that transient transmission occurs before mosquito die-off still holds, albeit much more weakly than $366$ implies—especially since $366$ would falsely suggest a peak *higher* than no control!).

---

## Claim 3: At $q = 0.4$, $R_0 = \sqrt{3.15} = 1.7748$ and $t_p = 31.51$, not $R_0 = 1.62$ and $t_p = 34.5$

- **Verdict:** **CONFIRMED**
- **Paper statement (Sec. 4.1, line 309):** *"For $q=0.4$, we still have $R_0=1.62>1$, but the peak time is delayed to $t_p=34.5$ days, the peak value decreases to $I_{h,p}=152.0$, and the final size is reduced to $935.7$."*
- **Numbers checked:**
  - Using eq. (`R0`) (line 499) with $N_m = \Lambda_m/\mu_m = 500, N_h = 1000$:
    - At $q = 0.4$: $R_0 = \sqrt{3.15} = \mathbf{1.774824} \approx 1.77$ (not $1.62$).
    - At $q = 0.5$: $R_0 = \sqrt{2.625} = \mathbf{1.620185} \approx 1.62$ (consistent with Figure 2's caption [editor's note: Figure 3 in the compiled paper], line 316, which mentions $q = 0, 0.5, 0.9$).
  - ODE integration at $q = 0.4$:
    - $t_p = \mathbf{31.5080}$ days (not $34.5$ days; note $q = 0.5$ gives $t_p = 33.3732$ days, so neither $q=0.4$ nor $q=0.5$ gives $34.5$).
    - $I_{h,p} = \mathbf{152.0120} \approx 152.0$ (matches).
    - $N_h - S_h(100) = \mathbf{935.7198} \approx 935.7$ (matches; whereas $R_h(100) = 929.6504$).
- **Impact on conclusions / policy message:** **None.** Both $R_0 = 1.77 > 1$ and $t_p = 31.51 > 25.42$ days still show $R_0 > 1$ and a delayed, lowered peak compared to $q=0$.

---

## Claim 4: Final size discrepancies at $q = 0.9$ ($236.3$ vs $240.6$) and $q = 0$ ($R_h(100) = 985.7$ vs $N_h - S_h(100) = 986.8$)

- **Verdict:** **CONFIRMED**
- **Paper statement (Sec. 4.1, line 309):** Defines final size as $R_h(100) = 986.8$ when $q=0$, and reports $935.7$ for $q=0.4$ and $240.6$ for $q=0.9$.
- **Numbers checked:**
  - $q = 0$: $R_h(100) = \mathbf{985.6870} \approx 985.7$, while $N_h - S_h(100) = \mathbf{986.7708} \approx 986.8$.
  - $q = 0.4$: $R_h(100) = \mathbf{929.6504} \approx 929.7$, while $N_h - S_h(100) = \mathbf{935.7198} \approx 935.7$.
  - $q = 0.9$: $R_h(100) = \mathbf{234.1908} \approx 234.2$, while $N_h - S_h(100) = \mathbf{236.3143} \approx 236.3$. (For reference, $N_h - S_h(150) = 240.5863 \approx 240.6$ and the asymptotic limit at $t=500$ is $241.3890$, so $240.6$ corresponds to $t \approx 150$ rather than $t = 100$.)
- **Impact on conclusions / policy message:** **None.** The slight numerical differences ($\sim 0.1\%$–$1.8\%$) and the $R_h(100)$ vs $N_h - S_h(100)$ definitional mismatch do not alter any qualitative or policy conclusion.
