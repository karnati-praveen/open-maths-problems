# Numerical corrections to a chikungunya control model (arXiv:2610.08856)

**Status:** three statements in arXiv:2610.08856v2 do not follow from the model and parameters the paper prints:
- the claimed endemic equilibrium does not exist;
- the strong-vector-control peak is 96.2 on day 17.52, not "approximately 366 on day 17.69";
- at q = 0.4, R₀ = 1.77 and t_p = 31.5 days, not 1.62 and 34.5.

The 366 is impossible even as a bound: only 249.4 people have ever been infected by day 17.69. The paper's policy message does not depend on these numbers and is not overturned (see *Consequences*). Two independent integrators and a separate referee agree to all printed digits. No earlier public report was found (searched 2026-12-10).

## Source

B. Zheng, X. Chen, J. Xiao, K. Wang, J. Yu, H. Zhu, *Dynamical Insights into the Current Control Strategies for Chikungunya*, [arXiv:2610.08856v2](https://arxiv.org/abs/2610.08856v2). Quotes are from the LaTeX source of v2; the referee report cites its line numbers.

**Model (HumanE)–(MosE), as printed:**
- the closed human population is S_h, I_ha, I_hs, R_h, and N_h is constant;
- the mosquito population is S_m, I_m, with recruitment Λ_m and death rate μ_m;
- symptomatic people are isolated, so only unscreened asymptomatic people (fraction 1 − q) infect mosquitoes.

```
dS_h/dt  = −β_hm (I_m/N_h) S_h
dI_ha/dt = (1−p) β_hm (I_m/N_h) S_h − γ_a I_ha
dI_hs/dt =   p   β_hm (I_m/N_h) S_h − γ_s I_hs
dR_h/dt  = γ_a I_ha + γ_s I_hs
dS_m/dt  = Λ_m − β_mh (1−q) (I_ha/N_h) S_m − μ_m S_m
dI_m/dt  =       β_mh (1−q) (I_ha/N_h) S_m − μ_m I_m
```

with (ini3) S_h = 995, I_ha = 5, I_hs = 0, R_h = 0, S_m = 480, I_m = 20 and (para3) β_hm = 0.7, β_mh = 0.5, p = 0.7, γ_a = 1/10, γ_s = 1/7, μ_m = 1/10, Λ_m = 50. The paper's Eq. (R0) gives R₀ = √(β_hm β_mh (1−q)(1−p) N_m / (γ_a μ_m N_h)) with N_m = Λ_m/μ_m, so R₀² = 5.25 (1 − q) for these parameters.

**The claims checked:**

> When $R_0 > 1$, there is a unique stable endemic equilibrium, meaning the disease will become endemic over time. (Sec. 3.1)

> Under this scenario [Λ_m = 5], with $q=0$, the total number of infected individuals, $I_{ha}+I_{hs}$, reaches a peak of approximately $366$ on day $17.69$. Meanwhile, the total mosquito population decreases from its initial value of $500$ to approximately $127$, representing a reduction of about $74.6\%$ […]. These results indicate that, despite the substantial decline in the mosquito population, the epidemic continues to develop. (Sec. 4.1)

> For $q=0.4$, we still have $R_0=1.62>1$, but the peak time is delayed to $t_{p}=34.5$ days, the peak value decreases to $I_{h, p}=152.0$, and the final size is reduced to $935.7$. The case of $q=0.9$ leads to $R_0=0.72<1$. In this case, the peak time advances to $t_{p}=9.8$ days, with a peak value $I_{h, p}=49.1$, and the final size drastically reduces to $240.6$. (Sec. 4.1)

## Result

| Quantity | Paper | Model as printed |
|---|---|---|
| Endemic equilibrium for R₀ > 1 | "unique stable endemic equilibrium" | **none for any R₀** |
| Λ_m = 5, q = 0: peak of I_ha + I_hs | ≈ 366 on day 17.69 | **96.22 on day 17.52** |
| Λ_m = 5, q = 0: N_m(17.69) | ≈ 127 | 126.73 (agrees) |
| Λ_m = 5, q = 0: ever infected by day 17.69, N_h − S_h(17.69) | — | **249.39 < 366** |
| q = 0.4: R₀ | 1.62 | **1.7748** (= √3.15; 1.62 is R₀ at q = 0.5) |
| q = 0.4: t_p | 34.5 days | **31.51 days** (q = 0.5 gives 33.37) |
| q = 0.4: I_h,p and N_h − S_h(100) | 152.0, 935.7 | 152.01, 935.72 (agree) |
| q = 0.9: final size | 240.6 | **236.31** at day 100 (240.59 is the day-150 value) |
| q = 0: R₀, t_p, I_h,p | 2.29, 25.4, 227.2 | 2.2913, 25.42, 227.19 (agree) |
| q = 0: final size, "defined as R_h(100)" | 986.8 | R_h(100) = 985.69; N_h − S_h(100) = 986.77 |
| q = 0.9: R₀, t_p, I_h,p | 0.72, 9.8, 49.1 | 0.7246, 9.77, 49.07 (agree) |

**1. No endemic equilibrium.** Set every derivative to zero.
- dR_h/dt = γ_a I_ha + γ_s I_hs = 0 with non-negative compartments forces I_ha = I_hs = 0.
- dI_m/dt = −μ_m I_m = 0 then forces I_m = 0.
- dS_m/dt = 0 forces S_m = Λ_m/μ_m.

So the equilibria are exactly the disease-free continuum (S_h*, 0, 0, N_h − S_h*, Λ_m/μ_m, 0), for every R₀. `sympy.solve` returns the same set. The human population has no births, so the epidemic always burns out: at q = 0 (R₀ = 2.29), I_h(100) = 1.08. For the same reason, the statement in the same paragraph that E₀ is globally asymptotically stable when R₀ < 1 cannot hold as written. E₀ lies on a line of equilibria, and trajectories that start with infection end at some S_h* < N_h.

**2. The peak of 366 is impossible.** I_ha + I_hs ≤ N_h − S_h at all times, because both are part of the cumulative infections. With Λ_m = 5 and q = 0, N_h − S_h(17.69) = 249.39, so no solution of the printed model can have 366 infected on day 17.69. The actual peak is 96.22 on day 17.52. This is less than half the no-control peak of 227.19 on day 25.42. Here R₀ = 0.7246 < 1 (R₀² = 0.525). The mosquito numbers in the quote are right: N_m(t) = 50 + 450 e^(−t/10) gives 126.73 at t = 17.69.

The pointwise claim I_h(t; Λ_m = 5) ≤ I_h(t; Λ_m = 50) for all t is false, so the bound above uses cumulative infections instead. In the tail at t = 87.94, I_h is 4.54 with Λ_m = 5 and 2.79 with Λ_m = 50, because the no-control epidemic has already used up its susceptibles.

**3. q = 0.4.** R₀ follows directly from the paper's formula: √(5.25 × 0.6) = √3.15 = 1.7748. The quoted 1.62 equals R₀ at q = 0.5 (√2.625 = 1.6202), and q = 0.5 is the value plotted in the paper's Figure 3, together with q = 0 and 0.9. The peak time at q = 0.4 is 31.51 days, and at q = 0.5 it is 33.37 days, so neither gives 34.5. The quoted peak value and final size at q = 0.4 do match the model.

**4. Final sizes.**
- The paper defines the final size as R_h(100). At q = 0 that is 985.69, while the quoted 986.8 equals N_h − S_h(100) = 986.77. The q = 0.4 value 935.7 also equals N_h − S_h(100); R_h(100) is 929.65.
- At q = 0.9, N_h − S_h(100) = 236.31. The quoted 240.6 equals N_h − S_h(150) = 240.59, and the limit is 241.39.

These are small and do not change any conclusion.

## Consequences for the paper's conclusions

- **The qualitative statement about long-term dynamics is wrong for this model.** R₀ > 1 gives a single epidemic wave that burns out, not an endemic state. An endemic equilibrium would need human demography (births and deaths) or waning immunity. The paper's later results on a second wave come from mosquito rebound, which is a separate mechanism, and are not affected.
- **The case for strong vector control alone is weaker than stated.** The paper uses "366 on day 17.69" to argue that "despite the substantial decline in the mosquito population, the epidemic continues to develop". In the model as printed, cutting Λ_m tenfold cuts the peak by 58% (227.2 → 96.2) and gives R₀ < 1. A transient wave from the initial infected mosquitoes does still occur, so the weaker qualitative point survives. The figure of 366 would wrongly suggest a peak higher than with no control at all.
- **Not affected:**
  - the q = 0 and q = 0.9 values of R₀, t_p and I_h,p;
  - I_h,p = 152.0 and 935.7 at q = 0.4;
  - the non-monotone effect of q on peak time;
  - the second-wave analysis;
  - the singular-perturbation approximations, which were not re-derived here.

## Verification

1. **Two integrators.** [`code/check_claude.py`](code/check_claude.py), written by Claude, uses:
   - fixed-step RK4 with h = 10⁻³;
   - SciPy DOP853 at rtol = atol = 10⁻¹²;
   - a symbolic solve for the equilibria.

   The two integrators agree to every printed digit.
2. **Independent referee.** A separate agent instance wrote [`code/referee_check.py`](code/referee_check.py) and [`code/check_comparison.py`](code/check_comparison.py) from the paper alone, using DOP853 at rtol = 10⁻¹¹, atol = 10⁻¹³ and a dense-output peak search. Its report, [`referee_report.md`](referee_report.md), confirms all four claims. It also found the flaw in the pointwise comparison argument that an earlier draft relied on, and pointed to the cumulative bound used above.
3. **Line-by-line review** of the model, parameters and quotes against the LaTeX source of v2.

To reproduce (Python 3 with numpy, scipy, sympy):
```
python code/check_claude.py
python code/referee_check.py
python code/check_comparison.py
```
No code from the paper was run. The paper does not link to any code.

## Prior work

The checks on 2026-12-10 found nothing:
- GitHub issue and code searches for "2610.08856" and keyword queries (chikungunya with asymptomatic screening, "Twelve-character" strategy) returned only arXiv digest listings.

The paper is at v2.

## How this was produced

A Gemini agent auditing recent epidemic-model papers flagged the discrepancies. Claude (Anthropic) wrote an independent integration and the equilibrium proof. The checks were:
1. two integrators that agree;
2. an independent referee on a different agent instance;
3. a line-by-line review against the paper's source, plus a prior-art search.
