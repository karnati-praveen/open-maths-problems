# Surface deposition is almost switched off in VIRIS-3D-L (arXiv:2611.13372)

**Status:** arXiv:2611.13372v3 finds that the 2D model VIRIS "significantly underestimates infection risk" compared with VIRIS-3D-L: 44% versus 51% in the courtroom, 78% versus 85% in the care home and 25% versus 28% in the supermarket. VIRIS-3D-L replaces VIRIS's global surface-deposition rate γ with a Robin boundary condition.

The coefficient the paper chooses for that condition, v_w F / D = 1.1 × 10⁻⁴ m⁻¹, is not derived or cited. For the courtroom it makes total surface deposition **555 times weaker** than the γ = 1.1 × 10⁻⁴ s⁻¹ it replaces: a time scale of 58 days instead of 2.5 hours. So, at least in the courtroom, most of the reported gap comes from removing deposition, not from making it local.

In an independent 3D courtroom simulation, matching total deposition to γ shrinks the VIRIS-3D-L increase over VIRIS-3D from +8.4 to +1.4 percentage points. The direction of the paper's result survives; its size does not. No earlier public report was found (searched 2026-12-10).

## Source

N. Bansal, K. Kaouri, T. E. Woolley, *Extending indoor airborne infection risk modelling to 3D, with local surface deposition*, [arXiv:2611.13372v3](https://arxiv.org/abs/2611.13372v3). Quotes are from the LaTeX source of v3; the referee report cites its line numbers.

**The model.**
- VIRIS solves ∂C/∂t = D∇²C − (κ + R)C + S with κ = β + λ + γ and Neumann walls.
  - β is virus deactivation and λ is ventilation.
  - γ = 1.1 × 10⁻⁴ s⁻¹ is surface deposition, applied throughout the room.
  - D = 0.8 λ V^(2/3) is the eddy diffusivity.
- VIRIS-3D-L solves the same equation in 3D, with κ = β + λ and the wall condition

> D ∂C/∂n = −v_w F C, … where $v_w$ is the deposition velocity, and $F$ is a dimensionless scaling factor chosen such that
> $\frac{v_w F}{D} = 1.1 \times 10^{-4}\,\mathrm{m}^{-1}.$
> This coefficient $v_w F/D$ is held fixed across all simulated settings.

- VIRIS-3D is an intermediate model, also in the paper: 3D, but keeping the global γ.

**The conclusion checked (abstract; repeated in the conclusion):**

> For the courtroom, care home, and supermarket, respectively, at the end of the simulation, the original 2D formulation with global removal predicts average infection risks across individuals of 44%, 78%, and 25%, while VIRIS-3D-L predicts risks of 51%, 85%, and 28%. Thus, VIRIS significantly underestimates infection risk in all three settings.

The paper explains the gap as follows (conclusion):

> These differences arise because VIRIS assumes uniform aerosol concentrations over the building height and applies surface-deposition removal throughout the domain, including the breathing zone, which lowers the predicted infectious aerosol concentrations. By resolving vertical concentration gradients and correctly delegating removal only to surfaces, VIRIS-3D-L predicts higher breathing zone concentrations […]

It also reports VIRIS-3D at 45%, 79% and 26%, so going from 2D to 3D alone changes little. So by the paper's own numbers, the extra 6, 6 and 2 points come from the change in how deposition is treated.

## Result

**How strong the Robin deposition is.** Integrate the wall flux over the room. When the wall concentration is close to the room average, the Robin condition removes particles at the volume-averaged rate

  γ_eff = v_w F · S / V = D · (v_w F / D) · S / V.

The courtroom inputs come from the paper:
- dimensions 8.9 × 5.6 × 3 m (Appendix A.1), so V = 149.52 m³ and S = 186.68 m²;
- λ = 6.4 × 10⁻⁵ s⁻¹ (Table 1), so D = 1.442 × 10⁻³ m²/s.

| Quantity | Value |
|---|---|
| γ (VIRIS, VIRIS-3D) | 1.1 × 10⁻⁴ s⁻¹, time scale 2.5 h |
| γ_eff (VIRIS-3D-L, paper's coefficient) | **1.98 × 10⁻⁷ s⁻¹**, time scale 58 days, **555 × smaller** |
| implied F (with the paper's v_w = 7.6 × 10⁻⁴ m/s) | 2.1 × 10⁻⁴ |
| v_w F / D that would give γ_eff = γ | 0.0611 m⁻¹ (F = 0.116) |
| v_w F / D with F = 1 | 0.527 m⁻¹ |
| total removal κ: VIRIS / VIRIS-3D-L | 3.44 × 10⁻⁴ / 2.34 × 10⁻⁴ s⁻¹ |
| well-mixed concentration ratio, steady state / at 3 h | 1.47 / 1.39 |

The paper's coefficient has the same digits as γ, but in m⁻¹ rather than s⁻¹. F does not appear in Table 1, and the paper does not say that the resulting deposition is negligible.

**3D courtroom simulation.** This is an independent finite-volume solver ([`code/sim_courtroom.c`](code/sim_courtroom.c)). Its setup:
- a 45 × 28 × 15 grid;
- seat positions read from the paper's courtroom figure, and the paper's break schedule and talking parameters;
- point sources and sinks at 1.8 m, smoothed with σ = 0.2 m;
- no furniture.

Mass balance closes to 10⁻¹². Results at 3 h:

| Wall treatment | Mean C (m⁻³) | Deposited on surfaces | Average risk P₂–P₁₀ | vs VIRIS-3D |
|---|---|---|---|---|
| VIRIS-3D: global γ | 230.2 | (global γ) | 45.7% (paper: 45%) | — |
| VIRIS-3D-L, paper's v_w F / D = 1.1 × 10⁻⁴ m⁻¹ | 315.6 | 0.047% of emitted | 54.1% (paper: 51%) | +8.4 pp |
| VIRIS-3D-L, v_w F / D matched so γ_eff = γ | 237.7 | 20.0% of emitted | 47.2% | +1.4 pp |
| VIRIS-3D-L, F = 1 | 96.9 | 62.0% of emitted | 27.4% | −18.4 pp |

With total deposition matched, about 83% of the VIRIS-3D-L increase disappears. What remains (+1.4 pp) is the effect the paper describes: particles emitted at breathing height are not removed there. The wall concentration in the simulation is slightly below the room average (ratio 0.94), so the real γ_eff is even smaller than the estimate above.

## What this does and does not show

- **It does show** that the size of the headline gap mostly reflects an unexplained parameter choice, not local versus global removal.
  - In VIRIS and VIRIS-3D, deposition (γ = 1.1 × 10⁻⁴ s⁻¹) is comparable to virus deactivation (β = 1.7 × 10⁻⁴ s⁻¹).
  - VIRIS-3D-L, with the paper's coefficient, removes almost none.
- **It does not show** that VIRIS-3D-L or its conclusions are wrong in direction. A correctly matched local deposition still gives slightly higher breathing-zone risk.
- **Not affected:**
  - the 3D extension;
  - the multi-storey capability;
  - the computation-time results;
  - the VIRIS versus VIRIS-3D comparison.
- **Limits of this check:**
  - Only the courtroom was simulated. The paper uses the same coefficient in all three settings, and the care home and supermarket have smaller λ and so smaller D, which makes γ_eff smaller still. Their risk gaps were not recomputed.
  - The solver is simpler than the paper's FEniCS model (box room, approximate seat positions, smoothed sources). It reproduces the paper's VIRIS-3D courtroom risk to within one point and its VIRIS-3D-L risk to within about three.
  - The code linked from the paper (github.com/nehabansal26/VIRIS_extensions_3D_and_local_removal) returned 404 on 2026-12-10, so the value used in the authors' own code could not be checked.

## Verification

1. **Closed-form arithmetic.** [`code/deposition_arithmetic.py`](code/deposition_arithmetic.py), written by Claude, prints every number in the first table from the paper's inputs.
2. **Two independent 3D simulations.**
   - [`code/sim_courtroom.c`](code/sim_courtroom.c) was written by a referee agent on a separate instance.
   - The Gemini agent that found the issue wrote a separate solver earlier (not included here). It gave the same picture: 3D-L 51.1%, matched 43.9%, VIRIS-3D 43.0%.
3. **Independent referee.** [`referee_report.md`](referee_report.md) confirms all four claims and gives the most charitable reading of the paper's choice. It also checks that the paper does not justify the coefficient anywhere.
4. **Line-by-line review** of the model, parameters and quotes against the LaTeX source of v3.

To reproduce:
```
python code/deposition_arithmetic.py
gcc -O2 -o sim_courtroom code/sim_courtroom.c -lm && ./sim_courtroom    # about 30 s
```

## Prior work

The checks on 2026-12-10 found nothing:
- GitHub issue and code searches for "2611.13372", "VIRIS-3D-L", "VIRIS-3D" and keyword queries returned only arXiv digest listings;
- the original VIRIS repository (KaterinaKaouri/VIRIS) has no issues.

The paper is at v3.

## How this was produced

A Gemini agent auditing recent indoor-transmission papers found the scale mismatch. Claude (Anthropic) checked the arithmetic against the paper's source. The checks were:
1. a closed-form calculation;
2. an independent referee with its own 3D solver, on a different agent instance;
3. a line-by-line review against the paper's source, plus a prior-art search.
