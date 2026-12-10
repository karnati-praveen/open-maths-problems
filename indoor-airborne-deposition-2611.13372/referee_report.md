# Referee Report: arXiv:2611.13372v3 (VIRIS-3D-L)

> Edited for publication: local file links were replaced by repository paths or `file:line` references to the paper's LaTeX source (arXiv:2611.13372v3), and one remark about wording found only in a commented-out part of that source was removed. The analysis and all numbers are unchanged.


**Paper**: *Extending indoor airborne infection risk modelling to 3D, with local surface deposition* (Bansal, Kaouri, Woolley; `EJAM-UserGuide.tex`)  
**Code**: [`code/sim_courtroom.c`](code/sim_courtroom.c)

---

## Claim-by-Claim Verdicts

### Claim 1: Surface deposition in VIRIS-3D-L is ~555x weaker than in VIRIS/VIRIS-3D
**Verdict: CONFIRMED** (with a qualification on spatial uniformity)

- **Room dimensions and diffusivity**: In `EJAM-UserGuide.tex:516`, the courtroom dimensions are $8.9\text{ m} \times 5.6\text{ m} \times 3\text{ m}$, giving $V = 149.52\text{ m}^3$, $S = 186.68\text{ m}^2$, and $S/V = 1.248529\text{ m}^{-1}$. Using $D = 0.8 \lambda V^{2/3}$ (`EJAM-UserGuide.tex:180`) and $\lambda = 6.4 \times 10^{-5}\text{ s}^{-1}$ (Table 1, line 324), we obtain $D = 1.442346 \times 10^{-3}\text{ m}^2/\text{s}$ ($\approx 1.442 \times 10^{-3}\text{ m}^2/\text{s}$).
- **Robin coefficient**: In `EJAM-UserGuide.tex:245-249` (`eq:deposition_coefficient`), the paper sets $v_w F / D = 1.1 \times 10^{-4}\text{ m}^{-1}$, numerically identical to $\gamma = 1.1 \times 10^{-4}\text{ s}^{-1}$ in Table 1 (line 310) but in units of $\text{m}^{-1}$.
- **Effective volume-averaged deposition rate**: Under near-uniform concentration, integrating the Robin flux over $\partial\Omega$ gives
  $$\gamma_{\text{eff}} = \frac{v_w F S}{V} = D \left(\frac{v_w F}{D}\right) \frac{S}{V} = 1.442346 \times 10^{-3} \times 1.1 \times 10^{-4} \times 1.248529 \approx 1.9809 \times 10^{-7}\text{ s}^{-1},$$
  which is $555.3\times$ smaller than $\gamma = 1.1 \times 10^{-4}\text{ s}^{-1}$.
- **Does near-uniformity hold?** Only partially, and non-uniformity *strengthens* rather than weakens the critique:
  - At $D = 1.442 \times 10^{-3}\text{ m}^2/\text{s}$ and $T = 3\text{ h} = 10{,}800\text{ s}$, the vertical diffusion timescale $(1.5\text{ m})^2/D \approx 26\text{ min}$ is much shorter than $3\text{ h}$, whereas the horizontal timescale $(4.5\text{ m})^2/D \approx 3.9\text{ h}$ is comparable to $T$. Because of the persistent point-source plume around $P_1$, our 3D simulation gives a large spatial relative standard deviation $\text{std}(C)/\bar{C} = 0.837$ at $t = 3\text{ h}$.
  - However, the relevant quantity for surface loss is the *surface-to-volume concentration ratio* $\bar{C}_{\partial\Omega}/\bar{C}_\Omega$. Because the source is in the interior ($z = 1.8\text{ m}$) and the Biot number $\text{Bi} = (v_w F / D) L \sim 10^{-4}\text{--}10^{-3} \ll 1$ is in the weak-sink (near-Neumann) regime, $\bar{C}_{\partial\Omega}/\bar{C}_\Omega = 0.9407 < 1$ at $t = 3\text{ h}$. Consequently, the actual simulated $\gamma_{\text{eff}}(3\text{ h}) = 1.864 \times 10^{-7}\text{ s}^{-1}$ is *even smaller* than $1.98 \times 10^{-7}\text{ s}^{-1}$, and only $65.4$ out of $140{,}400$ emitted particles ($0.047\%$) deposit on surfaces over 3 hours.

---

### Claim 2: Dropping $\gamma$ raises concentrations by ~47%
**Verdict: CONFIRMED (for concentration; nuanced for risk)**

- In VIRIS and VIRIS-3D (courtroom), $\kappa_{\text{VIRIS}} = \beta + \lambda + \gamma = (1.7 + 0.64 + 1.1) \times 10^{-4} = 3.44 \times 10^{-4}\text{ s}^{-1}$.
- In VIRIS-3D-L, $\kappa_{\text{3D-L}} \approx \beta + \lambda = 2.34 \times 10^{-4}\text{ s}^{-1}$ (since $\gamma_{\text{eff}} \approx 2 \times 10^{-7}\text{ s}^{-1}$ is negligible).
- The steady-state concentration ratio is $3.44 / 2.34 = 1.4701$ ($+47.0\%$). At $t = 3\text{ h}$ in a well-mixed box, $(1 - e^{-\kappa_{\text{3D-L}} T})/(1 - e^{-\kappa_{\text{VIRIS}} T}) \times (3.44/2.34) = 1.386$ ($+38.6\%$). In our 3D courtroom simulation, $\bar{C}(3\text{ h})$ rises from $230.16\text{ m}^{-3}$ (VIRIS-3D) to $315.59\text{ m}^{-3}$ (VIRIS-3D-L), a $+37.1\%$ increase.
- **Concentration versus risk**: the paper reports average risks of $44\%$ (VIRIS) versus $51\%$ (VIRIS-3D-L) in the courtroom, $78\%$ vs $85\%$ in the care home, and $25\%$ vs $28\%$ in the supermarket. Because $\mathcal{P}(t) = 1 - \exp(-I \rho \int C\,dt)$ saturates near 1, a $+37\text{--}47\%$ concentration increase translates to a smaller relative risk increase ($\sim 16\%$ in courtroom average risk, or $+7\text{ pp}$).

---

### Claim 3: 3D courtroom simulation — 3D-L increase over VIRIS-3D is mostly from reduced total deposition
**Verdict: CONFIRMED**

We implemented an independent 3D finite-volume solver ([`code/sim_courtroom.c`](code/sim_courtroom.c)) on a $45 \times 28 \times 15$ grid ($\Delta x \approx 0.198\text{ m}, \Delta y = \Delta z = 0.200\text{ m}$, $\Delta t = 1.5\text{ s}$ substeps, mass balance relative error $\le 1.13 \times 10^{-12}$).

**Assumptions made**:
- Courtroom dimensions $8.9 \times 5.6 \times 3.0\text{ m}$, no furniture, $z = 1.8\text{ m}$ for all 10 individuals, isotropic Gaussian source/sink with $\sigma = 0.2\text{ m}$.
- Seating $(x, y)$ positions approximated from `courtroom_agent_locs.png` with $\ge 1.5\text{ m}$ spacing: $P_1=(5.6,0.8)$, $P_2=(4.1,0.8)$, $P_3=(2.6,0.8)$, $P_4=(7.1,0.8)$, $P_5=(6.7,3.4)$, $P_6=(8.0,4.8)$, $P_7=(8.0,3.3)$, $P_8=(2.2,3.6)$, $P_9=(3.7,4.8)$, $P_{10}=(4.7,3.6)$.
- Exact break schedule from `EJAM-UserGuide.tex:516` ($P_5\text{--}P_9$ absent during the four breaks; $P_{10}$ present only for the last $34\text{ min}$).
- All present individuals use "Talking" parameters from Table 1 ($A = 40\text{ s}^{-1}$, $\rho = 2.2 \times 10^{-4}\text{ m}^3/\text{s}$, $\mu = 0.325$, $d_m = 300$).

**Results at $t = 3\text{ h}$**:

| Model | $v_w F / D$ ($\text{m}^{-1}$) | $\bar{C}(3\text{h})$ ($\text{m}^{-3}$) | $\gamma_{\text{eff}}(3\text{h})$ ($\text{s}^{-1}$) | Surface loss / emitted | Avg risk ($P_2\text{--}P_{10}$) | $\Delta$ vs VIRIS-3D |
|---|---|---|---|---|---|---|
| VIRIS-3D (global $\gamma$) | $0$ | $230.16$ | $0$ (bulk $\gamma=1.1\times 10^{-4}$) | $0\%$ | **$45.72\%$** | — |
| (a) Paper VIRIS-3D-L | $1.1 \times 10^{-4}$ | $315.59$ | $1.864 \times 10^{-7}$ | $0.047\%$ | **$54.10\%$** | $+8.38\text{ pp}$ |
| (b) Matched $\gamma_{\text{eff}}=\gamma$ | $0.061084$ | $237.66$ | $9.786 \times 10^{-5}$ | $20.0\%$ | **$47.15\%$** | $+1.43\text{ pp}$ |
| (c) $F=1$, table $v_w$ | $0.526919$ | $96.94$ | $6.220 \times 10^{-4}$ | $62.0\%$ | **$27.36\%$** | $-18.36\text{ pp}$ |

Individual risks ($P_2\text{--}P_{10}$):
- **VIRIS-3D**: `90.2%, 53.3%, 91.5%, 47.9%, 26.9%, 41.5%, 21.2%, 23.0%, 15.9%`
- **(a) Paper**: `93.5%, 63.3%, 94.7%, 58.8%, 38.2%, 53.3%, 30.2%, 32.6%, 22.2%`
- **(b) Matched**: `90.8%, 54.5%, 91.9%, 50.6%, 27.8%, 43.1%, 23.3%, 25.0%, 17.4%`
- **(c) $F=1, v_w$**: `74.9%, 24.9%, 75.2%, 26.3%, 6.5%, 16.3%, 7.5%, 7.7%, 7.1%`

When total deposition is matched in (b), the 3D-L increase over VIRIS-3D drops from $+8.38\text{ pp}$ to $+1.43\text{ pp}$. Thus, **~83% of the 3D-L increase over VIRIS-3D is caused by the unmatched, 555x-weaker deposition rate**, not by making deposition local.

---

### Claim 4: Textual justification of $v_w F/D = 1.1 \times 10^{-4}\text{ m}^{-1}$ and attribution of underestimation
**Verdict: CONFIRMED**

- **No justification of $1.1 \times 10^{-4}\text{ m}^{-1}$**: Nowhere in `EJAM-UserGuide.tex` do the authors derive, cite, or justify $v_w F / D = 1.1 \times 10^{-4}\text{ m}^{-1}$ (lines 245–251), nor do they mention that $\gamma_{\text{eff}}$ in VIRIS-3D-L is orders of magnitude smaller than $\gamma$. The scaling factor $F$ is absent from Table 1.
- **Attribution**: The paper attributes VIRIS's underestimation to 2D height-averaging and applying deposition throughout the breathing zone:
  - Line 170: *"the global removal assumption leads to an underestimation of aerosol concentrations in the breathing zone, and consequently to an underestimation of the infection risk."*
  - Line 497: *"These differences arise because VIRIS assumes uniform aerosol concentrations over the building height and applies surface-deposition removal throughout the domain, including the breathing zone, which lowers the predicted infectious aerosol concentrations. By resolving vertical concentration gradients and correctly delegating removal only to surfaces, VIRIS-3D-L predicts higher breathing zone concentrations..."*

---

## Impact on the Paper's Main Conclusion

**Yes, this materially changes the quantitative conclusion, though a weaker qualitative claim survives:**
1. **Main quantitative claim is confounded**: The paper's headline finding—that replacing global deposition with local surface deposition causes VIRIS to substantially underestimate risk ($44\%$ vs $51\%$ in the courtroom, $78\%$ vs $85\%$ in the care home, $25\%$ vs $28\%$ in the supermarket)—is predominantly an artifact of effectively turning off surface deposition ($0.047\%$ deposited vs $\sim 20\%$).
2. **Qualitative direction survives (weakly)**: Even when $\gamma_{\text{eff}}$ is properly matched to $\gamma$ (case b), VIRIS-3D-L still predicts slightly higher breathing-zone risk than VIRIS-3D ($47.15\%$ vs $45.72\%$, $+1.43\text{ pp}$) because aerosols emitted at $z = 1.8\text{ m}$ are not removed in the breathing zone before diffusing to boundaries. However, this genuine local-deposition effect is much smaller than the $+8.38\text{ pp}$ gap reported.
3. **3D/computational contribution survives**: Extending VIRIS to 3D with FEniCS and demonstrating laptop-feasible runtimes for complex and multi-storey geometries remains valid.

---

## Most Charitable Reading of the Paper's Choice

1. **Intent to hold the boundary-condition parameter fixed across buildings**: Lines 250–251 state *"This coefficient $v_w F/D$ is held fixed across all simulated settings"* (and commented line 259: *"so that the deposition factor remains consistent for all the buildings simulated in this study"*). The authors likely intended to fix a single Robin coefficient across the courtroom, care home, and supermarket, and—either through a unit-conversion slip ($1.1 \times 10^{-4}\text{ s}^{-1} \to 1.1 \times 10^{-4}\text{ m}^{-1}$) or by omitting the geometric/diffusive factor $V/(D S) \approx 555\text{ s/m}$—accidentally set $v_w F / D$ numerically equal to $\gamma$.
2. **Physical plausibility check**: Under $D = 1.442 \times 10^{-3}\text{ m}^2/\text{s}$ and $v_w = 7.6 \times 10^{-4}\text{ m/s}$ (Table 1), $v_w F / D = 1.1 \times 10^{-4}\text{ m}^{-1}$ implies $F \approx 2.09 \times 10^{-4}$ and an effective deposition velocity $v_w F \approx 1.59 \times 10^{-7}\text{ m/s}$ (a deposition timescale of $V/(v_w F S) \approx 58\text{ days}$). This is orders of magnitude too slow for $5\,\mu\text{m}$ aerosols, so the value cannot be defended as a physically realistic deposition parameter independent of the unit slip.

---

## Code

- [`code/sim_courtroom.c`](code/sim_courtroom.c)
