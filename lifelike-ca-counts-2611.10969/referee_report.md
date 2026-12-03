# Referee report: arXiv:2611.10969v1 discrepancy audit

Independent referee: a separate Gemini agent instance, asked to refute the claims and to write its own simulator from scratch. Reproduced as written, with local file links replaced by repository paths.

## Summary Verdicts

| Claim | Verdict | Summary |
| :--- | :--- | :--- |
| **Claim 1** (Protocol totals) | **CONFIRMED** | Independent C simulator reproduces `psi>0 = 48,640` (128 birth sets), `omega>0 = 36,836` (127 birth sets), `phi>0 = 424` (26 birth sets), and `phi>0 & omega>0 = 399` across all 262,144 rules. |
| **Claim 2** ($\psi$ gap = $B_0$ rules) | **CONFIRMED** | All 131,072 non-$B_0$ rules match `still_life_orbits > 0` with 0 discrepancies. The exact gap (`62,548 - 48,640 = 13,908` rules across 48 birth sets) is 100% $B_0$ rules flagged `has_unstable_vacuum = True`. |
| **Claim 3** ($\omega$ gap = period-dividing-$T$) | **CONFIRMED** | For all 131,072 non-$B_0$ rules, `Omega_2 == still_life_orbits + oscillator2_orbits` with 0 failures. All 20,432 still-life-only rules are counted as `Omega > 0`; true birth-set nesting is `26 < 127 < 128`; 25 `phi > 0` rules have `omega == 0`. |
| **Claim 4** (Escape-only `Omega=1` rules) | **CONFIRMED** | Both `B268/S13578` and `B2678/S13578` have `Omega = 1` (`min_period_osc = 7`) in the authors' data, while under the stated protocol 500 of 511 raw seeds escape (`> 9x9`) and 11 go extinct. |

---

## (a) Independent Simulator Results

An independent C simulator ([`code/referee_sim.c`](code/referee_sim.c)) was written from scratch and run over all $2^{18} = 262,144$ life-like rules and all 85 $D_4$-plus-translation orbit representatives of nonempty $3\times 3$ seeds on a $37\times 37$ quiescent zero-padded grid ($T_{\max}=16$, halting on extinction, bounding box $> 9\times 9$, or first-return translation match). Its CSV output is byte-identical to that of [`code/recount.c`](code/recount.c).

| Metric | Paper (`main.tex`) | Authors' Data | Independent Simulator |
| :--- | :--- | :--- | :--- |
| $\psi > 0$ (still lifes) | 62,548 rules (176 $B$-sets) | 62,548 rules (176 $B$-sets) | **48,640** rules (**128** $B$-sets) |
| $\omega > 0$ (oscillators) | 57,270 rules (128 $B$-sets) | 57,270 rules (128 $B$-sets) | **36,836** rules (**127** $B$-sets) |
| $\phi > 0$ (spaceships) | 424 rules (26 $B$-sets) | 424 rules (26 $B$-sets) | **424** rules (**26** $B$-sets) |
| $\phi > 0 \land \omega > 0$ | 424 ("all 424 ... among them") | 424 | **399** rules |

*(Note: While `phi > 0` and `psi > 0` indicator sets on non-$B_0$ rules match 100%, raw orbit counts `still_life_orbits` and `Sigma_orbits` in the authors' tables differ from translation-reduced $D_4$ counts on 43,008 non-$B_0$ rules and 32 rules respectively—consistent with counting $D_4$ orbits without translation reduction, e.g. 2 blinker placements in $3\times 3$ for Life.)*

---

## (b) Data-File Verification of Claims 2 & 3

Verified by joining `still_life_enumeration.parquet`, `oscillator_enumeration.csv`, and `spaceship_enumeration.csv` on `(B_mask, S_mask)`:

1. **$\psi$ gap (13,908 rules):**
   - Among the 131,072 non-$B_0$ rules (`(B_mask & 1) == 0`), `(still_life_orbits > 0)` matches the independent simulator's `(psi > 0)` on **131,072 / 131,072** rules (0 mismatches).
   - Among the 131,072 $B_0$ rules (`(B_mask & 1) == 1`), **13,908** rules (spanning 48 birth sets) have `still_life_orbits > 0`, and **all 13,908** are flagged `has_unstable_vacuum == True`. Under the stated protocol, any $B_0$ rule births the entire quiescent background at $t=1$, exceeding $9\times 9$ and halting ($\psi = 0$ for all $B_0$ rules).
2. **$\omega$ gap (20,434 rules = 20,432 still-life-only + 2 escape-only):**
   - For all **131,072 / 131,072** non-$B_0$ rules, `Omega_2 == still_life_orbits + oscillator2_orbits` holds with **0 failures**.
   - All **20,432** true still-life-only rules (`psi > 0, omega == 0`) have `Omega > 0` in `oscillator_enumeration.csv`.
   - Birth-set nesting becomes `26 < 127 < 128` (`bs_phi ⊂ bs_omega ⊂ bs_psi`), where `bs_psi \ bs_omega` is solely the empty birth set `B_mask = 0` (`B/S...`).
   - Exactly **25** rules with `phi > 0` have `omega == 0`, including `B35/S12567` (`psi=6, omega=0, phi=1`; authors' `Omega=8`) and `B345/S126` (`psi=3, omega=0, phi=3`; authors' `Omega=5`).

---

## (c) Reading of the Paper's Definitions

Reading the arXiv v1 source `main.tex` (lines 494–535 and 784–815), there is **no reasonable reading** of the text under which the authors' reported numbers are correct:

- **Explicitly quiescent zero-padded background (not finite/toroidal):** Line 495 specifies *"on a quiescent zero-padded background"*, and lines 515–519 specify *"placed centred on a padded grid of size $2T_{\max}\cdot v_{\max}+n+2$ ... and the extra padding guarantees no live cell reaches the boundary within $T_{\max}=16$ steps"*.
- **Explicitly disjoint $T=1$ vs $2 \le T \le 16$:** Lines 498–500 explicitly state: *"a same-position return at period $2\le T\le 16$ is an \emph{oscillator} ($\omega$); a fixed pattern ($T{=}1$) is a \emph{still life} ($\psi$)."* Lines 811–812 reiterate: *"still lifes and oscillators are the same enumeration at period $1$ and $\ge2$"*. This explicitly excludes $T=1$ still lifes from $\omega$ and is incompatible with counting period-dividing-$T$ returns.

---

## (d) Direct Verification of Claim 4

Verified with a separate step-by-step script:
- In `oscillator_enumeration.csv`, both `B268/S13578` and `B2678/S13578` have `Omega = 1`, `min_period_osc = 7`, and `Omega_2 = Omega_3 = Omega_4 = Omega_8 = 0`.
- Under the stated protocol over all **511** raw nonempty $3\times 3$ seeds, **both** rules yield **500 escaped** (`bbox > 9x9`) and **11 extinct**, with **0** still lifes, **0** oscillators, and **0** spaceships. Together with the 20,432 still-life-only rules, these 2 rules account for the entire 20,434-rule $\omega$ discrepancy (`57,270 - 36,836 = 20,434`).

---

## (e) Step-by-Step Certificate Checks

Verified with a separate step-by-step script:

1. **`B35/S12567` (spaceship without in-place oscillator):**
   - Over the 85 orbit representatives: `53` extinct, `23` timeout ($T=16$ without return), `6` still lifes, `2` escaped, `1` spaceship, **`0` oscillators**.
   - The spaceship seed `###/###/.#.` (7 cells) evolves cleanly within $6\times 5 \le 9\times 9$ and returns at $t=14$ to `###/###/.#.` shifted by $(+1, 0)$:
     - $t=0$: `###/###/.#.`
     - $t=1$: `.#./.#./.#./#.#` (5 cells)
     - $t=7$: `.#./.../#.#/#.#/###/###` (11 cells, bbox $6\times 3$)
     - $t=13$: `#.#.#/..#../...../.#.#.` (6 cells)
     - $t=14$: `###/###/.#.` (7 cells, offset $(+1, 0)$).

2. **`B3/S23` (Conway's Game of Life):**
   - Over the 85 orbit representatives: `38` extinct, `36` timeout, `4` escaped, **`4` still lifes** (`##/##` Block, `.#./#.#/.#.` Tub, `##./#.#/.#.` Boat, `##./#.#/.##` Ship), **`1` oscillator** (`###` Blinker, $T=2$), and `2` spaceships (the two $3\times 3$ phases of the $T=4$ glider: `###/#../.#.` with offset $(-1,-1)$ and `##./.##/#..` with offset $(-1,+1)$).
