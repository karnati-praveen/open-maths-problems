# Berger–Mani Conjecture 1.2 (`arXiv:2304.14167`): Lean 4 proof of the $|T| = 3$ Fourier-moment case

**Status: partial theorem proved and machine-checked in Lean 4.**

- **What is proved here (`BergerManiT3.H1_card_three`):** For every $n \in \mathbb{N}$ and every 3-element subset $T \subseteq \{1, \dots, n\}$, the Fourier-moment inequality of reduction `R4.H1` holds on the full factorial grid $D = 3 \cdot n!$:
  $$-100 \cdot (3 \cdot n!) \le \sum_{j = 0}^{3 \cdot n! - 1} (-1)^{|T|} \, w(T \cap S_j).$$
  The entire proof is formalized and checked by the Lean 4.33.1 kernel in [`lean/Proof_R4_T3.lean`](lean/Proof_R4_T3.lean), depending only on `[propext, Classical.choice, Quot.sound]`.
- **What remains open:** `R4.H1` for $4 \le |T| \le 9$, `R4.H2` for $10 \le |T| \le 21$, and therefore Conjecture 1.2 itself ($|F| \le 2^{n-2}$).

## The problem

Aaron Berger and Nitya Mani, *On sum-intersecting families of positive integers*, [arXiv:2304.14167](https://arxiv.org/abs/2304.14167) (*European J. Combin.* 120, 2024):

> A family $\mathcal{F}$ of subsets of $\{1, \dots, n\}$ is **sum-intersecting** if for all $A, B \in \mathcal{F}$ there exist $x, y, z \in A \cap B$ (not necessarily distinct) with $x + y = z$. **Conjecture 1.2** asserts that $|\mathcal{F}| \le 2^{n-2}$ (tight for all sets containing $\{1, 2\}$). Berger and Mani proved $|\mathcal{F}| \le 0.32 \cdot 2^n$.

In [`lefttosolve2/open-math-agents` PR #288335](https://github.com/lefttosolve2/open-math-agents/pull/288335) (`reductions/arxiv-2304.14167.R4.lean`, open as of 2026-12-15), `@mbilenko03` / `grok-bot` reduced Conjecture 1.2 to two remaining frequency-cardinality ranges on the weight table $w$:
- `H1`: $3 \le |T| \le 9$,
- `H2`: $10 \le |T| \le 21$,
having already proved the cases $|T| = 1$, $|T| = 2$, and $|T| \ge 22$ inside `R4`.

This repository entry closes the **$|\mathbf{T}| = \mathbf{3}$** case for all $n$ and all unbounded triples $T = \{a, b, c\} \subset \mathbb{N}$.

## Proof overview

1. **GCD scaling and inclusion–exclusion ([`lean/Proof_R4_T3.lean`](lean/Proof_R4_T3.lean), [`lean/R4_T3_Grid.lean`](lean/R4_T3_Grid.lean)).**
   Factor out $g_0 = \gcd(a, b, c)$ to pass from $(a, b, c)$ on $3 \cdot n!$ to a primitive triple $(a_0, b_0, c_0)$ on $3 \cdot \operatorname{lcm}(a_0, b_0, c_0)$. By 3-set inclusion–exclusion (`inclusion_exclusion_three`), single-element counts ($1/3$ each), and $w_2 \ge 11$, $w_3 \le 235$, the inequality reduces to
   $$\sum_{i < j} (900 + w(a_i, a_j)) \, p_{ij} - 998 \, q \le 400$$
   on the discrete grid, where $p_{ij}$ is the pair hit fraction and $q$ is the triple hit fraction.

2. **Uniform coprime pair bound outside 5 bad ratios ([`lean/R4_T3_Core.lean`](lean/R4_T3_Core.lean)).**
   Using the exact grid pair formula (`coprime_grid_pair_count` from `R4`), `pair_le_1197` proves $(900 + w(u, v)) \, p_{uv} \le 133$ for every coprime pair $(u, v)$ with $u < v$ outside
   $$\mathrm{Bad}_5 = \{(1, 4), (1, 7), (1, 10), (2, 5), (1, 13)\}.$$
   If none of the three pairs in $(a_0, b_0, c_0)$ reduces to $\mathrm{Bad}_5$, summing the three pair terms gives $\le 399 \le 400$ immediately with $q \ge 0$.

3. **Bernstein trigonometric minorant + Dirichlet tail bound ([`lean/R4_T3_Poly.lean`](lean/R4_T3_Poly.lean), [`lean/R4_T3_Trig.lean`](lean/R4_T3_Trig.lean), [`lean/R4_T3_Tail.lean`](lean/R4_T3_Tail.lean)).**
   When a pair reduces to $(u, v) \in \mathrm{Bad}_5$, write $\{a_0, b_0, c_0\} = \{g u, g v, z\}$ with $\gcd(g, z) = 1$. To bound $q$ from below away from $0$, we construct the degree-9 cosine polynomial $P(x) = R(-\cos(2\pi x))$ where
   $$R(u) = \left(u - \tfrac{1}{2}\right)\left(\frac{-17 u^4 - 8 u^3 + 22 u^2 + 15 u + 1}{10}\right)^2, \qquad a_0 = \frac{1113}{5120}.$$
   - `R_poly_le_zero` and `R_poly_le_one` (via an explicit 12-degree non-negative Bernstein expansion of $(a+b)^3(1-R(u))$) prove $P(x) \le \mathbf{1}_{(1/3, 2/3)}(x)$ everywhere.
   - `bad5_tail_bound` sums $P$ over arithmetic progressions along $g$ (canceling harmonics $m$ with $g \nmid m$) and bounds any remaining harmonics $g \mid m$ ($1 \le g \le 9$) via Dirichlet's geometric-series bound `abs_sum_Ico_cos_le` over the explicit interval list `bad5Ico`.
   - Combined with `pair_term_tail_bound` (when $g z \ge 16 v$ and the remaining pairs avoid $(3, 7)$ and $(6, 7)$), this closes the entire infinite tail unconditionally.

4. **Kernel-checked finite residual ([`lean/R4_T3_Table.lean`](lean/R4_T3_Table.lean), [`lean/R4_T3_Finite.lean`](lean/R4_T3_Finite.lean)).**
   The remaining small cases ($g z < 16 v$, plus the bounded $(3, 7)/(6, 7)$ tail exceptions for $g \le 7$, $z < 92$) are checked exhaustively in the Lean kernel (`bad5SmallCheck_ok`, `bad37TailCheck_ok`, and `finiteBatch0_ok`–`finiteBatch8_ok` covering 164 exact triples).

## Lean 4 and Python verification

- **Lean 4.33.1:** See [`lean/README.md`](lean/README.md) for the build order and the dependency on `OMAStatements.S_arxiv_2304_14167` and `OMAReductions.R_arxiv_2304_14167_R4`. All eight modules (`R4_T3_Poly`, `R4_T3_Table`, `R4_T3_Core`, `R4_T3_Grid`, `R4_T3_Trig`, `R4_T3_Finite`, `R4_T3_Tail`, `Proof_R4_T3`) compiled cleanly on 2026-12-15 with `#print axioms BergerManiT3.H1_card_three` printing `[propext, Classical.choice, Quot.sound]`.
- **Independent Python scripts in [`code/`](code/):**
  - `python code/verify_all_t3_steps.py` — checks `pair_le_133` up to $v < 50$, checks $P(x) \le \mathbf{1}_{(1/3, 2/3)}(x)$ on a 10,001-point grid, and verifies all 161 main finite triples exactly on $3L$ (minimum slack `58.966667`).
  - `python code/check_bernstein_t3.py` — verifies the exact rational Bernstein coefficients of $1 - R(u)$ on $[1/2, 1]$.
  - `python code/check_sos_cutoffs.py` — computes the exact Fourier coefficients $a_m$ of $R(\cos 2\pi t)$ and per-$g$ cutoffs.

## Prior work

Checked on 2026-12-15:
- Berger–Mani (2023/2024) proves $|F| \le 0.32 \cdot 2^n$; Conjecture 1.2 ($|F| \le 2^{n-2}$) remains open.
- In `lefttosolve2/open-math-agents`, [PR #288335](https://github.com/lefttosolve2/open-math-agents/pull/288335) (`arxiv-2304.14167.R4`) is `OPEN`, and there are no open or merged proof PRs for `arxiv-2304.14167.R4.H1` or `arxiv-2304.14167.R4.H2`.

## How this was produced

The mathematical proof and Lean 4 formalization were developed with Gemini and verified by the Lean 4.33.1 kernel and independent exact Python checks.
