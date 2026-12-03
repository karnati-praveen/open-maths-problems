# The Hermite power H^{5/2} is not positive: Ind_p(H) is not in (2.5, 2.7)

**Status:** this corrects a numerical claim in Chammam (arXiv:2611.33244v1) and narrows the paper's Question 7.2. It is proved by an exact computation, and the λ = 5/2 case is also kernel-checked in Lean 4. No earlier public report was found (searched 2026-12-03, see [`prior_art.md`](prior_art.md)).

## Source

W. Chammam, *On the index of positivity of linear functionals: a complement to the Hermite case and new examples*, [arXiv:2611.33244v1](https://arxiv.org/abs/2611.33244v1).

The paper's definitions:
- H is the normalized Hermite functional, with moments (H)_{2j} = (1/2)_j and odd moments 0.
- The real Cauchy power w^λ = e^{λv} is defined through w = e^v. Its generating series is G_{w^λ} = G_w^λ (Lemma 2.2, "Scaling").
- I_p(w) = {λ ≥ 0 : w^λ is positive}, and Ind_p(w) = sup I_p(w).
- Δ_k(u) = det[(u)_{i+j}]_{i,j=0}^{k}. "A single negative Hankel determinant of w^λ shows that λ ∉ I_p(w)" (§3).

Claims in the paper:
- Contributions list (§1): "We have 2 ≤ Ind_p(H) ≤ 5, and numerical evidence places Ind_p(H) between 2.5 and 2.7."
- Table 3: "Ind_p(H) ≥ 2; numerically in (2.5, 2.7)".
- §7: "For λ ∈ {2.1, 2.3, 2.5} all Δ_k(H^λ), k ≤ 25, are positive … If I_p(H) is an interval … this gives Ind_p(H) < 2.7."
- **Question 7.2:** "What is the exact value of Ind_p(H)? Is I_p(H) an interval, and is H^λ positive-definite for all λ ∈ (0, 2]?"

## Result

**Theorem (certified computation).** The following Hankel determinants of H^λ are negative:

| λ | first k with Δ_k(H^λ) < 0 | all Δ_j > 0 for j < k |
|---|---|---|
| 5/2 | **28** | yes |
| 23/10 | 64 | yes |
| 9/4 | 86 | yes |

Hence 5/2, 23/10 and 9/4 do not belong to I_p(H).

Consequences:
- The value λ = 2.5 that the paper's evidence counts as positive (Δ_k > 0 for k ≤ 25) is in fact not in I_p(H). The first failure sits just beyond the tested range.
- If I_p(H) is an interval, as asserted in Sfaxi 2024 and assumed in §7, then **Ind_p(H) < 9/4**, not in (2.5, 2.7). Combined with Ind_p(H) ≥ 2, this gives 2 ≤ Ind_p(H) < 2.25.

  The inequality is strict because the moments of H^λ are polynomials in λ, so Δ_86(H^λ) is a polynomial in λ. It is negative at 9/4, hence negative on a neighbourhood of 9/4. That keeps a whole interval around 9/4 out of I_p(H).
- Unconditionally, the estimate "numerically in (2.5, 2.7)" rests on a range of k that is too short.

**Explicit certificate for λ = 5/2.** There is an integer polynomial p of degree 28 with ⟨H^{5/2}, p²⟩ < 0 ([`certificate/p_cert_lam5over2.txt`](certificate/p_cert_lam5over2.txt)). Since p² ≥ 0 on ℝ, H^{5/2} is not positive.

## Reproduction of the paper's values (sanity check)

The same code reproduces everything the paper reports:
- first negative Δ_16 at λ = 2.7, Δ_12 at 2.9, Δ_8 at 3.1, and Δ_6 at 3.5;
- for λ = 3 (Table 1), first negative Δ_10;
- for λ ∈ {2.1, 2.3}, all Δ_k > 0 for k ≤ 25.

## Checks

1. Two independent exact implementations:
   - Ours: [`code/hpow.py`](code/hpow.py) (Miller recurrence plus exact fraction elimination) and [`code/cert.py`](code/cert.py) (integer Bareiss). Exact Δ_28(H^{5/2}) ≈ −1.37·10^238, with Δ_27 > 0.
   - A second implementation written separately by another agent: LDLᵀ on the even and odd blocks. A third, by the independent referee, computes the moments as exp(λ·log G) and confirms all three failure points.

   Both give identical first-failure indices for λ = 5/2, 2.3 and 9/4.
2. Lean 4 kernel (`decide +kernel`) for λ = 5/2, in [`lean/HermitePow5over2.lean`](lean/HermitePow5over2.lean). It checks:
   - that the listed moments satisfy F_0 = 1 and the coefficient identities of G·F′ = λ·G′·F, which determine G^λ uniquely;
   - that ⟨F, p²⟩ < 0.

   Axioms used: propext, Classical.choice, Quot.sound.

## Prior work

The GitHub search (2026-12-03) found no hits for "2611.33244". Trureturing's Chammam work (issue #35990, PR #36017) concerns Question 7.5 (attainment of the bounds), not Ind_p(H) or the (2.5, 2.7) estimate.

## Files

- `code/hpow.py`: moments by Miller's recurrence, plus the first nonpositive Δ_k. Usage: `python hpow.py 5/2:40 23/10:70 9/4:92`.
- `code/cert.py`: exact Δ_28(H^{5/2}) by integer Bareiss.
- `code/polycert.py`: builds the certificate polynomial p and checks ⟨H^{5/2}, p²⟩ < 0.
- `code/genlean.py`: generates the Lean certificate. Usage: `python genlean.py 5/2 28 out.lean`.
- `certificate/p_cert_lam5over2.txt`: the integer coefficients c_0..c_28 of p.
- `lean/HermitePow5over2.lean`: the kernel check. Axioms used: propext, Classical.choice, Quot.sound.
- [`referee_report.md`](referee_report.md) is the independent referee report.

The Lean file checks the computation: the listed numbers satisfy F_0 = 1 and the coefficient identities of G·F′ = λ·G′·F, and ⟨F, p²⟩ < 0. The step "these identities determine the coefficients of G^λ" is a short classical argument, explained in the file's docstring rather than formalised.

## How this was produced

Two Gemini agents and Claude (Anthropic) found and checked this. The checks were:
1. a Lean kernel check with an axiom audit;
2. an independent referee on a different agent, which recomputed everything with a different method;
3. a line-by-line review plus a prior-art search.
