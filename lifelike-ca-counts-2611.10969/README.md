# Corrected structure counts for life-like cellular automata (arXiv:2611.10969)

**Status:** the still-life and oscillator totals in arXiv:2611.10969v1 do not follow from the protocol the paper states. Under that protocol the counts are 48,640 rules with a still life (paper: 62,548) and 36,836 rules with an oscillator (paper: 57,270). The birth-set nesting 26 ⊂ 128 ⊂ 176 becomes 26 ⊂ 127 ⊂ 128. Two independent simulators give byte-identical per-rule output, and the cause of each gap can be read off the authors' own released data. No earlier public report was found (searched 2026-12-03).

## Source

Y. Cohen, *Rule-table structure of life-like cellular automata: activity, asymmetry, sensitivity, and the propagation–storage factorisation*, [arXiv:2611.10969v1](https://arxiv.org/abs/2611.10969v1) (7 Nov 2026). Code and data: github.com/yairchn/ca_lifelike_rulespace (commit `ec3757a9`).

**The stated protocol:**

> For each rule I enumerate every 3×3 binary pattern (reduced to its D₄ orbit representative) on a quiescent zero-padded background, evolve it to T_max = 16, and classify the orbit by its return behaviour: a nonzero-offset translated return is a *spaceship* (φ …); a same-position return at period 2 ≤ T ≤ 16 is an *oscillator* (ω); a fixed pattern (T = 1) is a *still life* (ψ).

> Evolution halts if the pattern extincts, if the bounding box exceeds 9×9 (a growth escape criterion; the seed is then not classified), or at t = T_max.

**The claims checked:**

> Enumerating in-place oscillators by the same protocol, 57,270 rules (21.85%) have ω > 0; all 424 φ > 0 rules are among them, 56,846 oscillate without any spaceship, and none support a spaceship without also oscillating. Oscillation is birth-gated through a strictly wider gate: 𝓑_osc contains 128 birth sets against 26 in 𝓑_prop, and storage (any still life) through a wider one still, 176 in 𝓑_sl; the three form a strict three-level nesting 𝓑_prop ⊂ 𝓑_osc ⊂ 𝓑_sl (26 ⊂ 128 ⊂ 176 of 512).

The caption of the coordinate-plane figure gives n = 62,548 for ψ > 0. The nesting 26/128/176 is repeated in the caption of the factorisation figure and in the closing summary of results.

## Result

| Over all 262,144 rules | Paper and authors' data | Stated protocol (this recount) |
|---|---|---|
| ψ > 0 (has a still life) | 62,548 rules, 176 birth sets | **48,640** rules, **128** birth sets |
| ω > 0 (has an in-place oscillator, period 2–16) | 57,270 rules, 128 birth sets | **36,836** rules, **127** birth sets |
| φ > 0 (has a compact spaceship) | 424 rules, 26 birth sets | 424 rules, 26 birth sets (agrees) |
| φ > 0 and ω > 0 | 424 ("all 424 φ > 0 rules are among them") | **399** |

**Why the numbers differ.** Each gap is explained exactly by the authors' released data:

1. **Still lifes.** The 13,908 extra rules are exactly the rules with 0 ∈ B that have `still_life_orbits > 0` in `still_life_enumeration.parquet`. All of them are flagged `has_unstable_vacuum`. With 0 ∈ B every empty cell of the quiescent background is born at t = 1, so under the stated protocol the bounding box is unbounded and no seed can be a still life. On the 131,072 rules without 0 ∈ B, ψ > 0 agrees with the data on every rule.
2. **Oscillators.** On all 131,072 rules without 0 ∈ B, the data satisfy `Omega_2 = still_life_orbits + oscillator2_orbits` exactly, so the period-2 oscillator count includes still lifes, which return at t = 2 as well. This makes 20,432 rules that have still lifes but no oscillator count as ω > 0. Two more rules, B268/S13578 and B2678/S13578, have `Omega = 1` at `min_period_osc = 7`. Under the stated protocol every one of their 511 nonempty 3×3 seeds escapes the 9×9 box (500) or dies (11). Together this is 20,432 + 2 = 20,434 = 57,270 − 36,836. No rule has ω > 0 in the recount and Ω = 0 in the data.

**Consequences for the paper's conclusions:**
- **The three-level nesting nearly collapses.** It is still true that 𝓑_prop ⊂ 𝓑_osc ⊂ 𝓑_sl, but the sizes are 26 ⊂ 127 ⊂ 128. 𝓑_sl and 𝓑_osc differ only by the empty birth set (rules B/S…, which have still lifes and no oscillator). The statement that oscillation and storage are separated by "a strictly wider gate" (128 versus 176) does not hold.
- **Spaceships without oscillators exist.** 25 rules have a spaceship seed but no in-place oscillator seed: B35/S12567, and B345, B3456, B3457, B34567, B34568 and B345678, each with S126, S1267, S1268 or S12678. This contradicts "none support a spaceship without also oscillating".

**Certificate for B35/S12567.** Of the 85 seed orbits, 53 die, 23 reach t = 16 without returning, 2 escape, 6 are still lifes and 1 is a spaceship (`###/###/.#.`, returning at t = 14 shifted by one cell). None is an oscillator. The authors' data give Ω = 8 for this rule, which equals its `still_life_orbits = 8` plus `oscillator2_orbits = 0`.

**Sanity check (Life, B3/S23).** The recount finds 4 still-life seed orbits (block, tub, boat, ship), 1 oscillator (blinker) and 2 spaceship seeds (two phases of the glider). This matches the known small objects.

**Not affected:** the φ (spaceship) counts, the 26 propagation birth sets, and the exact B = S exclusion. The raw orbit counts in the data (for example `still_life_orbits`) differ from counts reduced by translation on many rules. They seem to count D₄ orbits of placements within the 3×3 frame. This does not change which rules have ψ > 0. The Spearman correlations quoted with these results were not recomputed. One of them, ρ(ω, ψ) = +0.825, is probably inflated, because in the data Ω includes the still-life count.

## Verification

1. **Two independent simulators.**
   - [`code/recount.c`](code/recount.c) was written by Claude.
   - [`code/referee_sim.c`](code/referee_sim.c) was written from scratch by a separate referee agent.

   Both run over all 2¹⁸ rules × 85 seeds, and their per-rule CSV outputs (B_mask, S_mask, ψ, ω, φ seed counts) are byte-identical. Two earlier implementations by another agent, in Python and C, gave the same totals.
2. **Comparison with the authors' data.** [`code/compare_with_authors.py`](code/compare_with_authors.py) joins the recount with `still_life_enumeration.parquet` and `oscillator_enumeration.csv` on (B_mask, S_mask). Note that the two files number `rule_id` differently. It prints every number in the Result section.
3. **Independent referee.** [`referee_report.md`](referee_report.md) confirms all four claims and checks that no reading of the paper's definitions gives the published numbers. The paper explicitly uses a quiescent background and disjoint T = 1 and T ≥ 2 classes.

To reproduce:
```
gcc -O2 -o recount code/recount.c && ./recount recount.csv
python code/compare_with_authors.py recount.csv <path to ca_lifelike_rulespace/data>
```
SHA-256 of the data files used, from commit `ec3757a9`:
- `still_life_enumeration.parquet`: `fc5288366aecf9084b4411325e9eade2719b3be5ac645aae4b173cebcd831330`
- `oscillator_enumeration.csv`: `05b65f6bfc8afa1540f43986112ea6de1252630c2692572be487078f22c3f125`

No code from the paper's repository was run. Only its data files were read.

## Prior work

The checks on 2026-12-03 found nothing:
- GitHub issue and code searches for "2611.10969" and keyword queries: only arXiv digest listings.
- The authors' repository has no issues.
- The paper is at v1.

## How this was produced

A Gemini agent auditing recent q-bio papers found the discrepancy. Claude (Anthropic) located the mechanism in the released data and wrote the recount. The checks were:
1. two independent simulators with byte-identical output;
2. an independent referee on a different agent instance;
3. a line-by-line review against the paper's text, plus a prior-art search.
