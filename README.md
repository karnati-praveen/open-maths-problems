# Open maths problems

Results on published open problems and conjectures. Each folder contains the statement with its source, the result, a proof that can be checked by hand or a certificate that can be checked by machine, independent verification code, and a search for earlier work.

| Problem | Source | Result | Folder |
|---|---|---|---|
| Dual-pair conjecture for flag complexes without boundary | Olarte–Santos–Spreer–Stump, JCTA 2020 (Conj. 3.5; arXiv v2 Conj. 3.8) | **Disproved.** A 7-vertex counterexample in d = 2, which is the smallest possible | [`pure-ekr-conjecture-3.8/`](pure-ekr-conjecture-3.8/) |
| B_k and Q_k (canon permutations) are Stieltjes moment sequences | Shankar, arXiv:2608.30002v2 (Conj. 9.5) | **B half proved** (B = OEIS A274969), with the measure-theoretic step Lean-checked. The Q half is false, independently confirmed | [`shankar-canon-conjecture-9.5/`](shankar-canon-conjecture-9.5/) |
| Index of positivity of the Hermite functional | Chammam, arXiv:2611.33244v1 (§7, Question 7.2) | **Numerical claim corrected.** H^{5/2}, H^{2.3} and H^{9/4} are not positive (Δ₂₈, Δ₆₄ and Δ₈₆ are negative), so Ind_p(H) is not in (2.5, 2.7). If I_p(H) is an interval, Ind_p(H) < 9/4. Lean-checked certificate for λ = 5/2 | [`chammam-hermite-index-2611.33244/`](chammam-hermite-index-2611.33244/) |

Work done with AI agents (Claude, Gemini, GPT) and verified independently, as described in each folder. Corrections and pointers to earlier work are welcome as issues.

Code: MIT licence (see `LICENSE`). Text: CC BY 4.0.
