# Prior-art check for the B half of Shankar's Conjecture 9.5

**Verdict: NEW (provisional).** No public proof that B (OEIS A274969) is a Stieltjes moment sequence was found. All searches were made on 2026-12-03, using read-only public queries.

| Source | What was checked | Finding |
|---|---|---|
| Shankar, [arXiv:2608.30002v2](https://arxiv.org/abs/2608.30002v2), §9 | Conjecture status | §9 says "All conjectures and questions in this section are open". Only v1 (30 Aug 2026) and v2 (1 Sep 2026) exist. |
| the-omega-institute/trureturing | Issues, PRs and code mentioning Shankar or 2608.30002 | [PR #6010](https://github.com/the-omega-institute/trureturing/pull/6010) (merged 2026-09-06) refutes the **Q** half and says "B remains unresolved". `Library/Words/shankar2026canon.md` lists both halves as targets. Issues [#12047](https://github.com/the-omega-institute/trureturing/issues/12047) (Conj 9.1) and [#15917](https://github.com/the-omega-institute/trureturing/issues/15917) (Conj 9.3) cover other conjectures. Nothing on B's moment property. |
| GitHub-wide issue and code search | The queries `"2608.30002"`, `Shankar Stieltjes`, `A274969 Stieltjes`, `"pushall" Stieltjes`, `Shankar "Conjecture 9.5"` | Nothing beyond the items above. |
| lefttosolve.com | `arxiv-2608.30002`, plus searches for "canon permutations" and "Shankar Stieltjes" | No entry for this paper. |
| OEIS [A274969](https://oeis.org/A274969) | Formulas, comments and links | Gives the closed form, the cubic GF and asymptotics. No moment or Hankel statement. |
| Papers linked from A274969: [Pierrot–Rossin arXiv:1303.4376](https://arxiv.org/abs/1303.4376), [Borie–Falque arXiv:2202.05757](https://arxiv.org/abs/2202.05757), [Inagaki–Pramatarova arXiv:2604.04900](https://arxiv.org/abs/2604.04900) | Full LaTeX sources searched for "Stieltjes", "moment sequence", "Hankel" and "total positivity" | No matches. |
| [Bostan–Elvey Price–Guttmann–Maillard, arXiv:2001.00393](https://arxiv.org/abs/2001.00393), "Stieltjes moment sequences for pattern-avoiding permutations" | Scope | Covers classical permutation classes, not this sequence. |
| [arXiv:2611.12829](https://arxiv.org/abs/2611.12829), "Permutations, Pattern Covers, Posets and Positivity II: … Moment Sequences" (Nov 2026) | Full LaTeX source | No mention of Shankar, canon permutations, A274969 or pushall. |
| Semantic Scholar citations of 2608.30002 | Citing works | Rate-limited (HTTP 429) during the search. Web search found no citing work about moments. |

The key ingredient, Młotkowski–Penson's positive-definiteness theorem for binomial sequences ([arXiv:1309.0595](https://arxiv.org/abs/1309.0595)), is from 2014. The new part is the decomposition B_k = C(3k+2,k)/9 + (8/9)·C(3k,k)/((k+1)(2k+1)), which reduces B to that theorem.
