# A counterexample to the diameter-5 conjecture of arXiv:2611.41641

**Status:** the conjecture is false at n = 15. The counterexample graph is kernel-checked in Lean 4. The bound for trees is confirmed by three independent computations, one of them the authors' own published code. No earlier public report was found (searched 2026-12-03).

## Statement

S. Cambie, J. Jooken et al., *Maximum total distance under radius and diameter constraints: algorithms, asymptotics, and structure*, [arXiv:2611.41641v1](https://arxiv.org/abs/2611.41641v1). §1, after Conjecture 1.1:

> For d = 5, it turns out that for n = 12 already, the extremal graph is a tree (with W = 198), with the cycle C₁₁ with one vertex duplicated as second best edge-minimal example (W = 197). **For d = 5, we conjecture that an extremal graph can be chosen to be a tree for 6 ≤ n ≤ 20, except when n = 11**, and can be chosen to be a clique-rooted tree with a clique of order at least 3 for n > 20.

"Extremal" means maximising the total distance W(G) = Σ_{{u,v}} d(u,v), summed over unordered pairs of vertices, among all connected simple graphs of order n and diameter exactly d.

## Counterexample (n = 15)

Let Θ = Θ(5,5,6): two vertices joined by three internally disjoint paths of lengths 5, 5 and 6. Its graph6 string is `NPDK?C@OK??@?@??g?G`.

- It has 15 vertices and 16 edges, **diameter 5**, and **W(Θ) = 335**.
- Every tree on 15 vertices with diameter 5 has W ≤ **334**.

So max_G W(G) ≥ 335 > 334 = max_T W(T). No extremal graph of order 15 and diameter 5 is a tree, and the conjecture fails at n = 15.

## Verification

1. **The theta side** is kernel-checked in Lean 4 ([`lean/Theta556.lean`](lean/Theta556.lean)). Distances are computed by min-plus relaxation and checked to be a converged fixpoint. The graph is connected, its diameter is 5 and W = 335. The only axiom used is `propext`.

   One step is argued informally rather than formalised: that a converged fixpoint of the relaxation from the adjacency matrix equals the true shortest-path distance. The argument: the start values are ≥ the true distances, relaxation never goes below them, and induction on the true distance shows a fixpoint can't exceed them.
2. **The tree side (max 334)** has three independent computations:
   - networkx ([`code/check_networkx.py`](code/check_networkx.py)): all 7,741 non-isomorphic trees on 15 vertices were enumerated, of which 519 have diameter 5. Their maximum is W = 334.
   - The authors' own program: `twoCenters/computeMaxWienerIndexGivenOrderAndRadius.cpp` from github.com/JorikJooken/maximizeTotalDistanceGivenOrderAndRadius, the code for trees of diameter 2r−1, run with `15 3`. It outputs 334.
   - An independent C and Python search by a separate agent, also giving 334. The independent referee also enumerated the 519 diameter-5 trees directly from their structure: a central edge joining two rooted trees of height 2 ([`code/verify_trees_structural.py`](code/verify_trees_structural.py)). It finds the same maximum, attained uniquely.
3. **Sanity checks against the paper:** the same code reproduces the n = 12 values quoted above (best tree W = 198, C₁₁ with one vertex duplicated W = 197). The authors' program gives 198, 238, 285, 334 and 388 for n = 12 to 16.

## Remarks

- Near n = 15, sparse graphs do not beat trees. At n = 13 and 14, every graph with 1 or 2 more edges than a tree is beaten by the best tree (238 and 285 respectively). Denser graphs at n = 13 and 14 were not searched exhaustively.
- In the theta family, n = 15 is the only order in 13 to 20 where a theta graph (or a theta graph with one extra leaf) of diameter 5 beats the best tree. For n ≥ 16 no such graph has diameter 5. The status of n = 16 to 20 is therefore open.
- Θ(5,5,6) is neither a tree nor a clique-rooted tree. It is a near-cycle structure of the same kind as the n = 2d+1 exception (C₁₁), which the authors already single out.

## Prior work

The checks on 2026-12-03 found nothing:
- GitHub: no issues, PRs or code mention "2611.41641".
- The authors' repository has no issues.
- Sun–Ikica–Škrekovski–Vukašinović (2019) treat d ≤ 4 and d = n − c, which does not cover (n, d) = (15, 5).

## Files

- `lean/Theta556.lean` is the kernel check of the theta graph: connected, diameter 5, W = 335. To check it, run `lake env lean Theta556.lean` against Mathlib `0df444a3` (Lean v4.33.1). It reports the axiom `propext` only.
- `code/check_networkx.py` checks the theta graph and computes the best diameter-5 tree for n = 12 and n = 15. It also reproduces the paper's n = 12 values.
- `code/verify_trees_structural.py` is the referee's structural enumeration of diameter-5 trees.
- `code/scan_theta_family.py` compares theta graphs and theta-plus-leaf graphs with the best trees for n = 13..20.
- To run the authors' program, take `twoCenters/computeMaxWienerIndexGivenOrderAndRadius.cpp` from github.com/JorikJooken/maximizeTotalDistanceGivenOrderAndRadius and run it with arguments `15 3` (diameter 2·3−1 = 5). It prints 334.
- [`referee_report.md`](referee_report.md) is the independent referee report.

## How this was produced

A Gemini agent found the graph during a search, and Claude (Anthropic) verified and wrote it up. The checks were:
1. a Lean kernel check with an axiom audit;
2. an independent referee on a different agent, which rewrote all computations from scratch;
3. a line-by-line review plus a prior-art search.
