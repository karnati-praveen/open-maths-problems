# A counterexample to the dual-pair conjecture of Olarte–Santos–Spreer–Stump

**Status: the conjecture is false (disproved here, d = 2; machine-checked in Lean 4 + Mathlib). The 7-vertex counterexample is the smallest possible. No earlier public refutation was found (searched 2026-12-02).**

## The conjecture

J. A. Olarte, F. Santos, J. Spreer, C. Stump, *The EKR property for flag pure simplicial complexes without boundary*,
J. Combin. Theory Ser. A **172** (2020) 105205, [doi:10.1016/j.jcta.2019.105205](https://doi.org/10.1016/j.jcta.2019.105205),
[arXiv:1710.02518](https://arxiv.org/abs/1710.02518).

It appears as Conjecture 4.5 in arXiv v1, Conjecture 3.8 in arXiv v2, and Conjecture 3.5 in the journal version:

> Let U = (U₁, U₂) be a dual pair in a d-dimensional flag simplicial complex without boundary D. Then, U is
> isomorphic to a dual pair in the boundary complex of the (d+1)-dimensional cross-polytope.

Definitions from the paper (Def. 2.1 and 2.3):

- A pure complex is *without boundary* if every non-maximal face lies in at least two facets.
- ⟨U⟩ is the set of faces of D that contain some member of U.
- The intersecting dual U\* is the set of faces of D that meet every member of U.
- (U₁, U₂) is a *dual pair* if U₁ = U₂\* and U₂ = U₁\*.
- The *essential vertices* are the vertices of the minimal elements.
- Two dual pairs are *isomorphic* if a bijection between their essential vertices maps minimal elements to minimal elements, up to swapping U₁ and U₂.

The authors proved the case d = 1 (Proposition 3.7: every dual pair in a flag graph appears in the 4-cycle). They proposed the general statement as the route to extending their pure-EKR theorem beyond dimension 3.

## The counterexample (d = 2)

Let **D** be the suspension of the 5-cycle 0–1–2–3–4–0 with apexes 5 and 6. Its facets are {i, i+1 mod 5, a} for a ∈ {5, 6}. D is the boundary of the pentagonal bipyramid: a flag 2-sphere, so it satisfies the hypotheses even under any stronger reading of "without boundary" (pseudomanifold, manifold, sphere, polytope boundary).

Take

    U₁ = ⟨ 15, 25, 46 ⟩        U₂ = ⟨ 45, 126 ⟩

**(U₁, U₂) is a dual pair in D.**

- *U₁\* = U₂.* Take a face that meets 15, 25 and 46.
  - If it contains 5, it cannot contain 6, because 5 and 6 are not adjacent. To meet 46 it must then contain 4, so it contains 45.
  - If it does not contain 5, it must contain 1 and 2, and meet 46. The candidate faces are 124 and 126. Of these only 126 is a face of D.
  
  So the minimal elements of U₁\* are 45 and 126.
- *U₂\* = U₁.* A face meeting both 45 and 126, which are disjoint, must contain an edge between {4, 5} and {1, 2, 6}. The only such edges in D are 46, 15 and 25.

**No dual pair in the octahedron is isomorphic to it.** Suppose φ maps the essential vertices {1, 2, 4, 5, 6} into the octahedron so that the minimal elements correspond. Write k for φ(k).

1. The edge 14 would meet both 45 and 126 but contain none of 15, 25, 46. So 14 would lie in U₂'\* but not in U₁', which contradicts U₂'\* = U₁'. Hence 14 is **not** an edge of the octahedron.
2. By the same argument, 24 is not an edge either.
3. But in the octahedron every vertex is non-adjacent to exactly one other vertex, its antipode. Vertex 4 cannot be non-adjacent to both 1 and 2. This is a contradiction.

Swapping U₁ and U₂ gives the same argument, because (U₂, U₁) is also a dual pair. ∎

(In D itself, 14 and 24 are non-edges, which is exactly what lets the pair exist there.)

**It is the smallest counterexample.** On at most 6 vertices, the only flag 2-complex without boundary is the octahedron itself. That was checked exhaustively over all 33,867 labelled graphs on 1–6 vertices, in `code/check_minimal_size.py`.

**It also shows up in higher dimensions.** D is a vertex link of the flag 3-sphere D ∗ S⁰ and an edge link of the flag 4-sphere D ∗ C₄. These are the settings where the paper's method would apply this conjecture.

## What this does and does not mean

- It **refutes** the dual-pair conjecture (Conj. 3.8 in arXiv v2, Conj. 3.5 in JCTA) already for d = 2.
- It does **not** affect the paper's proven results. Theorems 1.7 and 3.1 only use the d = 1 case, which is true.
- It does **not** settle the main pure-EKR conjecture, which is still open in dimension ≥ 4. It shows that extending the paper's dual-pair method to higher dimensions must handle dual pairs that do not come from the cross-polytope.

## Verification

| Check | Method | File |
|---|---|---|
| Direct check | Hypotheses on D; the duality; all 720 injective maps into the octahedron, both orientations; sanity cases | `code/check_counterexample.py` |
| Independent referee | Separate code: all 15,936 antichains of the octahedron, giving 256 ordered dual pairs in 14 isomorphism classes, none of this type; link realisations in a 3-sphere and a 4-sphere; loophole review against the paper's wording | `code/verify_counterexample.py`, `referee_report.md` |
| Minimality | Every graph on ≤ 6 vertices | `code/check_minimal_size.py` |
| Hand proof | Above, checked by two reviewers | — |
| Lean 4 kernel check | Definitions from the paper, the conjecture for all d, and `theorem conj38_false : ¬ Conj38`. It uses only the standard axioms (propext, Classical.choice, Quot.sound) | `lean/Conj38.lean`, `lean/README.md` |
| Prior art | arXiv v1/v2 and the JCTA text; citing works (OpenAlex, Semantic Scholar); author pages; MathOverflow, Math.SE, GitHub, lefttosolve, Open Problem Garden, MathDB, X | `prior_art.md` |

All scripts use only the Python standard library: `python code/<script>.py`.

Limits of the prior-art search: Google Scholar, GitHub code search and X could not be fully searched without signing in. If you know of an earlier refutation, please open an issue.

## How this was found

The counterexample turned up during a computer search on the pure-EKR conjecture in dimension 4. That search was done by AI agents (Gemini 4 Hydrogen), coordinated by Claude (Anthropic), with GPT-6.2 Sol doing the literature search. Each step was checked independently by a different agent, and the hand proof was checked by reading. Responsibility for any error is ours. Corrections are welcome.
