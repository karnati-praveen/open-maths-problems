# Lean 4 formalisation

`Conj38.lean` defines everything in the conjecture from the paper's definitions. That covers simplicial complex, pure, flag, without boundary, the dual U\*, dual pair, minimal elements, essential vertices, isomorphism of dual pairs, and the boundary of the (d+1)-dimensional cross-polytope.

It states the conjecture for **all** d as `Conj38` and proves

```lean
theorem conj38_false : ¬ Conj38
```

using the pentagonal bipyramid (d = 2, 7 vertices) and the dual pair (⟨15, 25, 46⟩, ⟨45, 126⟩).

The proof follows the hand proof in the main README:

1. Every hypothesis on D and the duality are finite computations, checked by `decide`.
2. In any octahedron image, the pairs 1′4′ and 2′4′ would have to be non-faces. So 4′ would be antipodal to both 1′ and 2′, which forces 1′ = 2′.

## Checking it

It was checked with Lean `v4.33.1` and Mathlib at commit `0df444a360eaa60ab8c11dca51a86af692955474`. That is the Mathlib pinned by google-deepmind/formal-conjectures at `9097e2f9`.

From inside any Lake project that depends on that Mathlib, run:

```
lake env lean path/to/Conj38.lean
```

The only output is the axiom report:

```
'conj38_false' depends on axioms: [propext, Classical.choice, Quot.sound]
```

These are Lean's three standard axioms. The file contains no `sorry`, `native_decide` or extra axioms.
