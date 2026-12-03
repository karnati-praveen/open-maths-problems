# Lean 4 formalisation

`BStieltjes.lean` contains the following.

- `Bbin k` is Shankar's closed form C(3k,k) − 2C(3k,k−1) + C(3k,k−2) (Theorem 6.2). Out-of-range binomials are 0, which is the paper's convention.
- `theorem B_decomposition (k : ℕ) : Bbin k = C(3k+2,k)/9 + 8/9 · C(3k,k)/((k+1)(2k+1))` holds for every k.
- `theorem B_stieltjes_moment` takes as hypotheses:
  - probability measures ν₀ and ν₂ on ℝ, concentrated on [0, 27/4], with moments C(3k,k) and C(3k+2,k).

  These are exactly the Młotkowski–Penson measures ν(3,0) and ν(3,2) from arXiv:1309.0595. The theorem is not in Mathlib, so it enters as hypotheses, not as axioms.

  From these the theorem builds

      nuB ν₀ ν₂ = (1/9)·ν₂ + (8/9)·map (u,s,y) ↦ u·s²·y  (Unif[0,1] ⊗ Unif[0,1] ⊗ ν₀)

  and proves three things:
  - it is a probability measure;
  - it gives measure 0 to (−∞, 0);
  - for every k, ∫ x^k d(nuB) = Bbin k.

  So (B_k) is a Stieltjes moment sequence.

## Checking it

It was checked with Lean `v4.33.1` and Mathlib at commit `0df444a360eaa60ab8c11dca51a86af692955474`. That is the Mathlib pinned by google-deepmind/formal-conjectures at `9097e2f9`.

From inside any Lake project that depends on that Mathlib, run:

```
lake env lean path/to/BStieltjes.lean
```

The only output is the axiom report:

```
'B_decomposition' depends on axioms: [propext, Classical.choice, Quot.sound]
'B_stieltjes_moment' depends on axioms: [propext, Classical.choice, Quot.sound]
```
