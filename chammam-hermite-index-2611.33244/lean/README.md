# Lean 4 certificate for λ = 5/2

`HermitePow5over2.lean` contains:
- `Gc`, the Hermite moments: (1/2)_j at index 2j and 0 at odd indices;
- `Mlist`, the claimed moments F_0..F_56 of H^{5/2};
- `c`, the integer coefficients of p.

It proves, by `decide +kernel`:
- `F_zero : F 0 = 1`;
- `ode_holds`: for every n < 56, the coefficient of t^n in G·F′ − λ·G′·F is 0. The coefficient of F_{n+1} in that identity is n+1 ≠ 0, so these identities determine F_1..F_56 uniquely as the coefficients of G^λ;
- `not_positive_certificate : Σ c_i c_j F(i+j) < 0`, i.e. ⟨H^{5/2}, p²⟩ < 0.

It was checked with Lean v4.33.1 and Mathlib at commit `0df444a360eaa60ab8c11dca51a86af692955474`, which is the one pinned by google-deepmind/formal-conjectures at `9097e2f9`. The check took about 25 s.

```
lake env lean path/to/HermitePow5over2.lean
'ode_holds' depends on axioms: [propext, Classical.choice, Quot.sound]
'not_positive_certificate' depends on axioms: [propext, Classical.choice, Quot.sound]
```
