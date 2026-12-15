# Lean 4 modules for `BergerManiT3.H1_card_three`

Tested with `leanprover/lean4:v4.33.1` against the `formal-conjectures` / `open-math-agents` Mathlib environment.

## External dependency

`R4_T3_Grid.lean` imports `OMAReductions.R_arxiv_2304_14167_R4` (specifically `coprime_grid_pair_count`) from [lefttosolve2/open-math-agents PR #288335](https://github.com/lefttosolve2/open-math-agents/pull/288335), which in turn imports `OMAStatements.S_arxiv_2304_14167`.

## Build order

Once `OMAStatements.S_arxiv_2304_14167` and `OMAReductions.R_arxiv_2304_14167_R4` are built in the workspace:

1. `R4_T3_Poly.lean`
2. `R4_T3_Table.lean`
3. `R4_T3_Core.lean`
4. `R4_T3_Grid.lean`
5. `R4_T3_Trig.lean`
6. `R4_T3_Finite.lean`
7. `R4_T3_Tail.lean`
8. `Proof_R4_T3.lean`

`Proof_R4_T3.lean` ends with `#print axioms H1_card_three`, which outputs:

```
'BergerManiT3.H1_card_three' depends on axioms: [propext, Classical.choice, Quot.sound]
```
