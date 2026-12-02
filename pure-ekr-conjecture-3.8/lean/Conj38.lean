import Mathlib

/-!
# Counterexample to Conjecture 3.8 of Olarte–Santos–Spreer–Stump (2020)

Reference:
Olarte, Santos, Spreer, Stump,
"The EKR property for flag pure simplicial complexes without boundary",
JCTA 172 (2020) 105205, arXiv:1710.02518 (Conjecture 3.8 in arXiv v2).

We formalize the definitions of simplicial complex, pureness, without boundary,
flagness, dual family, dual pair, minimal faces, essential vertices, isomorphism
of dual pairs, and the boundary complex of the `(d+1)`-dimensional cross-polytope,
and prove that Conjecture 3.8 is false via the `d = 2`, `n = 7` pentagonal
bipyramid counterexample.
-/

section Definitions

/-- A simplicial complex on `Fin n` is a nonempty, down-closed family of
subsets of `Fin n`. (In particular, it contains `∅` and `{v}` for every
vertex `v` appearing in some face.) -/
def IsSimplicialComplex {n : ℕ} (D : Finset (Finset (Fin n))) : Prop :=
  D.Nonempty ∧ ∀ F ∈ D, ∀ G ⊆ F, G ∈ D

instance {n : ℕ} (D : Finset (Finset (Fin n))) : Decidable (IsSimplicialComplex D) :=
  inferInstanceAs (Decidable (D.Nonempty ∧ ∀ F ∈ D, ∀ G ⊆ F, G ∈ D))

/-- A face `F ∈ D` is a facet (maximal face) if no strictly larger face in `D`
contains `F`. -/
def IsFacet {n : ℕ} (D : Finset (Finset (Fin n))) (F : Finset (Fin n)) : Prop :=
  F ∈ D ∧ ∀ G ∈ D, F ⊆ G → G = F

instance {n : ℕ} (D : Finset (Finset (Fin n))) (F : Finset (Fin n)) :
    Decidable (IsFacet D F) :=
  inferInstanceAs (Decidable (F ∈ D ∧ ∀ G ∈ D, F ⊆ G → G = F))

/-- `D` is pure `d`-dimensional if every face in `D` is contained in a facet
of cardinality `d + 1`. -/
def IsPure {n : ℕ} (d : ℕ) (D : Finset (Finset (Fin n))) : Prop :=
  ∀ F ∈ D, ∃ G ∈ D, F ⊆ G ∧ IsFacet D G ∧ G.card = d + 1

instance {n : ℕ} (d : ℕ) (D : Finset (Finset (Fin n))) : Decidable (IsPure d D) :=
  inferInstanceAs (Decidable (∀ F ∈ D, ∃ G ∈ D, F ⊆ G ∧ IsFacet D G ∧ G.card = d + 1))

/-- `D` is without boundary if every non-maximal face lies in at least two
distinct facets. -/
def WithoutBoundary {n : ℕ} (D : Finset (Finset (Fin n))) : Prop :=
  ∀ F ∈ D, ¬ IsFacet D F →
    ∃ G₁ ∈ D, ∃ G₂ ∈ D, G₁ ≠ G₂ ∧ IsFacet D G₁ ∧ IsFacet D G₂ ∧ F ⊆ G₁ ∧ F ⊆ G₂

instance {n : ℕ} (D : Finset (Finset (Fin n))) : Decidable (WithoutBoundary D) :=
  inferInstanceAs (Decidable (∀ F ∈ D, ¬ IsFacet D F →
    ∃ G₁ ∈ D, ∃ G₂ ∈ D, G₁ ≠ G₂ ∧ IsFacet D G₁ ∧ IsFacet D G₂ ∧ F ⊆ G₁ ∧ F ⊆ G₂))

/-- `D` is a flag complex if every set of vertices of `D` that is pairwise
adjacent in the 1-skeleton of `D` is a face of `D`.
Note: requiring `{x, y} ∈ D` for all `x, y ∈ S` (including `x = y`) ensures
both that every `x ∈ S` is a vertex of `D` (`{x} ∈ D`) and that every
distinct pair in `S` forms an edge in `D`. -/
def IsFlag {n : ℕ} (D : Finset (Finset (Fin n))) : Prop :=
  ∀ S : Finset (Fin n), (∀ x ∈ S, ∀ y ∈ S, ({x, y} : Finset (Fin n)) ∈ D) → S ∈ D

instance {n : ℕ} (D : Finset (Finset (Fin n))) : Decidable (IsFlag D) :=
  inferInstanceAs (Decidable
    (∀ S : Finset (Fin n), (∀ x ∈ S, ∀ y ∈ S, ({x, y} : Finset (Fin n)) ∈ D) → S ∈ D))

/-- The dual family `U*` of `U` in `D` consists of all faces of `D` that
have nonempty intersection with every member of `U`. -/
def dual {n : ℕ} (D U : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  D.filter (fun F => ∀ G ∈ U, (F ∩ G).Nonempty)

/-- `(U1, U2)` is a dual pair in `D` if `U1 = U2*` and `U2 = U1*`. -/
def IsDualPair {n : ℕ} (D U1 U2 : Finset (Finset (Fin n))) : Prop :=
  U1 = dual D U2 ∧ U2 = dual D U1

instance {n : ℕ} (D U1 U2 : Finset (Finset (Fin n))) : Decidable (IsDualPair D U1 U2) :=
  inferInstanceAs (Decidable (U1 = dual D U2 ∧ U2 = dual D U1))

/-- The inclusion-minimal members of a family `U`. -/
def minimals {n : ℕ} (U : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  U.filter (fun F => ∀ G ∈ U, G ⊆ F → G = F)

/-- The essential vertices of `(U1, U2)` are the vertices occurring in
`min(U1) ∪ min(U2)`. -/
def essentialVertices {n : ℕ} (U1 U2 : Finset (Finset (Fin n))) : Finset (Fin n) :=
  (minimals U1 ∪ minimals U2).biUnion id

/-- Directed isomorphism of dual pairs: a map `f : Fin n → Fin m` injective on
the essential vertices of `(U1, U2)` whose induced image map sends `min(U1)`
onto `min(V1)` and `min(U2)` onto `min(V2)`. -/
def IsoDir {n m : ℕ} (U1 U2 : Finset (Finset (Fin n)))
    (V1 V2 : Finset (Finset (Fin m))) : Prop :=
  ∃ f : Fin n → Fin m,
    Set.InjOn f (essentialVertices U1 U2) ∧
    (minimals U1).image (Finset.image f) = minimals V1 ∧
    (minimals U2).image (Finset.image f) = minimals V2

/-- Two dual pairs `(U1, U2)` and `(V1, V2)` are isomorphic if there is a
directed isomorphism from `(U1, U2)` to `(V1, V2)` or to `(V2, V1)`. -/
def Iso {n m : ℕ} (U1 U2 : Finset (Finset (Fin n)))
    (V1 V2 : Finset (Finset (Fin m))) : Prop :=
  IsoDir U1 U2 V1 V2 ∨ IsoDir U1 U2 V2 V1

/-- Two vertices `i, j : Fin (2 * (d + 1))` are antipodal if `i ≠ j` and
`i.val % (d + 1) = j.val % (d + 1)`. -/
def antipodal (d : ℕ) (i j : Fin (2 * (d + 1))) : Prop :=
  i ≠ j ∧ i.val % (d + 1) = j.val % (d + 1)

instance (d : ℕ) (i j : Fin (2 * (d + 1))) : Decidable (antipodal d i j) :=
  inferInstanceAs (Decidable (i ≠ j ∧ i.val % (d + 1) = j.val % (d + 1)))

/-- The boundary complex of the `(d+1)`-dimensional cross-polytope on
`Fin (2 * (d + 1))`: faces are vertex sets containing no antipodal pair. -/
def crossPolytope (d : ℕ) : Finset (Finset (Fin (2 * (d + 1)))) :=
  (Finset.univ : Finset (Finset (Fin (2 * (d + 1))))).filter
    (fun S => ∀ i ∈ S, ∀ j ∈ S, ¬ antipodal d i j)

/-- Conjecture 3.8 of Olarte–Santos–Spreer–Stump (arXiv:1710.02518 v2). -/
def Conj38 : Prop :=
  ∀ (d n : ℕ) (D : Finset (Finset (Fin n))),
    IsSimplicialComplex D → IsPure d D → WithoutBoundary D → IsFlag D →
    ∀ U1 U2, IsDualPair D U1 U2 →
    ∃ V1 V2, IsDualPair (crossPolytope d) V1 V2 ∧ Iso U1 U2 V1 V2

end Definitions

section Counterexample

/-- The 10 facets of the pentagonal bipyramid on `Fin 7` (5-cycle `0-1-2-3-4-0`
with apexes `5` and `6`). -/
def bipyramidFacets : Finset (Finset (Fin 7)) :=
  { {0, 1, 5}, {1, 2, 5}, {2, 3, 5}, {3, 4, 5}, {4, 0, 5},
    {0, 1, 6}, {1, 2, 6}, {2, 3, 6}, {3, 4, 6}, {4, 0, 6} }

/-- The boundary complex `D` of the pentagonal bipyramid. -/
def bipyramid : Finset (Finset (Fin 7)) :=
  bipyramidFacets.biUnion Finset.powerset

/-- First family `U1` of the counterexample dual pair. -/
def U1_bip : Finset (Finset (Fin 7)) :=
  bipyramid.filter (fun F =>
    ({1, 5} : Finset (Fin 7)) ⊆ F ∨
    ({2, 5} : Finset (Fin 7)) ⊆ F ∨
    ({4, 6} : Finset (Fin 7)) ⊆ F)

/-- Second family `U2` of the counterexample dual pair. -/
def U2_bip : Finset (Finset (Fin 7)) :=
  bipyramid.filter (fun F =>
    ({4, 5} : Finset (Fin 7)) ⊆ F ∨
    ({1, 2, 6} : Finset (Fin 7)) ⊆ F)

lemma mem_bipyramid_iff {F : Finset (Fin 7)} :
    F ∈ bipyramid ↔ ∃ G ∈ bipyramidFacets, F ⊆ G := by
  simp [bipyramid]

lemma facet_card_three {G : Finset (Fin 7)} (hG : G ∈ bipyramidFacets) :
    G.card = 3 := by
  simp only [bipyramidFacets, Finset.mem_insert, Finset.mem_singleton] at hG
  rcases hG with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

lemma bipyramid_card_le_three {F : Finset (Fin 7)} (hF : F ∈ bipyramid) :
    F.card ≤ 3 := by
  rw [mem_bipyramid_iff] at hF
  rcases hF with ⟨G, hG, hFG⟩
  exact (Finset.card_le_card hFG).trans (facet_card_three hG).le

lemma bipyramidFacet_mem_bipyramid {G : Finset (Fin 7)} (hG : G ∈ bipyramidFacets) :
    G ∈ bipyramid :=
  mem_bipyramid_iff.mpr ⟨G, hG, Finset.Subset.refl G⟩

lemma bipyramidFacet_isFacet {G : Finset (Fin 7)} (hG : G ∈ bipyramidFacets) :
    IsFacet bipyramid G := by
  refine ⟨bipyramidFacet_mem_bipyramid hG, fun H hH hGH => ?_⟩
  have h1 : G.card = 3 := facet_card_three hG
  have h2 : H.card ≤ 3 := bipyramid_card_le_three hH
  exact (Finset.eq_of_subset_of_card_le hGH (by omega)).symm

lemma bipyramid_isSimplicialComplex : IsSimplicialComplex bipyramid := by
  refine ⟨⟨∅, mem_bipyramid_iff.mpr ⟨{0, 1, 5}, by simp [bipyramidFacets], Finset.empty_subset _⟩⟩, ?_⟩
  intro F hF G hGF
  rw [mem_bipyramid_iff] at hF ⊢
  rcases hF with ⟨H, hH, hFH⟩
  exact ⟨H, hH, hGF.trans hFH⟩

lemma bipyramid_isPure : IsPure 2 bipyramid := by
  intro F hF
  rw [mem_bipyramid_iff] at hF
  rcases hF with ⟨G, hG, hFG⟩
  exact ⟨G, bipyramidFacet_mem_bipyramid hG, hFG, bipyramidFacet_isFacet hG, facet_card_three hG⟩

lemma bipyramid_withoutBoundary : WithoutBoundary bipyramid := by
  intro F hF hnot
  rw [mem_bipyramid_iff] at hF
  rcases hF with ⟨G, hG, hFG⟩
  have hne : F ≠ G := by
    intro hEq
    subst hEq
    exact hnot (bipyramidFacet_isFacet hG)
  have hcard : F.card ≤ 2 := by
    have hss : F ⊂ G := Finset.ssubset_iff_subset_ne.mpr ⟨hFG, hne⟩
    have hlt := Finset.card_lt_card hss
    have hc := facet_card_three hG
    omega
  -- Any face of cardinality ≤ 2 in a facet `G` has another facet `G' ≠ G` containing it.
  -- Rather than case-splitting on `F`, we check for each of the 10 facets `G` and each
  -- proper subset `F ⊂ G` (there are 7 proper subsets per facet, 70 total).
  have h_all : ∀ G ∈ bipyramidFacets, ∀ F : Finset (Fin 7), F ⊆ G → F ≠ G →
      ∃ G' ∈ bipyramidFacets, G' ≠ G ∧ F ⊆ G' := by
    intro G' hG' F' hFG' hne'
    have aux : ∀ {a b c : Fin 7} {G1 G2 G3 : Finset (Fin 7)},
        G1 ∈ bipyramidFacets → G1 ≠ ({a, b, c} : Finset (Fin 7)) → ({b, c} : Finset (Fin 7)) ⊆ G1 →
        G2 ∈ bipyramidFacets → G2 ≠ ({a, b, c} : Finset (Fin 7)) → ({a, c} : Finset (Fin 7)) ⊆ G2 →
        G3 ∈ bipyramidFacets → G3 ≠ ({a, b, c} : Finset (Fin 7)) → ({a, b} : Finset (Fin 7)) ⊆ G3 →
        F' ⊆ ({a, b, c} : Finset (Fin 7)) → F' ≠ ({a, b, c} : Finset (Fin 7)) →
        ∃ G'' ∈ bipyramidFacets, G'' ≠ ({a, b, c} : Finset (Fin 7)) ∧ F' ⊆ G'' := by
      intro a b c G1 G2 G3 h1 hn1 hs1 h2 hn2 hs2 h3 hn3 hs3 hsub hne''
      by_cases ha : a ∈ F'
      · by_cases hb : b ∈ F'
        · by_cases hc : c ∈ F'
          · exact absurd (Finset.Subset.antisymm hsub (fun z hz => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl | rfl <;> assumption)) hne''
          · exact ⟨G3, h3, hn3, fun z hz => by
              have hz' := hsub hz
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz'
              rcases hz' with rfl | rfl | rfl
              · exact hs3 (by simp)
              · exact hs3 (by simp)
              · exact absurd hz hc⟩
        · exact ⟨G2, h2, hn2, fun z hz => by
            have hz' := hsub hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz'
            rcases hz' with rfl | rfl | rfl
            · exact hs2 (by simp)
            · exact absurd hz hb
            · exact hs2 (by simp)⟩
      · exact ⟨G1, h1, hn1, fun z hz => by
          have hz' := hsub hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz'
          rcases hz' with rfl | rfl | rfl
          · exact absurd hz ha
          · exact hs1 (by simp)
          · exact hs1 (by simp)⟩
    simp only [bipyramidFacets, Finset.mem_insert, Finset.mem_singleton] at hG'
    rcases hG' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact aux (G1 := {1, 2, 5}) (G2 := {4, 0, 5}) (G3 := {0, 1, 6})
        (by simp [bipyramidFacets]) (by decide) (by decide)
        (by simp [bipyramidFacets]) (by decide) (by decide)
        (by simp [bipyramidFacets]) (by decide) (by decide) hFG' hne'
    · exact aux (G1 := {2, 3, 5}) (G2 := {0, 1, 5}) (G3 := {1, 2, 6})
        (by simp [bipyramidFacets]) (by decide) (by decide)
        (by simp [bipyramidFacets]) (by decide) (by decide)
        (by simp [bipyramidFacets]) (by decide) (by decide) hFG' hne'
    · exact aux (G1 := {3, 4, 5}) (G2 := {1, 2, 5}) (G3 := {2, 3, 6})
        (by simp [bipyramidFacets]) (by decide) (by decide)
        (by simp [bipyramidFacets]) (by decide) (by decide)
        (by simp [bipyramidFacets]) (by decide) (by decide) hFG' hne'
    · exact aux (G1 := {4, 0, 5}) (G2 := {2, 3, 5}) (G3 := {3, 4, 6})
        (by simp [bipyramidFacets]) (by decide) (by decide)
        (by simp [bipyramidFacets]) (by decide) (by decide)
        (by simp [bipyramidFacets]) (by decide) (by decide) hFG' hne'
    · exact aux (G1 := {0, 1, 5}) (G2 := {3, 4, 5}) (G3 := {4, 0, 6})
        (by simp [bipyramidFacets]) (by decide) (by decide)
        (by simp [bipyramidFacets]) (by decide) (by decide)
        (by simp [bipyramidFacets]) (by decide) (by decide) hFG' hne'
    · exact aux (G1 := {1, 2, 6}) (G2 := {4, 0, 6}) (G3 := {0, 1, 5})
        (by simp [bipyramidFacets]) (by decide) (by decide)
        (by simp [bipyramidFacets]) (by decide) (by decide)
        (by simp [bipyramidFacets]) (by decide) (by decide) hFG' hne'
    · exact aux (G1 := {2, 3, 6}) (G2 := {0, 1, 6}) (G3 := {1, 2, 5})
        (by simp [bipyramidFacets]) (by decide) (by decide)
        (by simp [bipyramidFacets]) (by decide) (by decide)
        (by simp [bipyramidFacets]) (by decide) (by decide) hFG' hne'
    · exact aux (G1 := {3, 4, 6}) (G2 := {1, 2, 6}) (G3 := {2, 3, 5})
        (by simp [bipyramidFacets]) (by decide) (by decide)
        (by simp [bipyramidFacets]) (by decide) (by decide)
        (by simp [bipyramidFacets]) (by decide) (by decide) hFG' hne'
    · exact aux (G1 := {4, 0, 6}) (G2 := {2, 3, 6}) (G3 := {3, 4, 5})
        (by simp [bipyramidFacets]) (by decide) (by decide)
        (by simp [bipyramidFacets]) (by decide) (by decide)
        (by simp [bipyramidFacets]) (by decide) (by decide) hFG' hne'
    · exact aux (G1 := {0, 1, 6}) (G2 := {3, 4, 6}) (G3 := {4, 0, 5})
        (by simp [bipyramidFacets]) (by decide) (by decide)
        (by simp [bipyramidFacets]) (by decide) (by decide)
        (by simp [bipyramidFacets]) (by decide) (by decide) hFG' hne'
  rcases h_all G hG F hFG hne with ⟨G', hG', hGne, hFG'⟩
  exact ⟨G, bipyramidFacet_mem_bipyramid hG, G', bipyramidFacet_mem_bipyramid hG',
    hGne.symm, bipyramidFacet_isFacet hG, bipyramidFacet_isFacet hG', hFG, hFG'⟩

lemma bipyramid_no_56 (S : Finset (Fin 7))
    (h : ∀ x ∈ S, ∀ y ∈ S, ({x, y} : Finset (Fin 7)) ∈ bipyramid) :
    ¬ ((5 : Fin 7) ∈ S ∧ (6 : Fin 7) ∈ S) := by
  rintro ⟨h5, h6⟩
  have hmem := h 5 h5 6 h6
  rw [mem_bipyramid_iff] at hmem
  rcases hmem with ⟨G, hG, hsub⟩
  simp only [bipyramidFacets, Finset.mem_insert, Finset.mem_singleton] at hG
  rcases hG with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    revert hsub <;> decide

lemma bipyramid_pair_mem {x y : Fin 7} :
    ({x, y} : Finset (Fin 7)) ∈ bipyramid ↔
      ∃ G ∈ bipyramidFacets, x ∈ G ∧ y ∈ G := by
  rw [mem_bipyramid_iff]
  constructor
  · rintro ⟨G, hG, hsub⟩
    exact ⟨G, hG, hsub (by simp), hsub (by simp)⟩
  · rintro ⟨G, hG, hx, hy⟩
    refine ⟨G, hG, ?_⟩
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption

lemma bipyramid_isFlag : IsFlag bipyramid := by
  intro S h
  -- First, `S` cannot contain both `5` and `6`.
  have h56 := bipyramid_no_56 S h
  -- Also, if `x, y ∈ S ∩ {0,1,2,3,4}`, then `{x, y}` is in some facet, so `(x, y)` is an edge of the 5-cycle.
  -- In fact, `S \ {5, 6}` is a clique of the 5-cycle, so it lies in `{i, i+1}` for some `i < 5`.
  -- Let's check directly: for each `x ∈ S`, `x` is in `Fin 7`; if `S` has no non-adjacent pair,
  -- we can find a facet containing `S` by checking which elements of `{0,1,2,3,4}` are in `S`.
  have hpair : ∀ x ∈ S, ∀ y ∈ S, ∃ G ∈ bipyramidFacets, x ∈ G ∧ y ∈ G :=
    fun x hx y hy => bipyramid_pair_mem.mp (h x hx y hy)
  -- Helper: no non-adjacent pair from `{0,1,2,3,4}` is in `S`.
  have no_nonadj : ∀ x y : Fin 7, x ∈ S → y ∈ S →
      ¬ ((x = 0 ∧ y = 2) ∨ (x = 0 ∧ y = 3) ∨ (x = 1 ∧ y = 3) ∨
         (x = 1 ∧ y = 4) ∨ (x = 2 ∧ y = 4)) := by
    intro x y hx hy hbad
    rcases hpair x hx y hy with ⟨G, hG, hxG, hyG⟩
    simp only [bipyramidFacets, Finset.mem_insert, Finset.mem_singleton] at hG
    rcases hbad with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hG with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      revert hxG hyG <;> decide
  rw [mem_bipyramid_iff]
  by_cases h5 : (5 : Fin 7) ∈ S
  · have h6 : (6 : Fin 7) ∉ S := fun h6 => h56 ⟨h5, h6⟩
    -- Either `S ⊆ {0,1,5}`, `{1,2,5}`, `{2,3,5}`, `{3,4,5}`, or `{4,0,5}`.
    by_cases h0 : (0 : Fin 7) ∈ S
    · have h2 : (2 : Fin 7) ∉ S := fun h2 => no_nonadj 0 2 h0 h2 (Or.inl ⟨rfl, rfl⟩)
      have h3 : (3 : Fin 7) ∉ S := fun h3 => no_nonadj 0 3 h0 h3 (Or.inr (Or.inl ⟨rfl, rfl⟩))
      by_cases h1 : (1 : Fin 7) ∈ S
      · have h4 : (4 : Fin 7) ∉ S := fun h4 => no_nonadj 1 4 h1 h4 (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
        refine ⟨{0, 1, 5}, by simp [bipyramidFacets], fun z hz => ?_⟩
        fin_cases z <;> simp_all
      · refine ⟨{4, 0, 5}, by simp [bipyramidFacets], fun z hz => ?_⟩
        fin_cases z <;> simp_all
    · by_cases h1 : (1 : Fin 7) ∈ S
      · have h3 : (3 : Fin 7) ∉ S := fun h3 => no_nonadj 1 3 h1 h3 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
        have h4 : (4 : Fin 7) ∉ S := fun h4 => no_nonadj 1 4 h1 h4 (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
        refine ⟨{1, 2, 5}, by simp [bipyramidFacets], fun z hz => ?_⟩
        fin_cases z <;> simp_all
      · by_cases h2 : (2 : Fin 7) ∈ S
        · have h4 : (4 : Fin 7) ∉ S := fun h4 => no_nonadj 2 4 h2 h4 (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))
          refine ⟨{2, 3, 5}, by simp [bipyramidFacets], fun z hz => ?_⟩
          fin_cases z <;> simp_all
        · refine ⟨{3, 4, 5}, by simp [bipyramidFacets], fun z hz => ?_⟩
          fin_cases z <;> simp_all
  · -- `5 ∉ S`: same case split using facets with `6`.
    by_cases h0 : (0 : Fin 7) ∈ S
    · have h2 : (2 : Fin 7) ∉ S := fun h2 => no_nonadj 0 2 h0 h2 (Or.inl ⟨rfl, rfl⟩)
      have h3 : (3 : Fin 7) ∉ S := fun h3 => no_nonadj 0 3 h0 h3 (Or.inr (Or.inl ⟨rfl, rfl⟩))
      by_cases h1 : (1 : Fin 7) ∈ S
      · have h4 : (4 : Fin 7) ∉ S := fun h4 => no_nonadj 1 4 h1 h4 (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
        refine ⟨{0, 1, 6}, by simp [bipyramidFacets], fun z hz => ?_⟩
        fin_cases z <;> simp_all
      · refine ⟨{4, 0, 6}, by simp [bipyramidFacets], fun z hz => ?_⟩
        fin_cases z <;> simp_all
    · by_cases h1 : (1 : Fin 7) ∈ S
      · have h3 : (3 : Fin 7) ∉ S := fun h3 => no_nonadj 1 3 h1 h3 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
        have h4 : (4 : Fin 7) ∉ S := fun h4 => no_nonadj 1 4 h1 h4 (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
        refine ⟨{1, 2, 6}, by simp [bipyramidFacets], fun z hz => ?_⟩
        fin_cases z <;> simp_all
      · by_cases h2 : (2 : Fin 7) ∈ S
        · have h4 : (4 : Fin 7) ∉ S := fun h4 => no_nonadj 2 4 h2 h4 (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))
          refine ⟨{2, 3, 6}, by simp [bipyramidFacets], fun z hz => ?_⟩
          fin_cases z <;> simp_all
        · refine ⟨{3, 4, 6}, by simp [bipyramidFacets], fun z hz => ?_⟩
          fin_cases z <;> simp_all

lemma bip_15_mem : ({1, 5} : Finset (Fin 7)) ∈ U1_bip := by
  simp only [U1_bip, Finset.mem_filter, mem_bipyramid_iff]
  exact ⟨⟨{0, 1, 5}, by simp [bipyramidFacets], by decide⟩, Or.inl (Finset.Subset.refl _)⟩

lemma bip_25_mem : ({2, 5} : Finset (Fin 7)) ∈ U1_bip := by
  simp only [U1_bip, Finset.mem_filter, mem_bipyramid_iff]
  exact ⟨⟨{1, 2, 5}, by simp [bipyramidFacets], by decide⟩, Or.inr (Or.inl (Finset.Subset.refl _))⟩

lemma bip_46_mem : ({4, 6} : Finset (Fin 7)) ∈ U1_bip := by
  simp only [U1_bip, Finset.mem_filter, mem_bipyramid_iff]
  exact ⟨⟨{3, 4, 6}, by simp [bipyramidFacets], by decide⟩, Or.inr (Or.inr (Finset.Subset.refl _))⟩

lemma bip_45_mem : ({4, 5} : Finset (Fin 7)) ∈ U2_bip := by
  simp only [U2_bip, Finset.mem_filter, mem_bipyramid_iff]
  exact ⟨⟨{3, 4, 5}, by simp [bipyramidFacets], by decide⟩, Or.inl (Finset.Subset.refl _)⟩

lemma bip_126_mem : ({1, 2, 6} : Finset (Fin 7)) ∈ U2_bip := by
  simp only [U2_bip, Finset.mem_filter, mem_bipyramid_iff]
  exact ⟨⟨{1, 2, 6}, by simp [bipyramidFacets], by decide⟩, Or.inr (Finset.Subset.refl _)⟩

lemma bip_no_41 {F : Finset (Fin 7)} (hF : F ∈ bipyramid) (h4 : (4 : Fin 7) ∈ F) :
    (1 : Fin 7) ∉ F := by
  intro h1
  rw [mem_bipyramid_iff] at hF
  rcases hF with ⟨G, hG, hsub⟩
  have h4G := hsub h4
  have h1G := hsub h1
  simp only [bipyramidFacets, Finset.mem_insert, Finset.mem_singleton] at hG
  rcases hG with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    revert h4G h1G <;> decide

lemma bip_no_42 {F : Finset (Fin 7)} (hF : F ∈ bipyramid) (h4 : (4 : Fin 7) ∈ F) :
    (2 : Fin 7) ∉ F := by
  intro h2
  rw [mem_bipyramid_iff] at hF
  rcases hF with ⟨G, hG, hsub⟩
  have h4G := hsub h4
  have h2G := hsub h2
  simp only [bipyramidFacets, Finset.mem_insert, Finset.mem_singleton] at hG
  rcases hG with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    revert h4G h2G <;> decide

lemma bip_no_56 {F : Finset (Fin 7)} (hF : F ∈ bipyramid) (h5 : (5 : Fin 7) ∈ F) :
    (6 : Fin 7) ∉ F := by
  intro h6
  rw [mem_bipyramid_iff] at hF
  rcases hF with ⟨G, hG, hsub⟩
  have h5G := hsub h5
  have h6G := hsub h6
  simp only [bipyramidFacets, Finset.mem_insert, Finset.mem_singleton] at hG
  rcases hG with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    revert h5G h6G <;> decide

lemma bip_isDualPair : IsDualPair bipyramid U1_bip U2_bip := by
  constructor
  · ext F
    simp only [dual, U1_bip, Finset.mem_filter]
    constructor
    · rintro ⟨hF, hsub⟩
      refine ⟨hF, fun G hG => ?_⟩
      simp only [U2_bip, Finset.mem_filter] at hG
      rcases hG.2 with h45 | h126
      · rcases hsub with h15 | h25 | h46
        · exact ⟨5, Finset.mem_inter.mpr ⟨h15 (by simp), h45 (by simp)⟩⟩
        · exact ⟨5, Finset.mem_inter.mpr ⟨h25 (by simp), h45 (by simp)⟩⟩
        · exact ⟨4, Finset.mem_inter.mpr ⟨h46 (by simp), h45 (by simp)⟩⟩
      · rcases hsub with h15 | h25 | h46
        · exact ⟨1, Finset.mem_inter.mpr ⟨h15 (by simp), h126 (by simp)⟩⟩
        · exact ⟨2, Finset.mem_inter.mpr ⟨h25 (by simp), h126 (by simp)⟩⟩
        · exact ⟨6, Finset.mem_inter.mpr ⟨h46 (by simp), h126 (by simp)⟩⟩
    · rintro ⟨hF, hmeet⟩
      refine ⟨hF, ?_⟩
      have m45 := hmeet {4, 5} bip_45_mem
      have m126 := hmeet {1, 2, 6} bip_126_mem
      by_cases h5 : (5 : Fin 7) ∈ F
      · have h6 : (6 : Fin 7) ∉ F := bip_no_56 hF h5
        rcases m126 with ⟨x, hx⟩
        rw [Finset.mem_inter] at hx
        have hx126 := hx.2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx126
        rcases hx126 with rfl | rfl | rfl
        · exact Or.inl (fun z hz => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl <;> [exact hx.1; exact h5])
        · exact Or.inr (Or.inl (fun z hz => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl <;> [exact hx.1; exact h5]))
        · exact absurd hx.1 h6
      · rcases m45 with ⟨x, hx⟩
        rw [Finset.mem_inter] at hx
        have hx45 := hx.2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx45
        rcases hx45 with rfl | rfl
        · have h4 : (4 : Fin 7) ∈ F := hx.1
          rcases m126 with ⟨y, hy⟩
          rw [Finset.mem_inter] at hy
          have hy126 := hy.2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy126
          rcases hy126 with rfl | rfl | rfl
          · exact absurd hy.1 (bip_no_41 hF h4)
          · exact absurd hy.1 (bip_no_42 hF h4)
          · exact Or.inr (Or.inr (fun z hz => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl <;> [exact h4; exact hy.1]))
        · exact absurd hx.1 h5
  · ext F
    simp only [dual, U2_bip, Finset.mem_filter]
    constructor
    · rintro ⟨hF, hsub⟩
      refine ⟨hF, fun G hG => ?_⟩
      simp only [U1_bip, Finset.mem_filter] at hG
      rcases hG.2 with h15 | h25 | h46
      · rcases hsub with h45 | h126
        · exact ⟨5, Finset.mem_inter.mpr ⟨h45 (by simp), h15 (by simp)⟩⟩
        · exact ⟨1, Finset.mem_inter.mpr ⟨h126 (by simp), h15 (by simp)⟩⟩
      · rcases hsub with h45 | h126
        · exact ⟨5, Finset.mem_inter.mpr ⟨h45 (by simp), h25 (by simp)⟩⟩
        · exact ⟨2, Finset.mem_inter.mpr ⟨h126 (by simp), h25 (by simp)⟩⟩
      · rcases hsub with h45 | h126
        · exact ⟨4, Finset.mem_inter.mpr ⟨h45 (by simp), h46 (by simp)⟩⟩
        · exact ⟨6, Finset.mem_inter.mpr ⟨h126 (by simp), h46 (by simp)⟩⟩
    · rintro ⟨hF, hmeet⟩
      refine ⟨hF, ?_⟩
      have m15 := hmeet {1, 5} bip_15_mem
      have m25 := hmeet {2, 5} bip_25_mem
      have m46 := hmeet {4, 6} bip_46_mem
      by_cases h5 : (5 : Fin 7) ∈ F
      · have h6 : (6 : Fin 7) ∉ F := bip_no_56 hF h5
        rcases m46 with ⟨x, hx⟩
        rw [Finset.mem_inter] at hx
        have hx46 := hx.2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx46
        rcases hx46 with rfl | rfl
        · exact Or.inl (fun z hz => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl <;> [exact hx.1; exact h5])
        · exact absurd hx.1 h6
      · rcases m15 with ⟨x, hx⟩
        rw [Finset.mem_inter] at hx
        have hx15 := hx.2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx15
        rcases hx15 with rfl | rfl
        · have h1 : (1 : Fin 7) ∈ F := hx.1
          rcases m25 with ⟨y, hy⟩
          rw [Finset.mem_inter] at hy
          have hy25 := hy.2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy25
          rcases hy25 with rfl | rfl
          · have h2 : (2 : Fin 7) ∈ F := hy.1
            rcases m46 with ⟨z, hz⟩
            rw [Finset.mem_inter] at hz
            have hz46 := hz.2
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz46
            rcases hz46 with rfl | rfl
            · exact absurd h1 (bip_no_41 hF hz.1)
            · exact Or.inr (fun w hw => by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hw
                rcases hw with rfl | rfl | rfl <;> [exact h1; exact h2; exact hz.1])
          · exact absurd hy.1 h5
        · exact absurd hx.1 h5

lemma min_U1_bip :
    minimals U1_bip = { {1, 5}, {2, 5}, {4, 6} } := by
  ext F
  simp only [minimals, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hF, hmin⟩
    have hF' := hF
    simp only [U1_bip, Finset.mem_filter] at hF'
    rcases hF'.2 with h15 | h25 | h46
    · exact Or.inl (hmin {1, 5} bip_15_mem h15).symm
    · exact Or.inr (Or.inl (hmin {2, 5} bip_25_mem h25).symm)
    · exact Or.inr (Or.inr (hmin {4, 6} bip_46_mem h46).symm)
  · rintro (rfl | rfl | rfl)
    · refine ⟨bip_15_mem, fun G hG hsub => ?_⟩
      simp only [U1_bip, Finset.mem_filter] at hG
      rcases hG.2 with h15 | h25 | h46
      · exact Finset.Subset.antisymm hsub h15
      · have h := hsub (h25 (show (2 : Fin 7) ∈ ({2, 5} : Finset (Fin 7)) by simp)); simp at h
      · have h := hsub (h46 (show (4 : Fin 7) ∈ ({4, 6} : Finset (Fin 7)) by simp)); simp at h
    · refine ⟨bip_25_mem, fun G hG hsub => ?_⟩
      simp only [U1_bip, Finset.mem_filter] at hG
      rcases hG.2 with h15 | h25 | h46
      · have h := hsub (h15 (show (1 : Fin 7) ∈ ({1, 5} : Finset (Fin 7)) by simp)); simp at h
      · exact Finset.Subset.antisymm hsub h25
      · have h := hsub (h46 (show (4 : Fin 7) ∈ ({4, 6} : Finset (Fin 7)) by simp)); simp at h
    · refine ⟨bip_46_mem, fun G hG hsub => ?_⟩
      simp only [U1_bip, Finset.mem_filter] at hG
      rcases hG.2 with h15 | h25 | h46
      · have h := hsub (h15 (show (1 : Fin 7) ∈ ({1, 5} : Finset (Fin 7)) by simp)); simp at h
      · have h := hsub (h25 (show (2 : Fin 7) ∈ ({2, 5} : Finset (Fin 7)) by simp)); simp at h
      · exact Finset.Subset.antisymm hsub h46

lemma min_U2_bip :
    minimals U2_bip = { {4, 5}, {1, 2, 6} } := by
  ext F
  simp only [minimals, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hF, hmin⟩
    have hF' := hF
    simp only [U2_bip, Finset.mem_filter] at hF'
    rcases hF'.2 with h45 | h126
    · exact Or.inl (hmin {4, 5} bip_45_mem h45).symm
    · exact Or.inr (hmin {1, 2, 6} bip_126_mem h126).symm
  · rintro (rfl | rfl)
    · refine ⟨bip_45_mem, fun G hG hsub => ?_⟩
      simp only [U2_bip, Finset.mem_filter] at hG
      rcases hG.2 with h45 | h126
      · exact Finset.Subset.antisymm hsub h45
      · have h := hsub (h126 (show (1 : Fin 7) ∈ ({1, 2, 6} : Finset (Fin 7)) by simp)); simp at h
    · refine ⟨bip_126_mem, fun G hG hsub => ?_⟩
      simp only [U2_bip, Finset.mem_filter] at hG
      rcases hG.2 with h45 | h126
      · have h := hsub (h45 (show (4 : Fin 7) ∈ ({4, 5} : Finset (Fin 7)) by simp)); simp at h
      · exact Finset.Subset.antisymm hsub h126

lemma ess_eq : essentialVertices U1_bip U2_bip = {1, 2, 4, 5, 6} := by
  simp only [essentialVertices, min_U1_bip, min_U2_bip]
  decide

lemma ess_mem_1 : (1 : Fin 7) ∈ essentialVertices U1_bip U2_bip := by rw [ess_eq]; decide
lemma ess_mem_2 : (2 : Fin 7) ∈ essentialVertices U1_bip U2_bip := by rw [ess_eq]; decide
lemma ess_mem_4 : (4 : Fin 7) ∈ essentialVertices U1_bip U2_bip := by rw [ess_eq]; decide
lemma ess_mem_5 : (5 : Fin 7) ∈ essentialVertices U1_bip U2_bip := by rw [ess_eq]; decide
lemma ess_mem_6 : (6 : Fin 7) ∈ essentialVertices U1_bip U2_bip := by rw [ess_eq]; decide

/-- Every member of a finite family `U` contains an inclusion-minimal member of `U`. -/
lemma exists_minimal_subset {n : ℕ} {U : Finset (Finset (Fin n))} {F : Finset (Fin n)}
    (hF : F ∈ U) : ∃ M ∈ minimals U, M ⊆ F := by
  induction hcard : F.card using Nat.strong_induction_on generalizing F with
  | h k ih =>
    by_cases hmin : F ∈ minimals U
    · exact ⟨F, hmin, Finset.Subset.refl F⟩
    · simp only [minimals, Finset.mem_filter, hF, true_and, not_forall] at hmin
      rcases hmin with ⟨G, hGU, hGF, hGne⟩
      have hGssub : G ⊂ F := Finset.ssubset_iff_subset_ne.mpr ⟨hGF, hGne⟩
      have hGlt : G.card < k := hcard ▸ Finset.card_lt_card hGssub
      rcases ih G.card hGlt hGU rfl with ⟨M, hMmin, hMG⟩
      exact ⟨M, hMmin, hMG.trans hGF⟩

lemma antipodal_unique_fin6 (a b c : Fin 6)
    (hac : antipodal 2 a c) (hbc : antipodal 2 b c) : a = b := by
  apply Fin.ext
  have ha := hac.1
  have hb := hbc.1
  have ha' := hac.2
  have hb' := hbc.2
  have ha_lt : a.val < 6 := a.isLt
  have hb_lt : b.val < 6 := b.isLt
  have hc_lt : c.val < 6 := c.isLt
  have hne1 : a.val ≠ c.val := fun h => ha (Fin.ext h)
  have hne2 : b.val ≠ c.val := fun h => hb (Fin.ext h)
  omega

lemma pair_not_in_crossPolytope_antipodal {d : ℕ} {x y : Fin (2 * (d + 1))}
    (hnot : ({x, y} : Finset (Fin (2 * (d + 1)))) ∉ crossPolytope d) :
    antipodal d x y := by
  simp only [crossPolytope, Finset.mem_filter, Finset.mem_univ, true_and,
    not_forall, not_not] at hnot
  rcases hnot with ⟨i, hi, j, hj, hij⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
  · exact absurd rfl hij.1
  · exact hij
  · exact ⟨hij.1.symm, hij.2.symm⟩
  · exact absurd rfl hij.1

lemma not_isoDir_bipyramid (V1 V2 : Finset (Finset (Fin 6)))
    (hdual : IsDualPair (crossPolytope 2) V1 V2)
    (hiso : IsoDir U1_bip U2_bip V1 V2) : False := by
  rcases hiso with ⟨f, hf_inj, hf1, hf2⟩
  rw [ess_eq] at hf_inj
  have hmin1 : minimals V1 = { {f 1, f 5}, {f 2, f 5}, {f 4, f 6} } := by
    rw [← hf1, min_U1_bip]
    ext S
    simp [Finset.image_insert, Finset.image_singleton]
  have hmin2 : minimals V2 = { {f 4, f 5}, {f 1, f 2, f 6} } := by
    rw [← hf2, min_U2_bip]
    ext S
    simp [Finset.image_insert, Finset.image_singleton]
  have inj_pair : ∀ {a b : Fin 7},
      a ∈ ({1, 2, 4, 5, 6} : Finset (Fin 7)) →
      b ∈ ({1, 2, 4, 5, 6} : Finset (Fin 7)) →
      a ≠ b → f a ≠ f b := by
    intro a b ha hb hab hfab
    exact hab (hf_inj ha hb hfab)
  have h_not_face : ∀ x ∈ ({(1 : Fin 7), 2} : Finset (Fin 7)),
      ({f x, f 4} : Finset (Fin 6)) ∉ crossPolytope 2 := by
    intro x hx hface
    have hx_ess : x ∈ ({1, 2, 4, 5, 6} : Finset (Fin 7)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx with rfl | rfl <;> simp
    have hmem_dual : ({f x, f 4} : Finset (Fin 6)) ∈ dual (crossPolytope 2) V2 := by
      simp only [dual, Finset.mem_filter]
      refine ⟨hface, fun G hG => ?_⟩
      rcases exists_minimal_subset hG with ⟨M, hM, hMG⟩
      rw [hmin2] at hM
      simp only [Finset.mem_insert, Finset.mem_singleton] at hM
      rcases hM with rfl | rfl
      · refine ⟨f 4, Finset.mem_inter.mpr ⟨by simp, hMG (by simp)⟩⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · refine ⟨f 1, Finset.mem_inter.mpr ⟨by simp, hMG (by simp)⟩⟩
        · refine ⟨f 2, Finset.mem_inter.mpr ⟨by simp, hMG (by simp)⟩⟩
    have hmem_V1 : ({f x, f 4} : Finset (Fin 6)) ∈ V1 := hdual.1 ▸ hmem_dual
    rcases exists_minimal_subset hmem_V1 with ⟨M, hM, hMsub⟩
    rw [hmin1] at hM
    simp only [Finset.mem_insert, Finset.mem_singleton] at hM
    rcases hM with rfl | rfl | rfl
    · have hf5 : f 5 ∈ ({f x, f 4} : Finset (Fin 6)) := hMsub (by simp)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hf5
      rcases hf5 with h5x | h54
      · exact inj_pair (by simp) hx_ess (by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> decide) h5x
      · exact inj_pair (by simp) (by simp) (by decide) h54
    · have hf5 : f 5 ∈ ({f x, f 4} : Finset (Fin 6)) := hMsub (by simp)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hf5
      rcases hf5 with h5x | h54
      · exact inj_pair (by simp) hx_ess (by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> decide) h5x
      · exact inj_pair (by simp) (by simp) (by decide) h54
    · have hf6 : f 6 ∈ ({f x, f 4} : Finset (Fin 6)) := hMsub (by simp)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hf6
      rcases hf6 with h6x | h64
      · exact inj_pair (by simp) hx_ess (by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> decide) h6x
      · exact inj_pair (by simp) (by simp) (by decide) h64
  have hant1 : antipodal 2 (f 1) (f 4) :=
    pair_not_in_crossPolytope_antipodal (h_not_face 1 (by simp))
  have hant2 : antipodal 2 (f 2) (f 4) :=
    pair_not_in_crossPolytope_antipodal (h_not_face 2 (by simp))
  have hf12 : f 1 = f 2 := antipodal_unique_fin6 (f 1) (f 2) (f 4) hant1 hant2
  exact inj_pair (by simp) (by simp) (by decide) hf12

/-- Conjecture 3.8 of Olarte–Santos–Spreer–Stump is false. -/
theorem conj38_false : ¬ Conj38 := by
  intro h
  rcases h 2 7 bipyramid
      bipyramid_isSimplicialComplex
      bipyramid_isPure
      bipyramid_withoutBoundary
      bipyramid_isFlag
      U1_bip U2_bip
      bip_isDualPair with ⟨V1, V2, hdual, hiso⟩
  rcases hiso with hisoDir | hisoSwap
  · exact not_isoDir_bipyramid V1 V2 hdual hisoDir
  · exact not_isoDir_bipyramid V2 V1 ⟨hdual.2, hdual.1⟩ hisoSwap

end Counterexample

#print axioms conj38_false
