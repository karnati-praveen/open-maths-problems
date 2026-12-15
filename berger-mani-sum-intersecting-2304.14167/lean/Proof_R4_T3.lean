import Mathlib
import R4_T3_Tail

namespace BergerManiT3

open Finset

lemma exists_sorted_triple (T : Finset ℕ) (hT : T.card = 3) :
    ∃ a b c, a < b ∧ b < c ∧ T = {a, b, c} := by
  rcases Finset.card_eq_three.mp hT with ⟨x, y, z, hxy, hxz, hyz, rfl⟩
  rcases lt_or_gt_of_ne hxy with h1 | h1 <;>
    rcases lt_or_gt_of_ne hxz with h2 | h2 <;>
    rcases lt_or_gt_of_ne hyz with h3 | h3
  · exact ⟨x, y, z, h1, h3, rfl⟩
  · exact ⟨x, z, y, h2, h3, by ext w; simp; tauto⟩
  · omega
  · exact ⟨z, x, y, h2, h1, by ext w; simp; tauto⟩
  · exact ⟨y, x, z, h1, h2, by ext w; simp; tauto⟩
  · omega
  · exact ⟨y, z, x, h3, h2, by ext w; simp; tauto⟩
  · exact ⟨z, y, x, h3, h1, by ext w; simp; tauto⟩

lemma mul_lcm_left (g x y : ℕ) : (g * x).lcm (g * y) = g * x.lcm y := by
  by_cases hg : g = 0
  · subst hg; simp
  have hg0 : 0 < g := Nat.pos_of_ne_zero hg
  apply Nat.dvd_antisymm
  · exact Nat.lcm_dvd
      (Nat.mul_dvd_mul_left g (Nat.dvd_lcm_left x y))
      (Nat.mul_dvd_mul_left g (Nat.dvd_lcm_right x y))
  · have hgx : g ∣ (g * x).lcm (g * y) := dvd_trans (dvd_mul_right g x) (Nat.dvd_lcm_left _ _)
    rcases hgx with ⟨m, hm⟩
    have hxm : x ∣ m := Nat.dvd_of_mul_dvd_mul_left hg0 (hm ▸ Nat.dvd_lcm_left (g * x) (g * y))
    have hym : y ∣ m := Nat.dvd_of_mul_dvd_mul_left hg0 (hm ▸ Nat.dvd_lcm_right (g * x) (g * y))
    rw [hm]
    exact Nat.mul_dvd_mul_left g (Nat.lcm_dvd hxm hym)

lemma sort3_perm_eq {a b c x y z : ℕ} (hab : a < b) (hbc : b < c)
    (hset : ({x, y, z} : Finset ℕ) = {a, b, c}) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    sort3 x y z = (a, b, c) := by
  have hx : x = a ∨ x = b ∨ x = c := by
    have : x ∈ ({a, b, c} : Finset ℕ) := hset ▸ by simp
    simpa [Finset.mem_insert, Finset.mem_singleton] using this
  have hy : y = a ∨ y = b ∨ y = c := by
    have : y ∈ ({a, b, c} : Finset ℕ) := hset ▸ by simp
    simpa [Finset.mem_insert, Finset.mem_singleton] using this
  have hz : z = a ∨ z = b ∨ z = c := by
    have : z ∈ ({a, b, c} : Finset ℕ) := hset ▸ by simp
    simpa [Finset.mem_insert, Finset.mem_singleton] using this
  unfold sort3
  rcases hx with rfl | rfl | rfl <;> rcases hy with hy | hy | hy <;> rcases hz with hz | hz | hz <;>
    subst_vars <;>
    first
      | exact absurd rfl hxy
      | exact absurd rfl hxz
      | exact absurd rfl hyz
      | (repeat' split_ifs <;> first | rfl | omega)

lemma triple_sum_scale_m (a b c L m : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hL : 0 < L) (hm : 0 < m)
    (hda : a ∣ L) (hdb : b ∣ L) (hdc : c ∣ L) :
    let D := 3 * L
    let D' := 3 * (m * L)
    (900 + wPair a b) * (∑ j ∈ range D', if arcPred a D' j ∧ arcPred b D' j then (1 : ℤ) else 0) +
    (900 + wPair a c) * (∑ j ∈ range D', if arcPred a D' j ∧ arcPred c D' j then (1 : ℤ) else 0) +
    (900 + wPair b c) * (∑ j ∈ range D', if arcPred b D' j ∧ arcPred c D' j then (1 : ℤ) else 0) -
    998 * (∑ j ∈ range D', if arcPred a D' j ∧ arcPred b D' j ∧ arcPred c D' j then (1 : ℤ) else 0) =
    (m : ℤ) * (
      (900 + wPair a b) * (∑ j ∈ range D, if arcPred a D j ∧ arcPred b D j then (1 : ℤ) else 0) +
      (900 + wPair a c) * (∑ j ∈ range D, if arcPred a D j ∧ arcPred c D j then (1 : ℤ) else 0) +
      (900 + wPair b c) * (∑ j ∈ range D, if arcPred b D j ∧ arcPred c D j then (1 : ℤ) else 0) -
      998 * (∑ j ∈ range D, if arcPred a D j ∧ arcPred b D j ∧ arcPred c D j then (1 : ℤ) else 0)) := by
  intro D D'
  have refine_sum : ∀ P : ℕ → ℕ → Prop,
      (∀ x ∈ ({a, b, c} : Finset ℕ), 0 < x ∧ x ∣ L) →
      ∀ (f : ℕ → ℤ), True := fun _ _ _ => trivial
  have harc : ∀ x, 0 < x → x ∣ L → ∀ q r, r < m → (arcPred x D' (q * m + r) ↔ arcPred x D q) := by
    intro x hx hdx q r hr
    rcases hdx with ⟨v, hvL⟩
    have hv : 0 < v := by
      by_contra h
      have hv0 : v = 0 := by omega
      rw [hv0, mul_zero] at hvL
      omega
    have hD : D = 3 * v * x := by dsimp [D]; rw [hvL]; ring
    have hD' : D' = 3 * (v * m) * x := by dsimp [D']; rw [hvL]; ring
    rw [hD, arcPred_iff_div x v q hx hv]
    conv_lhs => rw [hD']
    exact arcPred_block x v m q r hx hv hm hr
  have hD'_prod : D' = D * m := by dsimp [D, D']; ring
  have hsplit1 : ∀ x y, 0 < x → x ∣ L → 0 < y → y ∣ L →
      (∑ j ∈ range D', if arcPred x D' j ∧ arcPred y D' j then (1 : ℤ) else 0) =
      (m : ℤ) * (∑ j ∈ range D, if arcPred x D j ∧ arcPred y D j then (1 : ℤ) else 0) := by
    intro x y hx hdx hy hdy
    rw [show range D' = range (D * m) by rw [hD'_prod], mul_sum_mod_block, mul_sum]
    apply sum_congr rfl
    intro q _
    have hconst : ∀ r ∈ range m,
        (if arcPred x D' (q * m + r) ∧ arcPred y D' (q * m + r) then (1 : ℤ) else 0) =
        (if arcPred x D q ∧ arcPred y D q then (1 : ℤ) else 0) := by
      intro r hr
      have hr' := mem_range.mp hr
      exact if_congr (and_congr (harc x hx hdx q r hr') (harc y hy hdy q r hr')) rfl rfl
    rw [sum_congr rfl hconst, sum_const, card_range, nsmul_eq_mul]
  have hsplit3 :
      (∑ j ∈ range D', if arcPred a D' j ∧ arcPred b D' j ∧ arcPred c D' j then (1 : ℤ) else 0) =
      (m : ℤ) * (∑ j ∈ range D, if arcPred a D j ∧ arcPred b D j ∧ arcPred c D j then (1 : ℤ) else 0) := by
    rw [show range D' = range (D * m) by rw [hD'_prod], mul_sum_mod_block, mul_sum]
    apply sum_congr rfl
    intro q _
    have hconst : ∀ r ∈ range m,
        (if arcPred a D' (q * m + r) ∧ arcPred b D' (q * m + r) ∧ arcPred c D' (q * m + r) then (1 : ℤ) else 0) =
        (if arcPred a D q ∧ arcPred b D q ∧ arcPred c D q then (1 : ℤ) else 0) := by
      intro r hr
      have hr' := mem_range.mp hr
      exact if_congr (and_congr (harc a ha hda q r hr') (and_congr (harc b hb hdb q r hr') (harc c hc hdc q r hr'))) rfl rfl
    rw [sum_congr rfl hconst, sum_const, card_range, nsmul_eq_mul]
  rw [hsplit1 a b ha hda hb hdb, hsplit1 a c ha hda hc hdc, hsplit1 b c hb hdb hc hdc, hsplit3]
  ring

def tripleExpr (D a b c : ℕ) : ℤ :=
  (900 + wPair a b) * (∑ j ∈ range D, if arcPred a D j ∧ arcPred b D j then (1 : ℤ) else 0) +
  (900 + wPair a c) * (∑ j ∈ range D, if arcPred a D j ∧ arcPred c D j then (1 : ℤ) else 0) +
  (900 + wPair b c) * (∑ j ∈ range D, if arcPred b D j ∧ arcPred c D j then (1 : ℤ) else 0) -
  998 * (∑ j ∈ range D, if arcPred a D j ∧ arcPred b D j ∧ arcPred c D j then (1 : ℤ) else 0)

lemma tripleExpr_swap12 (D x y z : ℕ) : tripleExpr D x y z = tripleExpr D y x z := by
  unfold tripleExpr
  have p1 : (∑ j ∈ range D, if arcPred x D j ∧ arcPred y D j then (1 : ℤ) else 0) =
      ∑ j ∈ range D, if arcPred y D j ∧ arcPred x D j then (1 : ℤ) else 0 :=
    sum_congr rfl fun j _ => by simp [and_comm]
  have p3 : (∑ j ∈ range D, if arcPred x D j ∧ arcPred y D j ∧ arcPred z D j then (1 : ℤ) else 0) =
      ∑ j ∈ range D, if arcPred y D j ∧ arcPred x D j ∧ arcPred z D j then (1 : ℤ) else 0 :=
    sum_congr rfl fun j _ => by simp [and_left_comm]
  rw [wPair_comm x y, p1, p3]; ring

lemma tripleExpr_swap23 (D x y z : ℕ) : tripleExpr D x y z = tripleExpr D x z y := by
  unfold tripleExpr
  have p1 : (∑ j ∈ range D, if arcPred y D j ∧ arcPred z D j then (1 : ℤ) else 0) =
      ∑ j ∈ range D, if arcPred z D j ∧ arcPred y D j then (1 : ℤ) else 0 :=
    sum_congr rfl fun j _ => by simp [and_comm]
  have p3 : (∑ j ∈ range D, if arcPred x D j ∧ arcPred y D j ∧ arcPred z D j then (1 : ℤ) else 0) =
      ∑ j ∈ range D, if arcPred x D j ∧ arcPred z D j ∧ arcPred y D j then (1 : ℤ) else 0 :=
    sum_congr rfl fun j _ => by simp [and_comm]
  rw [wPair_comm y z, p1, p3]; ring

lemma bad5_pair_branch (u v g z a b c : ℕ) (huv : (u, v) ∈ bad5List) (hg : 0 < g) (hz : 0 < z)
    (hcop : g.Coprime z) (hab : a < b) (hbc : b < c)
    (hset : ({g * u, g * v, z} : Finset ℕ) = {a, b, c})
    (hne1 : g * u ≠ z) (hne2 : g * v ≠ z) :
    let L := a.lcm (b.lcm c)
    (900 + wPair a b) * (∑ j ∈ range (3 * L), if arcPred a (3 * L) j ∧ arcPred b (3 * L) j then (1 : ℤ) else 0) +
    (900 + wPair a c) * (∑ j ∈ range (3 * L), if arcPred a (3 * L) j ∧ arcPred c (3 * L) j then (1 : ℤ) else 0) +
    (900 + wPair b c) * (∑ j ∈ range (3 * L), if arcPred b (3 * L) j ∧ arcPred c (3 * L) j then (1 : ℤ) else 0) -
    998 * (∑ j ∈ range (3 * L), if arcPred a (3 * L) j ∧ arcPred b (3 * L) j ∧ arcPred c (3 * L) j then (1 : ℤ) else 0) ≤
      400 * (3 * L : ℤ) := by
  intro L
  have hu : 0 < u := by
    simp only [bad5List, List.mem_cons, List.not_mem_nil, or_false] at huv
    rcases huv with h | h | h | h | h <;> cases h <;> decide
  have huv_lt : u < v := by
    simp only [bad5List, List.mem_cons, List.not_mem_nil, or_false] at huv
    rcases huv with h | h | h | h | h <;> cases h <;> decide
  have hv13 : v ≤ 13 := by
    simp only [bad5List, List.mem_cons, List.not_mem_nil, or_false] at huv
    rcases huv with h | h | h | h | h <;> cases h <;> decide
  have hv : 0 < v := lt_trans hu huv_lt
  have hgu_gv : g * u ≠ g * v := fun h => huv_lt.ne (Nat.eq_of_mul_eq_mul_left hg h)
  have hsort : sort3 (g * u) (g * v) z = (a, b, c) :=
    sort3_perm_eq hab hbc hset hgu_gv hne1 hne2
  have ha : 0 < a := by
    have : a ∈ ({g * u, g * v, z} : Finset ℕ) := hset ▸ by simp
    simp only [mem_insert, mem_singleton] at this
    rcases this with rfl | rfl | rfl <;> positivity
  have hb : 0 < b := lt_trans ha hab
  have hc : 0 < c := lt_trans hb hbc
  have hL : 0 < L := Nat.pos_of_ne_zero (by simp [L, Nat.lcm_eq_zero_iff, ha.ne', hb.ne', hc.ne'])
  have hda : a ∣ L := Nat.dvd_lcm_left a _
  have hdb : b ∣ L := dvd_trans (Nat.dvd_lcm_left b c) (Nat.dvd_lcm_right a _)
  have hdc : c ∣ L := dvd_trans (Nat.dvd_lcm_right b c) (Nat.dvd_lcm_right a _)
  have hL_eq : L = (g * u).lcm ((g * v).lcm z) := by
    have hmem_iff : ∀ w, w ∈ ({g * u, g * v, z} : Finset ℕ) ↔ w ∈ ({a, b, c} : Finset ℕ) := by
      intro w; rw [hset]
    have hlcm_dvd_1 : a.lcm (b.lcm c) ∣ (g * u).lcm ((g * v).lcm z) := by
      apply Nat.lcm_dvd
      · have : a = g * u ∨ a = g * v ∨ a = z := by simpa [mem_insert, mem_singleton] using (hmem_iff a).mpr (by simp)
        rcases this with rfl | rfl | rfl
        · exact Nat.dvd_lcm_left _ _
        · exact dvd_trans (Nat.dvd_lcm_left _ _) (Nat.dvd_lcm_right _ _)
        · exact dvd_trans (Nat.dvd_lcm_right _ _) (Nat.dvd_lcm_right _ _)
      · apply Nat.lcm_dvd
        · have : b = g * u ∨ b = g * v ∨ b = z := by simpa [mem_insert, mem_singleton] using (hmem_iff b).mpr (by simp)
          rcases this with rfl | rfl | rfl
          · exact Nat.dvd_lcm_left _ _
          · exact dvd_trans (Nat.dvd_lcm_left _ _) (Nat.dvd_lcm_right _ _)
          · exact dvd_trans (Nat.dvd_lcm_right _ _) (Nat.dvd_lcm_right _ _)
        · have : c = g * u ∨ c = g * v ∨ c = z := by simpa [mem_insert, mem_singleton] using (hmem_iff c).mpr (by simp)
          rcases this with rfl | rfl | rfl
          · exact Nat.dvd_lcm_left _ _
          · exact dvd_trans (Nat.dvd_lcm_left _ _) (Nat.dvd_lcm_right _ _)
          · exact dvd_trans (Nat.dvd_lcm_right _ _) (Nat.dvd_lcm_right _ _)
    have hlcm_dvd_2 : (g * u).lcm ((g * v).lcm z) ∣ a.lcm (b.lcm c) := by
      apply Nat.lcm_dvd
      · have : g * u = a ∨ g * u = b ∨ g * u = c := by simpa [mem_insert, mem_singleton] using (hmem_iff (g * u)).mp (by simp)
        rcases this with h | h | h <;> rw [h]
        · exact Nat.dvd_lcm_left _ _
        · exact dvd_trans (Nat.dvd_lcm_left _ _) (Nat.dvd_lcm_right _ _)
        · exact dvd_trans (Nat.dvd_lcm_right _ _) (Nat.dvd_lcm_right _ _)
      · apply Nat.lcm_dvd
        · have : g * v = a ∨ g * v = b ∨ g * v = c := by simpa [mem_insert, mem_singleton] using (hmem_iff (g * v)).mp (by simp)
          rcases this with h | h | h <;> rw [h]
          · exact Nat.dvd_lcm_left _ _
          · exact dvd_trans (Nat.dvd_lcm_left _ _) (Nat.dvd_lcm_right _ _)
          · exact dvd_trans (Nat.dvd_lcm_right _ _) (Nat.dvd_lcm_right _ _)
        · have : z = a ∨ z = b ∨ z = c := by simpa [mem_insert, mem_singleton] using (hmem_iff z).mp (by simp)
          rcases this with h | h | h <;> rw [h]
          · exact Nat.dvd_lcm_left _ _
          · exact dvd_trans (Nat.dvd_lcm_left _ _) (Nat.dvd_lcm_right _ _)
          · exact dvd_trans (Nat.dvd_lcm_right _ _) (Nat.dvd_lcm_right _ _)
    exact Nat.dvd_antisymm hlcm_dvd_1 hlcm_dvd_2
  have hsymm :
      (900 + wPair (g * u) (g * v)) * (∑ j ∈ range (3 * L), if arcPred (g * u) (3 * L) j ∧ arcPred (g * v) (3 * L) j then (1 : ℤ) else 0) +
      (900 + wPair (g * u) z) * (∑ j ∈ range (3 * L), if arcPred (g * u) (3 * L) j ∧ arcPred z (3 * L) j then (1 : ℤ) else 0) +
      (900 + wPair (g * v) z) * (∑ j ∈ range (3 * L), if arcPred (g * v) (3 * L) j ∧ arcPred z (3 * L) j then (1 : ℤ) else 0) -
      998 * (∑ j ∈ range (3 * L), if arcPred (g * u) (3 * L) j ∧ arcPred (g * v) (3 * L) j ∧ arcPred z (3 * L) j then (1 : ℤ) else 0) =
      (900 + wPair a b) * (∑ j ∈ range (3 * L), if arcPred a (3 * L) j ∧ arcPred b (3 * L) j then (1 : ℤ) else 0) +
      (900 + wPair a c) * (∑ j ∈ range (3 * L), if arcPred a (3 * L) j ∧ arcPred c (3 * L) j then (1 : ℤ) else 0) +
      (900 + wPair b c) * (∑ j ∈ range (3 * L), if arcPred b (3 * L) j ∧ arcPred c (3 * L) j then (1 : ℤ) else 0) -
      998 * (∑ j ∈ range (3 * L), if arcPred a (3 * L) j ∧ arcPred b (3 * L) j ∧ arcPred c (3 * L) j then (1 : ℤ) else 0) := by
    change tripleExpr (3 * L) (g * u) (g * v) z = tripleExpr (3 * L) a b c
    have hmem_iff : ∀ w, w ∈ ({g * u, g * v, z} : Finset ℕ) ↔ w ∈ ({a, b, c} : Finset ℕ) := fun w => by rw [hset]
    have ha' : a = g * u ∨ a = g * v ∨ a = z := by simpa [mem_insert, mem_singleton] using (hmem_iff a).mpr (by simp)
    have hb' : b = g * u ∨ b = g * v ∨ b = z := by simpa [mem_insert, mem_singleton] using (hmem_iff b).mpr (by simp)
    have hc' : c = g * u ∨ c = g * v ∨ c = z := by simpa [mem_insert, mem_singleton] using (hmem_iff c).mpr (by simp)
    rcases ha' with ha' | ha' | ha' <;> rcases hb' with hb' | hb' | hb' <;> rcases hc' with hc' | hc' | hc'
    all_goals
      first
        | exact absurd (ha'.trans hb'.symm) hab.ne
        | exact absurd (ha'.trans hc'.symm) (lt_trans hab hbc).ne
        | exact absurd (hb'.trans hc'.symm) hbc.ne
        | (rw [ha', hb', hc']
           first
             | done
             | exact tripleExpr_swap23 (3 * L) (g * u) (g * v) z
             | exact tripleExpr_swap12 (3 * L) (g * u) (g * v) z
             | exact (tripleExpr_swap23 (3 * L) (g * u) (g * v) z).trans (tripleExpr_swap12 (3 * L) (g * u) z (g * v))
             | exact (tripleExpr_swap12 (3 * L) (g * u) (g * v) z).trans (tripleExpr_swap23 (3 * L) (g * v) (g * u) z)
             | exact (tripleExpr_swap12 (3 * L) (g * u) (g * v) z).trans ((tripleExpr_swap23 (3 * L) (g * v) (g * u) z).trans (tripleExpr_swap12 (3 * L) (g * v) z (g * u))))
  have hof_bool : pairSumLE400Bool a b c = true ∨ (a, b, c) ∈ finiteBatchTriples →
      (900 + wPair a b) * (∑ j ∈ range (3 * L), if arcPred a (3 * L) j ∧ arcPred b (3 * L) j then (1 : ℤ) else 0) +
      (900 + wPair a c) * (∑ j ∈ range (3 * L), if arcPred a (3 * L) j ∧ arcPred c (3 * L) j then (1 : ℤ) else 0) +
      (900 + wPair b c) * (∑ j ∈ range (3 * L), if arcPred b (3 * L) j ∧ arcPred c (3 * L) j then (1 : ℤ) else 0) -
      998 * (∑ j ∈ range (3 * L), if arcPred a (3 * L) j ∧ arcPred b (3 * L) j ∧ arcPred c (3 * L) j then (1 : ℤ) else 0) ≤
        400 * (3 * L : ℤ) := by
    rintro (hok | hmem)
    · have hpair := pairSumLE400_implies_bound a b c ha hab hbc hok
      have hq0 : 0 ≤ 998 * ∑ j ∈ range (3 * L), if arcPred a (3 * L) j ∧ arcPred b (3 * L) j ∧ arcPred c (3 * L) j then (1 : ℤ) else 0 := by
        apply mul_nonneg (by norm_num)
        apply sum_nonneg; intro _ _; split_ifs <;> norm_num
      linarith
    · exact mem_finiteBatchTriples_bound a b c hmem
  by_cases h16 : g * z < 16 * v
  · apply hof_bool
    have hg_lt : g < 16 * v := by nlinarith
    have hz_lt : z < (16 * v) / g + 1 := by
      have : g * z < g * ((16 * v) / g + 1) := by
        have := Nat.lt_mul_div_succ (16 * v) hg
        omega
      exact Nat.lt_of_mul_lt_mul_left this
    have hchk := List.all_eq_true.mp bad5SmallCheck_ok (u, v) huv
    have hchk2 := List.all_eq_true.mp hchk g (List.mem_range'_1.mpr ⟨hg, by omega⟩)
    have hchk3 := List.all_eq_true.mp hchk2 z (List.mem_range.mpr hz_lt)
    simp only at hchk3
    rw [if_pos ⟨hz, h16, hcop, hne1.symm, hne2.symm⟩, hsort] at hchk3
    simpa [Bool.or_eq_true, List.contains_iff_mem] using hchk3
  · replace h16 : 16 * v ≤ g * z := by omega
    let p1 := (min (g * u) z / ((g * u).gcd z), max (g * u) z / ((g * u).gcd z))
    let p2 := (min (g * v) z / ((g * v).gcd z), max (g * v) z / ((g * v).gcd z))
    by_cases h37 : p1 = (3, 7) ∨ p1 = (6, 7) ∨ p2 = (3, 7) ∨ p2 = (6, 7)
    · apply hof_bool
      have h_range_gz : ∀ w ∈ ({u, v} : Finset ℕ),
          (min (g * w) z / ((g * w).gcd z), max (g * w) z / ((g * w).gcd z)) = (3, 7) ∨
          (min (g * w) z / ((g * w).gcd z), max (g * w) z / ((g * w).gcd z)) = (6, 7) →
          g < 8 ∧ z < 92 := by
        intro w hw hp
        have hw13 : w ≤ 13 := by
          simp only [mem_insert, mem_singleton] at hw
          rcases hw with rfl | rfl <;> omega
        have hw0 : 0 < w := by
          simp only [mem_insert, mem_singleton] at hw
          rcases hw with rfl | rfl <;> omega
        let d := (g * w).gcd z
        have hd_eq : d = w.gcd z := gcd_mul_left_cancel_of_coprime g w z hcop
        have hd_dvd_w : d ∣ w := hd_eq ▸ Nat.gcd_dvd_left w z
        have hd0 : 0 < d := Nat.gcd_pos_of_pos_right _ hz
        have hd13 : d ≤ 13 := le_trans (Nat.le_of_dvd hw0 hd_dvd_w) hw13
        rcases hd_dvd_w with ⟨w₀, hw₀⟩
        have hw₀_pos : 0 < w₀ := Nat.pos_of_ne_zero (fun h => by rw [h, mul_zero] at hw₀; exact hw0.ne' hw₀)
        have hd_dvd_gw : d ∣ g * w := Nat.gcd_dvd_left (g * w) z
        have hd_dvd_z : d ∣ z := Nat.gcd_dvd_right (g * w) z
        rcases le_total (g * w) z with hle | hle
        · have hmin : min (g * w) z = g * w := min_eq_left hle
          have hmax : max (g * w) z = z := max_eq_right hle
          rw [hmin, hmax] at hp
          have heq : (g * w / d = 3 ∨ g * w / d = 6) ∧ z / d = 7 := by
            rcases hp with h | h
            · obtain ⟨h1, h2⟩ := Prod.ext_iff.mp h; exact ⟨Or.inl h1, h2⟩
            · obtain ⟨h1, h2⟩ := Prod.ext_iff.mp h; exact ⟨Or.inr h1, h2⟩
          have hz_eq : z = 7 * d := by
            have := (Nat.mul_div_cancel' hd_dvd_z).symm; rw [heq.2, mul_comm] at this; exact this
          have hgw_eq : g * w = (g * w / d) * d := (Nat.div_mul_cancel hd_dvd_gw).symm
          conv_lhs at hgw_eq => rw [hw₀, show g * (d * w₀) = (g * w₀) * d by ring]
          have hgw₀ : g * w₀ = g * w / d := Nat.eq_of_mul_eq_mul_right hd0 hgw_eq
          have hg_mul : g ≤ g * w₀ := Nat.le_mul_of_pos_right g hw₀_pos
          have hg_le : g ≤ 6 := by omega
          omega
        · have hmin : min (g * w) z = z := min_eq_right hle
          have hmax : max (g * w) z = g * w := max_eq_left hle
          rw [hmin, hmax] at hp
          have heq : (z / d = 3 ∨ z / d = 6) ∧ g * w / d = 7 := by
            rcases hp with h | h
            · obtain ⟨h1, h2⟩ := Prod.ext_iff.mp h; exact ⟨Or.inl h1, h2⟩
            · obtain ⟨h1, h2⟩ := Prod.ext_iff.mp h; exact ⟨Or.inr h1, h2⟩
          have hz_eq : z = (z / d) * d := (Nat.div_mul_cancel hd_dvd_z).symm
          have hgw_eq : g * w = 7 * d := by
            have h := Nat.div_mul_cancel hd_dvd_gw; rw [heq.2] at h; exact h.symm
          conv_lhs at hgw_eq => rw [hw₀, show g * (d * w₀) = (g * w₀) * d by ring]
          have hgw₀ : g * w₀ = 7 := Nat.eq_of_mul_eq_mul_right hd0 hgw_eq
          have hg_mul : g ≤ g * w₀ := Nat.le_mul_of_pos_right g hw₀_pos
          have hg_le : g ≤ 7 := by omega
          have hz_le : z ≤ 78 := by
            rcases heq.1 with h | h <;> rw [h] at hz_eq <;> omega
          omega
      have hgz_bnd : g < 8 ∧ z < 92 := by
        rcases h37 with h | h | h | h
        · exact h_range_gz u (by simp) (Or.inl h)
        · exact h_range_gz u (by simp) (Or.inr h)
        · exact h_range_gz v (by simp) (Or.inl h)
        · exact h_range_gz v (by simp) (Or.inr h)
      have hchk := List.all_eq_true.mp bad37TailCheck_ok (u, v) huv
      have hchk2 := List.all_eq_true.mp hchk g (List.mem_range'_1.mpr ⟨hg, by omega⟩)
      have hchk3 := List.all_eq_true.mp hchk2 z (List.mem_range.mpr hgz_bnd.2)
      simp only at hchk3
      rw [if_pos ⟨hz, h16, hcop, hne1.symm, hne2.symm⟩] at hchk3
      have hcond : ((p1 == (3, 7) || p1 == (6, 7) || p2 == (3, 7) || p2 == (6, 7))) = true := by
        rcases h37 with h | h | h | h <;> simp [p1, p2, h]
      dsimp only [p1, p2] at hcond
      rw [if_pos hcond, hsort] at hchk3
      simpa [Bool.or_eq_true, List.contains_iff_mem] using hchk3
    · push Not at h37
      have htail := bad5_tail_bound u v g z huv hg hz hcop h16 hne1 hne2 h37.1 h37.2.1 h37.2.2.1 h37.2.2.2
      rw [← hL_eq] at htail
      let m' := if 10 ≤ g then 1 else 19
      have hm' : 0 < m' := by dsimp [m']; split_ifs <;> omega
      have hscale := triple_sum_scale_m (g * u) (g * v) z L m' (Nat.mul_pos hg hu) (Nat.mul_pos hg hv) hz hL hm'
        (by rw [hL_eq]; exact Nat.dvd_lcm_left _ _)
        (by rw [hL_eq]; exact dvd_trans (Nat.dvd_lcm_left _ _) (Nat.dvd_lcm_right _ _))
        (by rw [hL_eq]; exact dvd_trans (Nat.dvd_lcm_right _ _) (Nat.dvd_lcm_right _ _))
      have hbound_gu :
          (900 + wPair (g * u) (g * v)) * (∑ j ∈ range (3 * L), if arcPred (g * u) (3 * L) j ∧ arcPred (g * v) (3 * L) j then (1 : ℤ) else 0) +
          (900 + wPair (g * u) z) * (∑ j ∈ range (3 * L), if arcPred (g * u) (3 * L) j ∧ arcPred z (3 * L) j then (1 : ℤ) else 0) +
          (900 + wPair (g * v) z) * (∑ j ∈ range (3 * L), if arcPred (g * v) (3 * L) j ∧ arcPred z (3 * L) j then (1 : ℤ) else 0) -
          998 * (∑ j ∈ range (3 * L), if arcPred (g * u) (3 * L) j ∧ arcPred (g * v) (3 * L) j ∧ arcPred z (3 * L) j then (1 : ℤ) else 0) ≤
          400 * (3 * L : ℤ) := by
        have hm'Z : (0 : ℤ) < m' := by exact_mod_cast hm'
        have hmul_le : (m' : ℤ) * tripleExpr (3 * L) (g * u) (g * v) z ≤ (m' : ℤ) * (400 * (3 * L : ℤ)) := by
          dsimp only [tripleExpr]
          rw [← hscale]
          calc _ ≤ 400 * (3 * (m' * L) : ℤ) := htail
            _ = (m' : ℤ) * (400 * (3 * L : ℤ)) := by push_cast; ring
        exact le_of_mul_le_mul_left hmul_le hm'Z
      linarith [hsymm, hbound_gu]

lemma coprime_third_of_gcd_one {x y z : ℕ} (h : x.gcd (y.gcd z) = 1) : (x.gcd y).Coprime z := by
  have h1 : x.gcd y ∣ x := Nat.gcd_dvd_left x y
  have h2 : x.gcd y ∣ y := Nat.gcd_dvd_right x y
  apply Nat.Coprime.symm
  rw [Nat.coprime_iff_gcd_eq_one]
  apply Nat.dvd_one.mp
  rw [← h]
  exact Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_right z (x.gcd y)) h1)
    (Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_right z (x.gcd y)) h2) (Nat.gcd_dvd_left z (x.gcd y)))

theorem primitive_triple_bound (a b c : ℕ) (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hprim : a.gcd (b.gcd c) = 1) :
    let L := a.lcm (b.lcm c)
    (900 + wPair a b) * (∑ j ∈ range (3 * L), if arcPred a (3 * L) j ∧ arcPred b (3 * L) j then (1 : ℤ) else 0) +
    (900 + wPair a c) * (∑ j ∈ range (3 * L), if arcPred a (3 * L) j ∧ arcPred c (3 * L) j then (1 : ℤ) else 0) +
    (900 + wPair b c) * (∑ j ∈ range (3 * L), if arcPred b (3 * L) j ∧ arcPred c (3 * L) j then (1 : ℤ) else 0) -
    998 * (∑ j ∈ range (3 * L), if arcPred a (3 * L) j ∧ arcPred b (3 * L) j ∧ arcPred c (3 * L) j then (1 : ℤ) else 0) ≤
      400 * (3 * L : ℤ) := by
  intro L
  have hb : 0 < b := lt_trans ha hab
  have hc : 0 < c := lt_trans hb hbc
  have hL : 0 < L := Nat.pos_of_ne_zero (by simp [L, Nat.lcm_eq_zero_iff, ha.ne', hb.ne', hc.ne'])
  have hda : a ∣ L := Nat.dvd_lcm_left a _
  have hdb : b ∣ L := dvd_trans (Nat.dvd_lcm_left b c) (Nat.dvd_lcm_right a _)
  have hdc : c ∣ L := dvd_trans (Nat.dvd_lcm_right b c) (Nat.dvd_lcm_right a _)
  let B : Finset (ℕ × ℕ) := {(1,4),(1,7),(1,10),(2,5),(1,13)}
  have hmem_list : ∀ p : ℕ × ℕ, p ∈ B → p ∈ bad5List := by
    intro p hp
    simp only [B, mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> decide
  by_cases h1 : (a / a.gcd b, b / a.gcd b) ∈ B
  · let g := a.gcd b; let u := a / g; let v := b / g
    have hg : 0 < g := Nat.gcd_pos_of_pos_left b ha
    have hu_eq : g * u = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)
    have hv_eq : g * v = b := Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)
    have hcop : g.Coprime c := coprime_third_of_gcd_one hprim
    have hset : ({g * u, g * v, c} : Finset ℕ) = {a, b, c} := by rw [hu_eq, hv_eq]
    exact bad5_pair_branch u v g c a b c (hmem_list _ h1) hg hc hcop hab hbc hset
      (by rw [hu_eq]; exact (lt_trans hab hbc).ne) (by rw [hv_eq]; exact hbc.ne)
  · by_cases h2 : (a / a.gcd c, c / a.gcd c) ∈ B
    · let g := a.gcd c; let u := a / g; let v := c / g
      have hg : 0 < g := Nat.gcd_pos_of_pos_left c ha
      have hu_eq : g * u = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a c)
      have hv_eq : g * v = c := Nat.mul_div_cancel' (Nat.gcd_dvd_right a c)
      have hprim' : a.gcd (c.gcd b) = 1 := by rw [Nat.gcd_comm c b]; exact hprim
      have hcop : g.Coprime b := coprime_third_of_gcd_one hprim'
      have hset : ({g * u, g * v, b} : Finset ℕ) = {a, b, c} := by
        rw [hu_eq, hv_eq]; ext w; simp [mem_insert, mem_singleton]; tauto
      exact bad5_pair_branch u v g b a b c (hmem_list _ h2) hg hb hcop hab hbc hset
        (by rw [hu_eq]; exact hab.ne) (by rw [hv_eq]; exact hbc.ne')
    · by_cases h3 : (b / b.gcd c, c / b.gcd c) ∈ B
      · let g := b.gcd c; let u := b / g; let v := c / g
        have hg : 0 < g := Nat.gcd_pos_of_pos_left c hb
        have hu_eq : g * u = b := Nat.mul_div_cancel' (Nat.gcd_dvd_left b c)
        have hv_eq : g * v = c := Nat.mul_div_cancel' (Nat.gcd_dvd_right b c)
        have hprim' : b.gcd (c.gcd a) = 1 := by
          rw [Nat.gcd_comm c a, ← Nat.gcd_assoc, Nat.gcd_comm b a, Nat.gcd_assoc]
          exact hprim
        have hcop : g.Coprime a := coprime_third_of_gcd_one hprim'
        have hset : ({g * u, g * v, a} : Finset ℕ) = {a, b, c} := by
          rw [hu_eq, hv_eq]; ext w; simp [mem_insert, mem_singleton]; tauto
        exact bad5_pair_branch u v g a a b c (hmem_list _ h3) hg ha hcop hab hbc hset
          (by rw [hu_eq]; exact hab.ne') (by rw [hv_eq]; exact (lt_trans hab hbc).ne')
      · have hp1 := pair_term_le_133 a b L ha hab hda hdb hL h1
        have hp2 := pair_term_le_133 a c L ha (lt_trans hab hbc) hda hdc hL h2
        have hp3 := pair_term_le_133 b c L hb hbc hdb hdc hL h3
        have hq0 : 0 ≤ 998 * ∑ j ∈ range (3 * L), if arcPred a (3 * L) j ∧ arcPred b (3 * L) j ∧ arcPred c (3 * L) j then (1 : ℤ) else 0 := by
          apply mul_nonneg (by norm_num)
          apply sum_nonneg; intro _ _; split_ifs <;> norm_num
        linarith
lemma wPair_mul_any (g x y : ℕ) (hg : 0 < g) (hx : 0 < x) (hxy : x ≠ y) :
    wPair (g * x) (g * y) = wPair x y := by
  let d := x.gcd y
  have hd : 0 < d := Nat.gcd_pos_of_pos_left y hx
  let u := x / d
  let v := y / d
  have hx_eq : x = d * u := (Nat.mul_div_cancel' (Nat.gcd_dvd_left x y)).symm
  have hy_eq : y = d * v := (Nat.mul_div_cancel' (Nat.gcd_dvd_right x y)).symm
  have huv : u ≠ v := fun h => hxy (by rw [hx_eq, hy_eq, h])
  have hcop : u.Coprime v := Nat.coprime_div_gcd_div_gcd hd
  have h1 : wPair (g * x) (g * y) = wPair u v := by
    rw [hx_eq, hy_eq, ← mul_assoc, ← mul_assoc]
    exact wPair_mul_gcd (g * d) u v (Nat.mul_pos hg hd) huv hcop
  have h2 : wPair x y = wPair u v := by
    rw [hx_eq, hy_eq]
    exact wPair_mul_gcd d u v hd huv hcop
  rw [h1, h2]

lemma arcPred_mul_gcd_block (g x L s j₀ : ℕ) (hg : 0 < g) (hx : 0 < x) (hL : 0 < L) (hdx : x ∣ L) :
    arcPred (g * x) (3 * (g * L)) (s * (3 * L) + j₀) ↔ arcPred x (3 * L) j₀ := by
  rcases hdx with ⟨v, hvL⟩
  have hv : 0 < v := Nat.pos_of_ne_zero (fun h => by rw [h, mul_zero] at hvL; exact hL.ne' hvL)
  have hL1 : 3 * (g * L) = 3 * v * (g * x) := by rw [hvL]; ring
  have hL2 : 3 * L = 3 * v * x := by rw [hvL]; ring
  rw [hL1, hL2, arcPred_iff_div (g * x) v _ (Nat.mul_pos hg hx) hv, arcPred_iff_div x v j₀ hx hv]
  have hm : (s * (3 * v * x) + j₀) % (3 * v) = j₀ % (3 * v) := by
    rw [show s * (3 * v * x) + j₀ = (3 * v) * (s * x) + j₀ by ring, Nat.mul_add_mod]
  rw [hm]

lemma triple_sum_scale_gcd (g a b c L : ℕ) (hg : 0 < g) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hL : 0 < L)
    (hab : a < b) (hbc : b < c) (hda : a ∣ L) (hdb : b ∣ L) (hdc : c ∣ L) :
    let D := 3 * L
    let D' := 3 * (g * L)
    (900 + wPair (g * a) (g * b)) * (∑ j ∈ range D', if arcPred (g * a) D' j ∧ arcPred (g * b) D' j then (1 : ℤ) else 0) +
    (900 + wPair (g * a) (g * c)) * (∑ j ∈ range D', if arcPred (g * a) D' j ∧ arcPred (g * c) D' j then (1 : ℤ) else 0) +
    (900 + wPair (g * b) (g * c)) * (∑ j ∈ range D', if arcPred (g * b) D' j ∧ arcPred (g * c) D' j then (1 : ℤ) else 0) -
    998 * (∑ j ∈ range D', if arcPred (g * a) D' j ∧ arcPred (g * b) D' j ∧ arcPred (g * c) D' j then (1 : ℤ) else 0) =
    (g : ℤ) * (
      (900 + wPair a b) * (∑ j ∈ range D, if arcPred a D j ∧ arcPred b D j then (1 : ℤ) else 0) +
      (900 + wPair a c) * (∑ j ∈ range D, if arcPred a D j ∧ arcPred c D j then (1 : ℤ) else 0) +
      (900 + wPair b c) * (∑ j ∈ range D, if arcPred b D j ∧ arcPred c D j then (1 : ℤ) else 0) -
      998 * (∑ j ∈ range D, if arcPred a D j ∧ arcPred b D j ∧ arcPred c D j then (1 : ℤ) else 0)) := by
  intro D D'
  rw [wPair_mul_any g a b hg ha hab.ne,
      wPair_mul_any g a c hg ha (lt_trans hab hbc).ne,
      wPair_mul_any g b c hg hb hbc.ne]
  have hD'_prod : D' = g * D := by dsimp [D, D']; ring
  have hsplit1 : ∀ x y, 0 < x → x ∣ L → 0 < y → y ∣ L →
      (∑ j ∈ range D', if arcPred (g * x) D' j ∧ arcPred (g * y) D' j then (1 : ℤ) else 0) =
      (g : ℤ) * (∑ j ∈ range D, if arcPred x D j ∧ arcPred y D j then (1 : ℤ) else 0) := by
    intro x y hx hdx hy hdy
    rw [show range D' = range (g * D) by rw [hD'_prod], mul_sum_mod_block]
    have hs : ∀ s ∈ range g,
        (∑ j₀ ∈ range D, if arcPred (g * x) D' (s * D + j₀) ∧ arcPred (g * y) D' (s * D + j₀) then (1 : ℤ) else 0) =
        ∑ j₀ ∈ range D, if arcPred x D j₀ ∧ arcPred y D j₀ then (1 : ℤ) else 0 := by
      intro s _
      apply sum_congr rfl
      intro j₀ _
      have ex : arcPred (g * x) D' (s * D + j₀) ↔ arcPred x D j₀ := by
        simpa [D, D'] using arcPred_mul_gcd_block g x L s j₀ hg hx hL hdx
      have ey : arcPred (g * y) D' (s * D + j₀) ↔ arcPred y D j₀ := by
        simpa [D, D'] using arcPred_mul_gcd_block g y L s j₀ hg hy hL hdy
      exact if_congr (and_congr ex ey) rfl rfl
    rw [sum_congr rfl hs, sum_const, card_range, nsmul_eq_mul]
  have hsplit3 :
      (∑ j ∈ range D', if arcPred (g * a) D' j ∧ arcPred (g * b) D' j ∧ arcPred (g * c) D' j then (1 : ℤ) else 0) =
      (g : ℤ) * (∑ j ∈ range D, if arcPred a D j ∧ arcPred b D j ∧ arcPred c D j then (1 : ℤ) else 0) := by
    rw [show range D' = range (g * D) by rw [hD'_prod], mul_sum_mod_block]
    have hs : ∀ s ∈ range g,
        (∑ j₀ ∈ range D, if arcPred (g * a) D' (s * D + j₀) ∧ arcPred (g * b) D' (s * D + j₀) ∧ arcPred (g * c) D' (s * D + j₀) then (1 : ℤ) else 0) =
        ∑ j₀ ∈ range D, if arcPred a D j₀ ∧ arcPred b D j₀ ∧ arcPred c D j₀ then (1 : ℤ) else 0 := by
      intro s _
      apply sum_congr rfl
      intro j₀ _
      have ea : arcPred (g * a) D' (s * D + j₀) ↔ arcPred a D j₀ := by
        simpa [D, D'] using arcPred_mul_gcd_block g a L s j₀ hg ha hL hda
      have eb : arcPred (g * b) D' (s * D + j₀) ↔ arcPred b D j₀ := by
        simpa [D, D'] using arcPred_mul_gcd_block g b L s j₀ hg hb hL hdb
      have ec : arcPred (g * c) D' (s * D + j₀) ↔ arcPred c D j₀ := by
        simpa [D, D'] using arcPred_mul_gcd_block g c L s j₀ hg hc hL hdc
      exact if_congr (and_congr ea (and_congr eb ec)) rfl rfl
    rw [sum_congr rfl hs, sum_const, card_range, nsmul_eq_mul]
  rw [hsplit1 a b ha hda hb hdb, hsplit1 a c ha hda hc hdc, hsplit1 b c hb hdb hc hdc, hsplit3]
  ring

theorem H1_card_three :
    ∀ n : ℕ, ∀ T ⊆ Finset.Icc 1 n, T.card = 3 →
      -(100 : ℤ) * ((3 * n.factorial : ℕ) : ℤ) ≤
        ∑ j ∈ Finset.range (3 * n.factorial),
          let S := (Finset.Icc 1 n).filter fun x =>
            2 * (3 * n.factorial) < 3 * ((2 * j + 1) * x % (2 * (3 * n.factorial))) ∧
              3 * ((2 * j + 1) * x % (2 * (3 * n.factorial))) < 4 * (3 * n.factorial)
          let H := T ∩ S
          (-1 : ℤ) ^ T.card *
            (if H.card = 0 then 300 else if H.card = 1 then -300 else
              let R := H.image fun x => x / H.gcd id
              ((([({1,3},95), ({1,4},103), ({1,5},271), ({1,6},93), ({1,8},102),
                  ({2,3},62), ({2,5},147), ({3,4},192), ({3,5},295), ({3,7},178),
                  ({5,6},11), ({5,7},67), ({5,8},111), ({6,7},234),
                  ({1,3,5},235), ({1,4,7},96), ({2,3,7},-125), ({2,3,8},178),
                  ({3,4,5},-65), ({3,5,7},-226), ({4,5,6},174), ({5,6,8},-21)] :
                    List (Finset ℕ × ℤ)).find? fun p => p.1 == R).map Prod.snd).getD
                (if H.card = 2 then 164 else 0)) := by
  intro n T hT hcard
  rcases exists_sorted_triple T hcard with ⟨a, b, c, hab, hbc, rfl⟩
  have ha_mem := hT (by simp : a ∈ ({a, b, c} : Finset ℕ))
  have hb_mem := hT (by simp : b ∈ ({a, b, c} : Finset ℕ))
  have hc_mem := hT (by simp : c ∈ ({a, b, c} : Finset ℕ))
  have ha1 : 1 ≤ a := (mem_Icc.mp ha_mem).1
  have ha_pos : 0 < a := by omega
  have hb_pos : 0 < b := lt_trans ha_pos hab
  have hc_pos : 0 < c := lt_trans hb_pos hbc
  have han : a ≤ n := (mem_Icc.mp ha_mem).2
  have hbn : b ≤ n := (mem_Icc.mp hb_mem).2
  have hcn : c ≤ n := (mem_Icc.mp hc_mem).2
  let g₀ := a.gcd (b.gcd c)
  have hg₀ : 0 < g₀ := Nat.gcd_pos_of_pos_left _ ha_pos
  have hg₀_a : g₀ ∣ a := Nat.gcd_dvd_left _ _
  have hg₀_b : g₀ ∣ b := dvd_trans (Nat.gcd_dvd_right a (b.gcd c)) (Nat.gcd_dvd_left b c)
  have hg₀_c : g₀ ∣ c := dvd_trans (Nat.gcd_dvd_right a (b.gcd c)) (Nat.gcd_dvd_right b c)
  let a₀ := a / g₀
  let b₀ := b / g₀
  let c₀ := c / g₀
  have ha_eq : a = g₀ * a₀ := (Nat.mul_div_cancel' hg₀_a).symm
  have hb_eq : b = g₀ * b₀ := (Nat.mul_div_cancel' hg₀_b).symm
  have hc_eq : c = g₀ * c₀ := (Nat.mul_div_cancel' hg₀_c).symm
  have ha₀ : 0 < a₀ := Nat.div_pos (Nat.le_of_dvd ha_pos hg₀_a) hg₀
  have ha₀b₀ : a₀ < b₀ := by nlinarith
  have hb₀c₀ : b₀ < c₀ := by nlinarith
  have hb₀ : 0 < b₀ := lt_trans ha₀ ha₀b₀
  have hc₀ : 0 < c₀ := lt_trans hb₀ hb₀c₀
  have hprim : a₀.gcd (b₀.gcd c₀) = 1 := by
    have hmul : g₀ * a₀.gcd (b₀.gcd c₀) = g₀ * 1 := by
      calc g₀ * a₀.gcd (b₀.gcd c₀)
          = (g₀ * a₀).gcd (g₀ * b₀.gcd c₀) := (Nat.gcd_mul_left g₀ a₀ (b₀.gcd c₀)).symm
        _ = (g₀ * a₀).gcd ((g₀ * b₀).gcd (g₀ * c₀)) := by rw [← Nat.gcd_mul_left]
        _ = a.gcd (b.gcd c) := by rw [← ha_eq, ← hb_eq, ← hc_eq]
        _ = g₀ * 1 := by simp [g₀]
    exact Nat.eq_of_mul_eq_mul_left hg₀ hmul
  let L₀ := a₀.lcm (b₀.lcm c₀)
  have hL₀ : 0 < L₀ := Nat.pos_of_ne_zero (by simp [L₀, Nat.lcm_eq_zero_iff, ha₀.ne', hb₀.ne', hc₀.ne'])
  have hda₀ : a₀ ∣ L₀ := Nat.dvd_lcm_left a₀ _
  have hdb₀ : b₀ ∣ L₀ := dvd_trans (Nat.dvd_lcm_left b₀ c₀) (Nat.dvd_lcm_right a₀ _)
  have hdc₀ : c₀ ∣ L₀ := dvd_trans (Nat.dvd_lcm_right b₀ c₀) (Nat.dvd_lcm_right a₀ _)
  let L := a.lcm (b.lcm c)
  have hL : 0 < L := Nat.pos_of_ne_zero (by simp [L, Nat.lcm_eq_zero_iff, ha_pos.ne', hb_pos.ne', hc_pos.ne'])
  have hda : a ∣ L := Nat.dvd_lcm_left a _
  have hdb : b ∣ L := dvd_trans (Nat.dvd_lcm_left b c) (Nat.dvd_lcm_right a _)
  have hdc : c ∣ L := dvd_trans (Nat.dvd_lcm_right b c) (Nat.dvd_lcm_right a _)
  have hL_eq : L = g₀ * L₀ := by
    dsimp [L, L₀]
    rw [ha_eq, hb_eq, hc_eq, mul_lcm_left, mul_lcm_left]
  have ha_fac : a ∣ n.factorial := Nat.dvd_factorial ha_pos han
  have hb_fac : b ∣ n.factorial := Nat.dvd_factorial hb_pos hbn
  have hc_fac : c ∣ n.factorial := Nat.dvd_factorial hc_pos hcn
  have hL_fac : L ∣ n.factorial := Nat.lcm_dvd ha_fac (Nat.lcm_dvd hb_fac hc_fac)
  rcases hL_fac with ⟨m₁, hm₁⟩
  have hm₁_pos : 0 < m₁ :=
    Nat.pos_of_ne_zero (fun hm0 => by rw [hm0, mul_zero] at hm₁; exact (Nat.factorial_pos n).ne' hm₁)
  have hfac_eq : n.factorial = m₁ * L := by rw [hm₁, mul_comm]
  let D := 3 * n.factorial
  have hD_eq : D = 3 * (m₁ * L) := by dsimp [D]; rw [hfac_eq]
  have hpow : (-1 : ℤ) ^ ({a, b, c} : Finset ℕ).card = -1 := by
    have hcard' : ({a, b, c} : Finset ℕ).card = 3 := by
      rw [card_insert_of_notMem (by simp [hab.ne, (lt_trans hab hbc).ne]), card_pair hbc.ne]
    rw [hcard']; norm_num
  have hw_le_each : ∀ j : ℕ,
      let S := (Finset.Icc 1 n).filter fun x => arcPred x D j
      wFn ({a, b, c} ∩ S) ≤
        300 - 600 * ((if arcPred a D j then (1 : ℤ) else 0) + (if arcPred b D j then 1 else 0) + (if arcPred c D j then 1 else 0)) +
        (900 + wPair a b) * (if arcPred a D j ∧ arcPred b D j then 1 else 0) +
        (900 + wPair a c) * (if arcPred a D j ∧ arcPred c D j then 1 else 0) +
        (900 + wPair b c) * (if arcPred b D j ∧ arcPred c D j then 1 else 0) -
        998 * (if arcPred a D j ∧ arcPred b D j ∧ arcPred c D j then 1 else 0) := by
    intro j S
    have hie := inclusion_exclusion_three a b c hab.ne (lt_trans hab hbc).ne hbc.ne S
    dsimp only at hie
    have ha_s : (a ∈ S) ↔ arcPred a D j := by simp [S, mem_filter, ha_mem]
    have hb_s : (b ∈ S) ↔ arcPred b D j := by simp [S, mem_filter, hb_mem]
    have hc_s : (c ∈ S) ↔ arcPred c D j := by simp [S, mem_filter, hc_mem]
    have hC3 : 998 ≤ 1200 + wPair a b + wPair a c + wPair b c - wTriple a b c := by
      have h1 := (wFn_pair_bounds {a, b} (card_pair hab.ne)).1
      have h2 := (wFn_pair_bounds {a, c} (card_pair (lt_trans hab hbc).ne)).1
      have h3 := (wFn_pair_bounds {b, c} (card_pair hbc.ne)).1
      have h4 := wFn_triple_le_235 {a, b, c} (by
        rw [card_insert_of_notMem (by simp [hab.ne, (lt_trans hab hbc).ne]), card_pair hbc.ne])
      change 11 ≤ wPair a b at h1
      change 11 ≤ wPair a c at h2
      change 11 ≤ wPair b c at h3
      change wTriple a b c ≤ 235 at h4
      omega
    rw [hie]
    simp only [ha_s, hb_s, hc_s]
    (by_cases ha' : arcPred a D j <;> by_cases hb' : arcPred b D j <;> by_cases hc' : arcPred c D j <;>
      simp [ha', hb', hc']); omega
  have hsum_w :
      ∑ j ∈ range D, wFn ({a, b, c} ∩ (Icc 1 n).filter fun x => arcPred x D j) ≤
      -300 * (D : ℤ) +
      ((900 + wPair a b) * (∑ j ∈ range D, if arcPred a D j ∧ arcPred b D j then (1 : ℤ) else 0) +
       (900 + wPair a c) * (∑ j ∈ range D, if arcPred a D j ∧ arcPred c D j then (1 : ℤ) else 0) +
       (900 + wPair b c) * (∑ j ∈ range D, if arcPred b D j ∧ arcPred c D j then (1 : ℤ) else 0) -
       998 * (∑ j ∈ range D, if arcPred a D j ∧ arcPred b D j ∧ arcPred c D j then (1 : ℤ) else 0)) := by
    have h1 := sum_le_sum (s := range D) (fun j _ => hw_le_each j)
    simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul] at h1
    have hsa : 3 * ∑ j ∈ range D, (if arcPred a D j then (1 : ℤ) else 0) = D :=
      single_count_on_D a n.factorial ha_pos ha_fac (Nat.factorial_pos n)
    have hsb : 3 * ∑ j ∈ range D, (if arcPred b D j then (1 : ℤ) else 0) = D :=
      single_count_on_D b n.factorial hb_pos hb_fac (Nat.factorial_pos n)
    have hsc : 3 * ∑ j ∈ range D, (if arcPred c D j then (1 : ℤ) else 0) = D :=
      single_count_on_D c n.factorial hc_pos hc_fac (Nat.factorial_pos n)
    linarith
  have hquad_D :
      (900 + wPair a b) * (∑ j ∈ range D, if arcPred a D j ∧ arcPred b D j then (1 : ℤ) else 0) +
      (900 + wPair a c) * (∑ j ∈ range D, if arcPred a D j ∧ arcPred c D j then (1 : ℤ) else 0) +
      (900 + wPair b c) * (∑ j ∈ range D, if arcPred b D j ∧ arcPred c D j then (1 : ℤ) else 0) -
      998 * (∑ j ∈ range D, if arcPred a D j ∧ arcPred b D j ∧ arcPred c D j then (1 : ℤ) else 0) ≤
      400 * (D : ℤ) := by
    have hsm := triple_sum_scale_m a b c L m₁ ha_pos hb_pos hc_pos hL hm₁_pos hda hdb hdc
    have hsg := triple_sum_scale_gcd g₀ a₀ b₀ c₀ L₀ hg₀ ha₀ hb₀ hc₀ hL₀ ha₀b₀ hb₀c₀ hda₀ hdb₀ hdc₀
    have hprim_bnd := primitive_triple_bound a₀ b₀ c₀ ha₀ ha₀b₀ hb₀c₀ hprim
    rw [← ha_eq, ← hb_eq, ← hc_eq, ← hL_eq] at hsg
    rw [← hD_eq] at hsm
    rw [hsm, hsg]
    have hm₁Z : (0 : ℤ) ≤ m₁ := by positivity
    have hg₀Z : (0 : ℤ) ≤ g₀ := by positivity
    have hD_cast : (D : ℤ) = (m₁ : ℤ) * ((g₀ : ℤ) * (3 * L₀ : ℤ)) := by
      rw [hD_eq, hL_eq]; push_cast; ring
    rw [hD_cast]
    calc (m₁ : ℤ) * ((g₀ : ℤ) * _)
        ≤ (m₁ : ℤ) * ((g₀ : ℤ) * (400 * (3 * L₀ : ℤ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprim_bnd hg₀Z) hm₁Z
      _ = 400 * ((m₁ : ℤ) * ((g₀ : ℤ) * (3 * L₀ : ℤ))) := by ring
  have hsum_le_100 : ∑ j ∈ range D, wFn ({a, b, c} ∩ (Icc 1 n).filter fun x => arcPred x D j) ≤ 100 * (D : ℤ) := by
    linarith
  have hsum_eq :
      (∑ j ∈ Finset.range (3 * n.factorial),
        let S := (Finset.Icc 1 n).filter fun x =>
          2 * (3 * n.factorial) < 3 * ((2 * j + 1) * x % (2 * (3 * n.factorial))) ∧
            3 * ((2 * j + 1) * x % (2 * (3 * n.factorial))) < 4 * (3 * n.factorial)
        let H := ({a, b, c} : Finset ℕ) ∩ S
        (-1 : ℤ) ^ ({a, b, c} : Finset ℕ).card *
          (if H.card = 0 then 300 else if H.card = 1 then -300 else
            let R := H.image fun x => x / H.gcd id
            ((([({1,3},95), ({1,4},103), ({1,5},271), ({1,6},93), ({1,8},102),
                ({2,3},62), ({2,5},147), ({3,4},192), ({3,5},295), ({3,7},178),
                ({5,6},11), ({5,7},67), ({5,8},111), ({6,7},234),
                ({1,3,5},235), ({1,4,7},96), ({2,3,7},-125), ({2,3,8},178),
                ({3,4,5},-65), ({3,5,7},-226), ({4,5,6},174), ({5,6,8},-21)] :
                  List (Finset ℕ × ℤ)).find? fun p => p.1 == R).map Prod.snd).getD
              (if H.card = 2 then 164 else 0))) =
      - ∑ j ∈ range D, wFn ({a, b, c} ∩ (Icc 1 n).filter fun x => arcPred x D j) := by
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro j _
    change (-1 : ℤ) ^ ({a, b, c} : Finset ℕ).card * wFn ({a, b, c} ∩ (Icc 1 n).filter fun x => arcPred x D j) = _
    rw [hpow]
    ring
  rw [hsum_eq]
  change -(100 : ℤ) * (D : ℤ) ≤ _
  linarith

#print axioms H1_card_three

end BergerManiT3
