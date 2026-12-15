import Mathlib
import R4_T3_Core
import OMAReductions.R_arxiv_2304_14167_R4

namespace BergerManiT3

open Finset

def arcPred (x D j : ℕ) : Prop :=
  2 * D < 3 * ((2 * j + 1) * x % (2 * D)) ∧
    3 * ((2 * j + 1) * x % (2 * D)) < 4 * D

instance (x D j : ℕ) : Decidable (arcPred x D j) :=
  inferInstanceAs (Decidable (2 * D < 3 * ((2 * j + 1) * x % (2 * D)) ∧
    3 * ((2 * j + 1) * x % (2 * D)) < 4 * D))

lemma arcPred_iff_div (x b j : ℕ) (hx : 0 < x) (hb : 0 < b) :
    arcPred x (3 * b * x) j ↔ b ≤ j % (3 * b) ∧ j % (3 * b) < 2 * b := by
  unfold arcPred
  have hmul : (2 * j + 1) * x % (2 * (3 * b * x)) = ((2 * j + 1) % (6 * b)) * x := by
    rw [show 2 * (3 * b * x) = (6 * b) * x by ring, Nat.mul_mod_mul_right]
  rw [hmul]
  have h1 : 2 * (3 * b * x) < 3 * (((2 * j + 1) % (6 * b)) * x) ↔
      2 * b < (2 * j + 1) % (6 * b) := by
    rw [show 2 * (3 * b * x) = (6 * b) * x by ring,
        show 3 * (((2 * j + 1) % (6 * b)) * x) = (3 * ((2 * j + 1) % (6 * b))) * x by ring,
        Nat.mul_lt_mul_right hx]
    omega
  have h2 : 3 * (((2 * j + 1) % (6 * b)) * x) < 4 * (3 * b * x) ↔
      (2 * j + 1) % (6 * b) < 4 * b := by
    rw [show 4 * (3 * b * x) = (12 * b) * x by ring,
        show 3 * (((2 * j + 1) % (6 * b)) * x) = (3 * ((2 * j + 1) % (6 * b))) * x by ring,
        Nat.mul_lt_mul_right hx]
    omega
  rw [h1, h2]
  have hj : j = 3 * b * (j / (3 * b)) + j % (3 * b) := (Nat.div_add_mod j (3 * b)).symm
  have hmod : (2 * j + 1) % (6 * b) = 2 * (j % (3 * b)) + 1 := by
    conv_lhs => rw [hj]
    rw [show 2 * (3 * b * (j / (3 * b)) + j % (3 * b)) + 1 =
        (6 * b) * (j / (3 * b)) + (2 * (j % (3 * b)) + 1) by ring]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt]
    have := Nat.mod_lt j (by positivity : 0 < 3 * b)
    omega
  rw [hmod]
  omega

lemma wPair_mul_gcd (g u v : ℕ) (hg : 0 < g) (huv : u ≠ v) (hcop : u.Coprime v) :
    wPair (g * u) (g * v) = wPair u v := by
  have hne : g * u ≠ g * v := fun h => huv (Nat.eq_of_mul_eq_mul_left hg h)
  have hc1 : ({g * u, g * v} : Finset ℕ).card = 2 := Finset.card_pair hne
  have hc2 : ({u, v} : Finset ℕ).card = 2 := Finset.card_pair huv
  have hgcd1 : ({g * u, g * v} : Finset ℕ).gcd id = g := by
    have hdvd : g ∣ ({g * u, g * v} : Finset ℕ).gcd id := by
      apply Finset.dvd_gcd
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> exact dvd_mul_right g _
    have hgu : ({g * u, g * v} : Finset ℕ).gcd id ∣ g * u :=
      Finset.gcd_dvd (Finset.mem_insert_self _ _)
    have hgv : ({g * u, g * v} : Finset ℕ).gcd id ∣ g * v :=
      Finset.gcd_dvd (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have hgcd_uv : ({g * u, g * v} : Finset ℕ).gcd id ∣ g := by
      have hm := Nat.dvd_gcd hgu hgv
      rw [Nat.gcd_mul_left, hcop.gcd_eq_one, mul_one] at hm
      exact hm
    exact Nat.dvd_antisymm hgcd_uv hdvd
  have hgcd2 : ({u, v} : Finset ℕ).gcd id = 1 := by
    apply Nat.dvd_one.mp
    rw [← hcop.gcd_eq_one]
    exact Nat.dvd_gcd
      (Finset.gcd_dvd (Finset.mem_insert_self _ _))
      (Finset.gcd_dvd (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
  have him1 : ({g * u, g * v} : Finset ℕ).image (fun x => x / ({g * u, g * v} : Finset ℕ).gcd id) = {u, v} := by
    rw [hgcd1]
    ext z
    simp [Nat.mul_div_cancel_left _ hg]
  have him2 : ({u, v} : Finset ℕ).image (fun x => x / ({u, v} : Finset ℕ).gcd id) = {u, v} := by
    rw [hgcd2]
    ext z
    simp
  unfold wPair wFn
  rw [hc1, hc2, him1, him2]

lemma inclusion_exclusion_three (a b c : ℕ) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (S : Finset ℕ) :
    let H := ({a, b, c} : Finset ℕ) ∩ S
    let iA : ℤ := if a ∈ S then 1 else 0
    let iB : ℤ := if b ∈ S then 1 else 0
    let iC : ℤ := if c ∈ S then 1 else 0
    wFn H =
      300 - 600 * (iA + iB + iC) +
      (900 + wPair a b) * (iA * iB) +
      (900 + wPair a c) * (iA * iC) +
      (900 + wPair b c) * (iB * iC) -
      (1200 + wPair a b + wPair a c + wPair b c - wTriple a b c) * (iA * iB * iC) := by
  intro H iA iB iC
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> by_cases hc : c ∈ S
  · have hH : H = {a, b, c} := by
      dsimp [H]; ext x; simp only [mem_inter, mem_insert, mem_singleton]
      constructor
      · exact fun h => h.1
      · rintro (rfl | rfl | rfl) <;> exact ⟨by simp, ‹_›⟩
    have hcard : H.card = 3 := by
      rw [hH, card_insert_of_notMem (by simp [hab, hac]), card_pair hbc]
    simp only [hH, iA, iB, iC, if_pos ha, if_pos hb, if_pos hc]; dsimp [wTriple]; ring
  · have hH : H = {a, b} := by
      dsimp [H]; ext x; simp only [mem_inter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl, hx⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact absurd hx hc
      · rintro (rfl | rfl) <;> exact ⟨by simp, ‹_›⟩
    simp only [hH, iA, iB, iC, if_pos ha, if_pos hb, if_neg hc]; dsimp [wPair]; ring
  · have hH : H = {a, c} := by
      dsimp [H]; ext x; simp only [mem_inter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl, hx⟩
        · exact Or.inl rfl
        · exact absurd hx hb
        · exact Or.inr rfl
      · rintro (rfl | rfl) <;> exact ⟨by simp, ‹_›⟩
    simp only [hH, iA, iB, iC, if_pos ha, if_neg hb, if_pos hc]; dsimp [wPair]; ring
  · have hH : H = {a} := by
      dsimp [H]; ext x; simp only [mem_inter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl, hx⟩
        · rfl
        · exact absurd hx hb
        · exact absurd hx hc
      · rintro rfl; exact ⟨by simp, ha⟩
    have hcard : H.card = 1 := by rw [hH, card_singleton]
    have hw : wFn H = -300 := by unfold wFn; simp [hcard]
    rw [hw]; simp only [iA, iB, iC, if_pos ha, if_neg hb, if_neg hc]; ring
  · have hH : H = {b, c} := by
      dsimp [H]; ext x; simp only [mem_inter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl, hx⟩
        · exact absurd hx ha
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl) <;> exact ⟨by simp, ‹_›⟩
    simp only [hH, iA, iB, iC, if_neg ha, if_pos hb, if_pos hc]; dsimp [wPair]; ring
  · have hH : H = {b} := by
      dsimp [H]; ext x; simp only [mem_inter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl, hx⟩
        · exact absurd hx ha
        · rfl
        · exact absurd hx hc
      · rintro rfl; exact ⟨by simp, hb⟩
    have hcard : H.card = 1 := by rw [hH, card_singleton]
    have hw : wFn H = -300 := by unfold wFn; simp [hcard]
    rw [hw]; simp only [iA, iB, iC, if_neg ha, if_pos hb, if_neg hc]; ring
  · have hH : H = {c} := by
      dsimp [H]; ext x; simp only [mem_inter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl, hx⟩
        · exact absurd hx ha
        · exact absurd hx hb
        · rfl
      · rintro rfl; exact ⟨by simp, hc⟩
    have hcard : H.card = 1 := by rw [hH, card_singleton]
    have hw : wFn H = -300 := by unfold wFn; simp [hcard]
    rw [hw]; simp only [iA, iB, iC, if_neg ha, if_neg hb, if_pos hc]; ring
  · have hH : H = ∅ := by
      dsimp [H]; ext x; simp only [mem_inter, mem_insert, mem_singleton, notMem_empty, iff_false]
      rintro ⟨rfl | rfl | rfl, hx⟩ <;> contradiction
    have hw : wFn H = 300 := by unfold wFn; simp [hH]
    rw [hw]; simp only [iA, iB, iC, if_neg ha, if_neg hb, if_neg hc]; ring

private lemma mod_mul_add_rem (j₁ r M q : ℕ) (_hq : 0 < q) (hr : r < q) (hM : 0 < M) :
    (j₁ * q + r) % (M * q) = (j₁ % M) * q + r := by
  have hj : j₁ = M * (j₁ / M) + j₁ % M := (Nat.div_add_mod j₁ M).symm
  have he : j₁ * q + r = (M * q) * (j₁ / M) + ((j₁ % M) * q + r) := by
    conv_lhs => rw [hj]
    ring
  rw [he, Nat.mul_add_mod, Nat.mod_eq_of_lt]
  have hlt : j₁ % M < M := Nat.mod_lt j₁ hM
  calc
    (j₁ % M) * q + r < (j₁ % M) * q + q := Nat.add_lt_add_left hr _
    _ = (j₁ % M + 1) * q := by ring
    _ ≤ M * q := Nat.mul_le_mul_right q hlt

private lemma mul_sum_mod_block (D m : ℕ) (f : ℕ → ℤ) :
    ∑ j ∈ range (D * m), f j = ∑ q ∈ range D, ∑ r ∈ range m, f (q * m + r) := by
  induction D with
  | zero => simp
  | succ D ih => rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]

lemma single_count_on_D (x L : ℕ) (hx : 0 < x) (hdvd : x ∣ L) (hL : 0 < L) :
    3 * (∑ j ∈ range (3 * L), if arcPred x (3 * L) j then (1 : ℤ) else 0) = (3 * L : ℤ) := by
  rcases hdvd with ⟨b, hbL⟩
  have hb : 0 < b := by
    by_contra h
    have hb0 : b = 0 := by omega
    rw [hb0, mul_zero] at hbL
    omega
  have hD : 3 * L = 3 * b * x := by rw [hbL]; ring
  have h3L : 3 * L = (3 * x) * b := by rw [hbL]; ring
  rw [h3L, mul_sum_mod_block]
  have hin : ∀ s ∈ range (3 * x),
      (∑ r ∈ range b, if arcPred x ((3 * x) * b) (s * b + r) then (1 : ℤ) else 0) =
        (b : ℤ) * (if s % 3 = 1 then 1 else 0) := by
    intro s _
    have hconst : ∀ r ∈ range b,
        (if arcPred x ((3 * x) * b) (s * b + r) then (1 : ℤ) else 0) =
          (if s % 3 = 1 then 1 else 0) := by
      intro r hr
      have hr' : r < b := mem_range.mp hr
      have hc : arcPred x ((3 * x) * b) (s * b + r) ↔ s % 3 = 1 := by
        rw [show (3 * x) * b = 3 * b * x by ring, arcPred_iff_div x b (s * b + r) hx hb]
        rw [mod_mul_add_rem s r 3 b hb hr' (by decide)]
        have hm := Nat.mod_lt s (by decide : 0 < 3)
        constructor
        · intro ⟨h1, h2⟩
          rcases (show s % 3 = 0 ∨ s % 3 = 1 ∨ s % 3 = 2 by omega) with h | h | h
          · rw [h, zero_mul, zero_add] at h1; omega
          · exact h
          · rw [h] at h2; nlinarith
        · intro h
          rw [h, one_mul]
          omega
      simp only [hc]
    rw [sum_congr rfl hconst, sum_const, card_range, nsmul_eq_mul]
  rw [sum_congr rfl hin, ← mul_sum]
  have hs3 : ∑ s ∈ range (3 * x), (if s % 3 = 1 then (1 : ℤ) else 0) = x := by
    rw [show 3 * x = x * 3 by ring, mul_sum_mod_block]
    have hblock : ∀ q ∈ range x, ∑ r ∈ range 3, (if (q * 3 + r) % 3 = 1 then (1 : ℤ) else 0) = 1 := by
      intro q _
      simp only [sum_range_succ, sum_range_zero, zero_add]
      rw [if_neg (by omega : ¬ (q * 3 + 0) % 3 = 1),
          if_pos (by omega : (q * 3 + 1) % 3 = 1),
          if_neg (by omega : ¬ (q * 3 + 2) % 3 = 1)]
      norm_num
    rw [sum_congr rfl hblock, sum_const, card_range, nsmul_eq_mul, mul_one]
  rw [hs3]
  have h1 : (b : ℤ) * x * 3 = ((x * b : ℕ) : ℤ) * 3 := by push_cast; ring
  have h2 : (3 * L : ℤ) = ((x * b : ℕ) : ℤ) * 3 := by rw [hbL]; push_cast; ring
  linarith

private lemma block_lo_hi (v j r q : ℕ) (hr : r < q) :
    (v * q ≤ j * q + r ↔ v ≤ j) ∧ (j * q + r < 2 * (v * q) ↔ j < 2 * v) := by
  constructor <;> constructor <;> intro h
  · by_contra hh
    have h1 : (j + 1) * q ≤ v * q := Nat.mul_le_mul_right q (by omega)
    rw [Nat.add_mul, one_mul] at h1
    omega
  · have h1 := Nat.mul_le_mul_right q h; omega
  · by_contra hh
    have h1 : (2 * v) * q ≤ j * q := Nat.mul_le_mul_right q (by omega)
    rw [Nat.mul_assoc] at h1
    omega
  · have h1 : (j + 1) * q ≤ (2 * v) * q := Nat.mul_le_mul_right q (by omega)
    rw [Nat.add_mul, one_mul, Nat.mul_assoc] at h1
    omega

private lemma arcPred_block (x v q j₁ r : ℕ) (hx : 0 < x) (hv : 0 < v) (hq : 0 < q) (hr : r < q) :
    arcPred x (3 * (v * q) * x) (j₁ * q + r) ↔ v ≤ j₁ % (3 * v) ∧ j₁ % (3 * v) < 2 * v := by
  rw [arcPred_iff_div x (v * q) (j₁ * q + r) hx (Nat.mul_pos hv hq)]
  rw [show 3 * (v * q) = (3 * v) * q by ring, mod_mul_add_rem j₁ r (3 * v) q hq hr (by positivity)]
  have hb := block_lo_hi v (j₁ % (3 * v)) r q hr
  rw [hb.1, hb.2]

lemma pair_count_on_D (a b L : ℕ) (ha : 0 < a) (hb : 0 < b) (hda : a ∣ L) (hdb : b ∣ L) (hL : 0 < L) :
    let g := a.gcd b
    let u := a / g
    let v := b / g
    (9 * (u : ℤ) * v) *
      (∑ j ∈ range (3 * L), if arcPred a (3 * L) j ∧ arcPred b (3 * L) j then (1 : ℤ) else 0) =
      (3 * L : ℤ) * ((u : ℤ) * v + 2 * chi3 u * chi3 v) := by
  intro g u v
  have hg : 0 < g := Nat.gcd_pos_of_pos_left b ha
  have hu : 0 < u := Nat.div_pos (Nat.gcd_le_left b ha) hg
  have hv : 0 < v := Nat.div_pos (Nat.gcd_le_right a hb) hg
  have hcop : u.Coprime v := Nat.coprime_div_gcd_div_gcd hg
  have ha_eq : a = u * g := (Nat.div_mul_cancel (Nat.gcd_dvd_left a b)).symm
  have hb_eq : b = v * g := (Nat.div_mul_cancel (Nat.gcd_dvd_right a b)).symm
  have hlcm_dvd : a.lcm b ∣ L := Nat.lcm_dvd hda hdb
  have hlcm_eq : a.lcm b = u * v * g := by
    have h1 := Nat.gcd_mul_lcm a b
    have h2 : a * b = g * (u * v * g) := by rw [ha_eq, hb_eq]; ring
    rw [h2] at h1
    exact Nat.eq_of_mul_eq_mul_left hg h1
  rw [hlcm_eq] at hlcm_dvd
  rcases hlcm_dvd with ⟨q, hLq⟩
  have hq : 0 < q := by
    by_contra h
    have hq0 : q = 0 := by omega
    rw [hq0, mul_zero] at hLq
    omega
  let Ma := v * q
  let Mb := u * q
  have hLa : L = Ma * a := by rw [hLq, ha_eq]; ring
  have hLb : L = Mb * b := by rw [hLq, hb_eq]; ring
  have h3La : 3 * L = 3 * Ma * a := by rw [hLa]; ring
  have h3Lb : 3 * L = 3 * Mb * b := by rw [hLb]; ring
  have h3L_q : 3 * L = (g * (v * u * 3)) * q := by rw [hLq]; ring
  have hMa : 0 < Ma := Nat.mul_pos hv hq
  have hMb : 0 < Mb := Nat.mul_pos hu hq
  rw [h3L_q, mul_sum_mod_block]
  have hq_block : ∀ j₁ ∈ range (g * (v * u * 3)),
      (∑ r ∈ range q,
        if arcPred a ((g * (v * u * 3)) * q) (j₁ * q + r) ∧
           arcPred b ((g * (v * u * 3)) * q) (j₁ * q + r)
        then (1 : ℤ) else 0) =
      (q : ℤ) * (if v ≤ j₁ % (3 * v) ∧ j₁ % (3 * v) < 2 * v ∧
                    u ≤ j₁ % (3 * u) ∧ j₁ % (3 * u) < 2 * u
                 then 1 else 0) := by
    intro j₁ _
    have hconst : ∀ r ∈ range q,
        (if arcPred a ((g * (v * u * 3)) * q) (j₁ * q + r) ∧
            arcPred b ((g * (v * u * 3)) * q) (j₁ * q + r)
         then (1 : ℤ) else 0) =
        (if v ≤ j₁ % (3 * v) ∧ j₁ % (3 * v) < 2 * v ∧
            u ≤ j₁ % (3 * u) ∧ j₁ % (3 * u) < 2 * u
         then 1 else 0) := by
      intro r hr
      have hr' : r < q := mem_range.mp hr
      have hPa : arcPred a ((g * (v * u * 3)) * q) (j₁ * q + r) ↔
          v ≤ j₁ % (3 * v) ∧ j₁ % (3 * v) < 2 * v := by
        have hEq : (g * (v * u * 3)) * q = 3 * (v * q) * a := by rw [ha_eq]; ring
        rw [hEq]
        exact arcPred_block a v q j₁ r ha hv hq hr'
      have hPb : arcPred b ((g * (v * u * 3)) * q) (j₁ * q + r) ↔
          u ≤ j₁ % (3 * u) ∧ j₁ % (3 * u) < 2 * u := by
        have hEq : (g * (v * u * 3)) * q = 3 * (u * q) * b := by rw [hb_eq]; ring
        rw [hEq]
        exact arcPred_block b u q j₁ r hb hu hq hr'
      simp only [hPa, hPb, and_assoc]
    rw [sum_congr rfl hconst, sum_const, card_range, nsmul_eq_mul]
  rw [sum_congr rfl hq_block, ← mul_sum, mul_sum_mod_block]
  have hg_block : ∀ s ∈ range g,
      (∑ j₂ ∈ range (v * u * 3),
        if v ≤ (s * (v * u * 3) + j₂) % (3 * v) ∧ (s * (v * u * 3) + j₂) % (3 * v) < 2 * v ∧
           u ≤ (s * (v * u * 3) + j₂) % (3 * u) ∧ (s * (v * u * 3) + j₂) % (3 * u) < 2 * u
        then (1 : ℤ) else 0) =
      ∑ j₂ ∈ range (v * u * 3),
        if v ≤ j₂ % (3 * v) ∧ j₂ % (3 * v) < 2 * v ∧
           u ≤ j₂ % (3 * u) ∧ j₂ % (3 * u) < 2 * u
        then (1 : ℤ) else 0 := by
    intro s _
    apply sum_congr rfl
    intro j₂ _
    have mv : (s * (v * u * 3) + j₂) % (3 * v) = j₂ % (3 * v) := by
      rw [show s * (v * u * 3) + j₂ = (3 * v) * (s * u) + j₂ by ring, Nat.mul_add_mod]
    have mu : (s * (v * u * 3) + j₂) % (3 * u) = j₂ % (3 * u) := by
      rw [show s * (v * u * 3) + j₂ = (3 * u) * (s * v) + j₂ by ring, Nat.mul_add_mod]
    rw [mv, mu]
  rw [sum_congr rfl hg_block, sum_const, card_range, nsmul_eq_mul]
  have hcov := OMA.R_arxiv_2304_14167_R4.coprime_grid_pair_count v u hv hu hcop.symm
  have hchi_eq :
      ((if u % 3 = 1 then (1 : ℤ) else if u % 3 = 2 then -1 else 0)) = chi3 u ∧
      ((if v % 3 = 1 then (1 : ℤ) else if v % 3 = 2 then -1 else 0)) = chi3 v :=
    ⟨rfl, rfl⟩
  rw [hchi_eq.1, hchi_eq.2] at hcov
  have h3L_cast : (3 * L : ℤ) = (3 : ℤ) * (u : ℤ) * (v : ℤ) * (g : ℤ) * (q : ℤ) := by
    exact_mod_cast (show 3 * L = 3 * u * v * g * q by rw [hLq]; ring)
  rw [h3L_cast]
  calc
    9 * (u : ℤ) * (v : ℤ) * ((q : ℤ) * ((g : ℤ) *
        ∑ j₂ ∈ range (v * u * 3),
          if v ≤ j₂ % (3 * v) ∧ j₂ % (3 * v) < 2 * v ∧
             u ≤ j₂ % (3 * u) ∧ j₂ % (3 * u) < 2 * u
          then (1 : ℤ) else 0))
      = (3 * (u : ℤ) * (v : ℤ) * (g : ℤ) * (q : ℤ)) *
          (3 * ∑ j₂ ∈ range (v * u * 3),
            if v ≤ j₂ % (3 * v) ∧ j₂ % (3 * v) < 2 * v ∧
               u ≤ j₂ % (3 * u) ∧ j₂ % (3 * u) < 2 * u
            then (1 : ℤ) else 0) := by ring
    _ = (3 * (u : ℤ) * (v : ℤ) * (g : ℤ) * (q : ℤ)) *
          ((v : ℤ) * (u : ℤ) + 2 * chi3 v * chi3 u) := by rw [hcov]
    _ = (3 * (u : ℤ) * (v : ℤ) * (g : ℤ) * (q : ℤ)) *
          ((u : ℤ) * (v : ℤ) + 2 * chi3 u * chi3 v) := by ring

lemma pair_term_le_133 (a b L : ℕ) (ha : 0 < a) (hab : a < b) (hda : a ∣ L) (hdb : b ∣ L) (hL : 0 < L)
    (hnot : (a / a.gcd b, b / a.gcd b) ∉ ({(1,4),(1,7),(1,10),(2,5),(1,13)} : Finset (ℕ × ℕ))) :
    (900 + wPair a b) *
      (∑ j ∈ range (3 * L), if arcPred a (3 * L) j ∧ arcPred b (3 * L) j then (1 : ℤ) else 0) ≤
      133 * (3 * L : ℤ) := by
  let g := a.gcd b
  let u := a / g
  let v := b / g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left b ha
  have hu : 0 < u := Nat.div_pos (Nat.gcd_le_left b ha) hg
  have hv : 0 < v := Nat.div_pos (Nat.gcd_le_right a (lt_trans ha hab)) hg
  have huv : u < v := by
    have ha_eq : a = g * u := (Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)).symm
    have hb_eq : b = g * v := (Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)).symm
    nlinarith
  have hcop : u.Coprime v := Nat.coprime_div_gcd_div_gcd hg
  have ha_eq : a = g * u := (Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)).symm
  have hb_eq : b = g * v := (Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)).symm
  have hw : wPair a b = wPair u v := by
    rw [ha_eq, hb_eq]
    exact wPair_mul_gcd g u v hg huv.ne hcop
  have hcnt := pair_count_on_D a b L ha (lt_trans ha hab) hda hdb hL
  have h1197 := pair_le_1197 u v hu huv hcop hnot
  have h9uv : (0 : ℤ) < 9 * (u : ℤ) * v := by positivity
  have hD : (0 : ℤ) ≤ (3 * L : ℤ) := by positivity
  rw [← hw] at h1197
  have hmul : (9 * (u : ℤ) * v) * ((900 + wPair a b) *
      (∑ j ∈ range (3 * L), if arcPred a (3 * L) j ∧ arcPred b (3 * L) j then (1 : ℤ) else 0)) ≤
      (9 * (u : ℤ) * v) * (133 * (3 * L : ℤ)) := by
    calc
      (9 * (u : ℤ) * v) * ((900 + wPair a b) *
          (∑ j ∈ range (3 * L), if arcPred a (3 * L) j ∧ arcPred b (3 * L) j then (1 : ℤ) else 0))
        = (900 + wPair a b) * ((9 * (u : ℤ) * v) *
            (∑ j ∈ range (3 * L), if arcPred a (3 * L) j ∧ arcPred b (3 * L) j then (1 : ℤ) else 0)) := by ring
      _ = (3 * L : ℤ) * ((900 + wPair a b) * ((u : ℤ) * v + 2 * chi3 u * chi3 v)) := by
            rw [hcnt]; ring
      _ ≤ (3 * L : ℤ) * (1197 * (u : ℤ) * v) := mul_le_mul_of_nonneg_left h1197 hD
      _ = (9 * (u : ℤ) * v) * (133 * (3 * L : ℤ)) := by ring
  exact le_of_mul_le_mul_left hmul h9uv

end BergerManiT3
