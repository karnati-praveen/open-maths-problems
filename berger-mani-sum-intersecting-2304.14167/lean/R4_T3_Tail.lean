import Mathlib
import R4_T3_Poly
import R4_T3_Grid
import R4_T3_Trig
import R4_T3_Finite

namespace BergerManiT3

open Finset

lemma mul_sum_mod_block (D m : ℕ) (f : ℕ → ℤ) :
    ∑ j ∈ range (D * m), f j = ∑ q ∈ range D, ∑ r ∈ range m, f (q * m + r) := by
  induction D with
  | zero => simp
  | succ D ih => rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]

lemma block_lo_hi (v j r q : ℕ) (hr : r < q) :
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

lemma arcPred_block (x v q j₁ r : ℕ) (hx : 0 < x) (hv : 0 < v) (hq : 0 < q) (hr : r < q) :
    arcPred x (3 * (v * q) * x) (j₁ * q + r) ↔ v ≤ j₁ % (3 * v) ∧ j₁ % (3 * v) < 2 * v := by
  rw [arcPred_iff_div x (v * q) (j₁ * q + r) hx (Nat.mul_pos hv hq)]
  rw [show 3 * (v * q) = (3 * v) * q by ring]
  have hj : j₁ = 3 * v * (j₁ / (3 * v)) + j₁ % (3 * v) := (Nat.div_add_mod j₁ (3 * v)).symm
  have hmod : (j₁ * q + r) % (3 * v * q) = (j₁ % (3 * v)) * q + r := by
    have he : j₁ * q + r = (3 * v * q) * (j₁ / (3 * v)) + ((j₁ % (3 * v)) * q + r) := by
      conv_lhs => rw [hj]
      ring
    rw [he, Nat.mul_add_mod, Nat.mod_eq_of_lt]
    have hlt : j₁ % (3 * v) < 3 * v := Nat.mod_lt j₁ (by positivity)
    calc (j₁ % (3 * v)) * q + r < (j₁ % (3 * v)) * q + q := Nat.add_lt_add_left hr _
      _ = (j₁ % (3 * v) + 1) * q := by ring
      _ ≤ 3 * v * q := Nat.mul_le_mul_right q hlt
  rw [hmod]
  have hb := block_lo_hi v (j₁ % (3 * v)) r q hr
  rw [hb.1, hb.2]

lemma fastW2_le_164_of_ge16 (u v : ℕ) (h16 : 16 ≤ u * v) (h37 : (u, v) ≠ (3, 7)) (h67 : (u, v) ≠ (6, 7)) :
    fastW2 u v ≤ 164 := by
  unfold fastW2
  split <;> first
    | omega
    | (exfalso; apply h37; rfl)
    | (exfalso; apply h67; rfl)

lemma wPair_comm (a b : ℕ) : wPair a b = wPair b a := by
  unfold wPair
  rw [Finset.pair_comm]

lemma gcd_mul_left_cancel_of_coprime (g w z : ℕ) (hcop : g.Coprime z) :
    (g * w).gcd z = w.gcd z := by
  apply Nat.dvd_antisymm
  · apply Nat.dvd_gcd
    · exact (hcop.coprime_dvd_right (Nat.gcd_dvd_right (g * w) z)).symm.dvd_of_dvd_mul_left (Nat.gcd_dvd_left (g * w) z)
    · exact Nat.gcd_dvd_right _ _
  · exact Nat.dvd_gcd (dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) g) (Nat.gcd_dvd_right _ _)

set_option maxHeartbeats 1000000 in
lemma pair_term_tail_bound (g w v z L' : ℕ) (hg : 0 < g) (hw : 0 < w) (hwv : w ≤ v) (hz : 0 < z)
    (hcop : g.Coprime z) (h16 : 16 * v ≤ g * z) (hne : g * w ≠ z)
    (hnot37 : (min (g * w) z / ((g * w).gcd z), max (g * w) z / ((g * w).gcd z)) ≠ (3, 7))
    (hnot67 : (min (g * w) z / ((g * w).gcd z), max (g * w) z / ((g * w).gcd z)) ≠ (6, 7))
    (hdw : g * w ∣ L') (hdz : z ∣ L') (hL' : 0 < L') :
    (900 + (wPair (g * w) z : ℝ)) *
      (∑ j ∈ range (3 * L'), if arcPred (g * w) (3 * L') j ∧ arcPred z (3 * L') j then (1 : ℝ) else 0) ≤
      (3 * (L' : ℝ)) * (1064 / 9 + 2128 * (w : ℝ) / (9 * (g : ℝ) * (z : ℝ))) := by
  let a' := min (g * w) z
  let b' := max (g * w) z
  have ha' : 0 < a' := lt_min (Nat.mul_pos hg hw) hz
  have hb' : 0 < b' := lt_max_of_lt_left (Nat.mul_pos hg hw)
  have hab' : a' < b' := by
    dsimp [a', b']
    rcases lt_or_gt_of_ne hne with h | h <;> simp [min_eq_left, min_eq_right, max_eq_left, max_eq_right, h.le, h]
  have hmul' : a' * b' = g * w * z := by
    dsimp [a', b']; exact min_mul_max (g * w) z
  have hgcd_eq : a'.gcd b' = (g * w).gcd z := by
    dsimp [a', b']
    rcases le_total (g * w) z with h | h <;> simp [h, Nat.gcd_comm]
  have hgcd_cancel : (g * w).gcd z = w.gcd z := gcd_mul_left_cancel_of_coprime g w z hcop
  let d := a'.gcd b'
  have hd : 0 < d := Nat.gcd_pos_of_pos_left b' ha'
  have hdw_dvd : d ∣ w := by rw [show d = w.gcd z from hgcd_eq.trans hgcd_cancel]; exact Nat.gcd_dvd_left w z
  have hdw_le : d ≤ w := Nat.le_of_dvd hw hdw_dvd
  let u' := a' / d
  let v' := b' / d
  have hu' : 0 < u' := Nat.div_pos (Nat.gcd_le_left b' ha') hd
  have hv' : 0 < v' := Nat.div_pos (Nat.gcd_le_right a' hb') hd
  have hu'v' : u' < v' := by
    have h1 : a' = d * u' := (Nat.mul_div_cancel' (Nat.gcd_dvd_left a' b')).symm
    have h2 : b' = d * v' := (Nat.mul_div_cancel' (Nat.gcd_dvd_right a' b')).symm
    nlinarith
  have hcop' : u'.Coprime v' := Nat.coprime_div_gcd_div_gcd hd
  have hprod_d : u' * v' * d * d = g * w * z := by
    have h1 : a' = d * u' := (Nat.mul_div_cancel' (Nat.gcd_dvd_left a' b')).symm
    have h2 : b' = d * v' := (Nat.mul_div_cancel' (Nat.gcd_dvd_right a' b')).symm
    calc u' * v' * d * d = (d * u') * (d * v') := by ring
      _ = a' * b' := by rw [← h1, ← h2]
      _ = g * w * z := hmul'
  have h16' : 16 ≤ u' * v' := by
    have hd2 : d * d ≤ w * w := Nat.mul_le_mul hdw_le hdw_le
    have h16w : 16 * d * d ≤ u' * v' * d * d := by
      calc 16 * d * d = 16 * (d * d) := by ring
        _ ≤ 16 * (w * w) := Nat.mul_le_mul_left 16 hd2
        _ = (16 * w) * w := by ring
        _ ≤ (16 * v) * w := Nat.mul_le_mul_right w (Nat.mul_le_mul_left 16 hwv)
        _ ≤ (g * z) * w := Nat.mul_le_mul_right w h16
        _ = g * w * z := by ring
        _ = u' * v' * d * d := hprod_d.symm
    nlinarith
  have hnot37' : (u', v') ≠ (3, 7) := by rwa [← hgcd_eq] at hnot37
  have hnot67' : (u', v') ≠ (6, 7) := by rwa [← hgcd_eq] at hnot67
  have hw_le : wPair (g * w) z ≤ 164 := by
    have heq : wPair (g * w) z = wPair a' b' := by
      dsimp [a', b']
      rcases le_total (g * w) z with h | h
      · simp [min_eq_left h, max_eq_right h]
      · simp [min_eq_right h, max_eq_left h, wPair_comm]
    rw [heq, ← fastW2_eq_wPair a' b' ha' hab']
    exact fastW2_le_164_of_ge16 u' v' h16' hnot37' hnot67'
  have hcnt := pair_count_on_D a' b' L' ha' hb'
    (by dsimp [a']; rcases le_total (g * w) z with h | h <;> simp [h, hdw, hdz])
    (by dsimp [b']; rcases le_total (g * w) z with h | h <;> simp [h, hdw, hdz]) hL'
  have hsum_eq :
      (∑ j ∈ range (3 * L'), if arcPred (g * w) (3 * L') j ∧ arcPred z (3 * L') j then (1 : ℤ) else 0) =
      (∑ j ∈ range (3 * L'), if arcPred a' (3 * L') j ∧ arcPred b' (3 * L') j then (1 : ℤ) else 0) := by
    apply sum_congr rfl
    intro j _
    dsimp [a', b']
    rcases le_total (g * w) z with h | h <;> simp [h, and_comm]
  have hcnt' : (9 * (u' : ℝ) * (v' : ℝ)) *
      (∑ j ∈ range (3 * L'), if arcPred (g * w) (3 * L') j ∧ arcPred z (3 * L') j then (1 : ℝ) else 0) =
      (3 * (L' : ℝ)) * ((u' : ℝ) * (v' : ℝ) + 2 * (chi3 u' : ℝ) * (chi3 v' : ℝ)) := by
    have hsum_eqR :
        (∑ j ∈ range (3 * L'), if arcPred (g * w) (3 * L') j ∧ arcPred z (3 * L') j then (1 : ℝ) else 0) =
        (∑ j ∈ range (3 * L'), if arcPred a' (3 * L') j ∧ arcPred b' (3 * L') j then (1 : ℝ) else 0) := by
      apply sum_congr rfl
      intro j _
      dsimp [a', b']
      rcases le_total (g * w) z with h | h <;> simp [h, and_comm]
    rw [hsum_eqR]
    have hcntZ := hcnt
    dsimp only at hcntZ
    change (9 * (u' : ℤ) * (v' : ℤ)) * _ = (3 * (L' : ℤ)) * ((u' : ℤ) * (v' : ℤ) + 2 * chi3 u' * chi3 v') at hcntZ
    have hr : ((∑ j ∈ range (3 * L'), if arcPred a' (3 * L') j ∧ arcPred b' (3 * L') j then (1 : ℤ) else 0 : ℤ) : ℝ) =
        ∑ j ∈ range (3 * L'), if arcPred a' (3 * L') j ∧ arcPred b' (3 * L') j then (1 : ℝ) else 0 := by
      push_cast; rfl
    have := congrArg (Int.cast (R := ℝ)) hcntZ
    push_cast at this
    simpa [hr] using this
  have hchi : (chi3 u' : ℝ) * (chi3 v' : ℝ) ≤ 1 := by
    have cu := chi3_bound u'; have cv := chi3_bound v'
    have cu' : (-1 : ℝ) ≤ chi3 u' ∧ (chi3 u' : ℝ) ≤ 1 := ⟨by exact_mod_cast cu.1, by exact_mod_cast cu.2⟩
    have cv' : (-1 : ℝ) ≤ chi3 v' ∧ (chi3 v' : ℝ) ≤ 1 := ⟨by exact_mod_cast cv.1, by exact_mod_cast cv.2⟩
    nlinarith
  have hw_nonneg : 0 ≤ 900 + (wPair (g * w) z : ℝ) := by
    have hne' : a' ≠ b' := hab'.ne
    have hwp : wPair (g * w) z = wPair a' b' := by
      dsimp [a', b']; rcases le_total (g * w) z with h | h <;> simp [h, wPair_comm]
    have hbnd := (wFn_pair_bounds {a', b'} (Finset.card_pair hne')).1
    change 11 ≤ wPair a' b' at hbnd
    rw [← hwp] at hbnd
    have : (11 : ℝ) ≤ wPair (g * w) z := by exact_mod_cast hbnd
    linarith
  have hw_leR : 900 + (wPair (g * w) z : ℝ) ≤ 1064 := by
    have : (wPair (g * w) z : ℝ) ≤ 164 := by exact_mod_cast hw_le
    linarith
  have hd_mul : (g : ℝ) * (z : ℝ) ≤ (u' : ℝ) * (v' : ℝ) * (w : ℝ) := by
    have hd_nat : g * z ≤ u' * v' * w := by
      have hdsq : d * d ≤ w * w := Nat.mul_le_mul hdw_le hdw_le
      have h_all : w * (g * z) ≤ w * (u' * v' * w) := by
        calc w * (g * z) = g * w * z := by ring
          _ = u' * v' * (d * d) := by rw [← hprod_d]; ring
          _ ≤ u' * v' * (w * w) := Nat.mul_le_mul_left _ hdsq
          _ = w * (u' * v' * w) := by ring
      exact Nat.le_of_mul_le_mul_left h_all hw
    exact_mod_cast hd_nat
  have hden_pos : (0 : ℝ) < 9 * (u' : ℝ) * (v' : ℝ) * (g : ℝ) * (z : ℝ) := by positivity
  have hS_nonneg : 0 ≤ ∑ j ∈ range (3 * L'), if arcPred (g * w) (3 * L') j ∧ arcPred z (3 * L') j then (1 : ℝ) else 0 := by
    apply sum_nonneg; intro _ _; split_ifs <;> norm_num
  have hLHS :
      (9 * (u' : ℝ) * (v' : ℝ) * (g : ℝ) * (z : ℝ)) * ((900 + (wPair (g * w) z : ℝ)) *
        (∑ j ∈ range (3 * L'), if arcPred (g * w) (3 * L') j ∧ arcPred z (3 * L') j then (1 : ℝ) else 0)) ≤
      (9 * (u' : ℝ) * (v' : ℝ) * (g : ℝ) * (z : ℝ)) *
        ((3 * (L' : ℝ)) * (1064 / 9 + 2128 * (w : ℝ) / (9 * (g : ℝ) * (z : ℝ)))) := by
    have hL1 : (9 * (u' : ℝ) * (v' : ℝ) * (g : ℝ) * (z : ℝ)) * ((900 + (wPair (g * w) z : ℝ)) *
        (∑ j ∈ range (3 * L'), if arcPred (g * w) (3 * L') j ∧ arcPred z (3 * L') j then (1 : ℝ) else 0)) =
        (g : ℝ) * (z : ℝ) * (900 + (wPair (g * w) z : ℝ)) *
          ((9 * (u' : ℝ) * (v' : ℝ)) * (∑ j ∈ range (3 * L'), if arcPred (g * w) (3 * L') j ∧ arcPred z (3 * L') j then (1 : ℝ) else 0)) := by ring
    rw [hL1, hcnt']
    have hStep1 : (g : ℝ) * (z : ℝ) * (900 + (wPair (g * w) z : ℝ)) *
        ((3 * (L' : ℝ)) * ((u' : ℝ) * (v' : ℝ) + 2 * (chi3 u' : ℝ) * (chi3 v' : ℝ))) ≤
        (g : ℝ) * (z : ℝ) * 1064 * ((3 * (L' : ℝ)) * ((u' : ℝ) * (v' : ℝ) + 2)) := by
      have hp1 : 0 ≤ (g : ℝ) * (z : ℝ) * (3 * (L' : ℝ)) := by positivity
      have huv2 : 0 ≤ (u' : ℝ) * (v' : ℝ) + 2 * (chi3 u' : ℝ) * (chi3 v' : ℝ) := by
        have h16R : (16 : ℝ) ≤ (u' : ℝ) * (v' : ℝ) := by exact_mod_cast h16'
        have cu := chi3_bound u'; have cv := chi3_bound v'
        have cu' : (-1 : ℝ) ≤ chi3 u' ∧ (chi3 u' : ℝ) ≤ 1 := ⟨by exact_mod_cast cu.1, by exact_mod_cast cu.2⟩
        have cv' : (-1 : ℝ) ≤ chi3 v' ∧ (chi3 v' : ℝ) ≤ 1 := ⟨by exact_mod_cast cv.1, by exact_mod_cast cv.2⟩
        nlinarith [cu'.1, cu'.2, cv'.1, cv'.2]
      have hc1 : (u' : ℝ) * (v' : ℝ) + 2 * (chi3 u' : ℝ) * (chi3 v' : ℝ) ≤ (u' : ℝ) * (v' : ℝ) + 2 := by linarith
      have hm1 : (900 + (wPair (g * w) z : ℝ)) * ((u' : ℝ) * (v' : ℝ) + 2 * (chi3 u' : ℝ) * (chi3 v' : ℝ)) ≤
          1064 * ((u' : ℝ) * (v' : ℝ) + 2) := by
        nlinarith
      calc _ = ((g : ℝ) * (z : ℝ) * (3 * (L' : ℝ))) *
              ((900 + (wPair (g * w) z : ℝ)) * ((u' : ℝ) * (v' : ℝ) + 2 * (chi3 u' : ℝ) * (chi3 v' : ℝ))) := by ring
        _ ≤ ((g : ℝ) * (z : ℝ) * (3 * (L' : ℝ))) * (1064 * ((u' : ℝ) * (v' : ℝ) + 2)) :=
              mul_le_mul_of_nonneg_left hm1 hp1
        _ = _ := by ring
    have hg0 : (g : ℝ) ≠ 0 := by exact_mod_cast hg.ne'
    have hz0 : (z : ℝ) ≠ 0 := by exact_mod_cast hz.ne'
    have hR1 : (9 * (u' : ℝ) * (v' : ℝ) * (g : ℝ) * (z : ℝ)) *
        ((3 * (L' : ℝ)) * (1064 / 9 + 2128 * (w : ℝ) / (9 * (g : ℝ) * (z : ℝ)))) =
        (3 * (L' : ℝ)) * (1064 * (u' : ℝ) * (v' : ℝ) * (g : ℝ) * (z : ℝ) + 2128 * (u' : ℝ) * (v' : ℝ) * (w : ℝ)) := by
      field_simp [hg0, hz0]
    rw [hR1]
    have hStep2 : (g : ℝ) * (z : ℝ) * 1064 * ((3 * (L' : ℝ)) * ((u' : ℝ) * (v' : ℝ) + 2)) ≤
        (3 * (L' : ℝ)) * (1064 * (u' : ℝ) * (v' : ℝ) * (g : ℝ) * (z : ℝ) + 2128 * (u' : ℝ) * (v' : ℝ) * (w : ℝ)) := by
      have h3L0 : (0 : ℝ) ≤ 3 * (L' : ℝ) := by positivity
      have hdiff : (g : ℝ) * (z : ℝ) * 1064 * ((u' : ℝ) * (v' : ℝ) + 2) ≤
          1064 * (u' : ℝ) * (v' : ℝ) * (g : ℝ) * (z : ℝ) + 2128 * (u' : ℝ) * (v' : ℝ) * (w : ℝ) := by
        linarith [hd_mul]
      calc _ = (3 * (L' : ℝ)) * ((g : ℝ) * (z : ℝ) * 1064 * ((u' : ℝ) * (v' : ℝ) + 2)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hdiff h3L0
    exact hStep1.trans hStep2
  exact le_of_mul_le_mul_left hLHS hden_pos

def bad5Ico (u v q₁ : ℕ) : List (ℕ × ℕ) :=
  match u, v with
  | 1, 4 => [(4 * q₁, 5 * q₁), (7 * q₁, 8 * q₁)]
  | 1, 7 => [(7 * q₁, 8 * q₁), (10 * q₁, 11 * q₁), (13 * q₁, 14 * q₁)]
  | 1, 10 => [(10 * q₁, 11 * q₁), (13 * q₁, 14 * q₁), (16 * q₁, 17 * q₁), (19 * q₁, 20 * q₁)]
  | 2, 5 => [(8 * q₁, 10 * q₁), (20 * q₁, 22 * q₁)]
  | 1, 13 => [(13 * q₁, 14 * q₁), (16 * q₁, 17 * q₁), (19 * q₁, 20 * q₁), (22 * q₁, 23 * q₁), (25 * q₁, 26 * q₁)]
  | _, _ => []

def inBad5Mod (u v j₁ : ℕ) : Bool :=
  decide (v ≤ j₁ % (3 * v) ∧ j₁ % (3 * v) < 2 * v ∧ u ≤ j₁ % (3 * u) ∧ j₁ % (3 * u) < 2 * u)

def bad5IcoCheck : Bool :=
  bad5List.all fun (u, v) =>
    (List.range (3 * u * v)).all fun j₁ =>
      inBad5Mod u v j₁ == (bad5Ico u v 1).any fun p => decide (p.1 ≤ j₁ ∧ j₁ < p.2)

lemma bad5IcoCheck_ok : bad5IcoCheck = true := by
  decide +kernel

def bad5Nint (u v : ℕ) : ℕ := (bad5Ico u v 1).length

def icoBoundedBool (lo hi : ℕ) : List (ℕ × ℕ) → Bool
  | [] => decide (lo ≤ hi)
  | p :: rest => decide (lo ≤ p.1 ∧ p.1 ≤ p.2) && icoBoundedBool p.2 hi rest

def icoBounded (lo hi : ℕ) : List (ℕ × ℕ) → Prop
  | [] => lo ≤ hi
  | p :: rest => lo ≤ p.1 ∧ p.1 ≤ p.2 ∧ icoBounded p.2 hi rest

lemma icoBoundedBool_eq (lo hi : ℕ) (L : List (ℕ × ℕ)) :
    icoBoundedBool lo hi L = true ↔ icoBounded lo hi L := by
  induction L generalizing lo with
  | nil => simp [icoBoundedBool, icoBounded]
  | cons p rest ih => simp [icoBoundedBool, icoBounded, ih, Bool.and_eq_true, and_assoc]

lemma bad5Ico_bounded :
    (bad5List.all fun (u, v) => icoBoundedBool 0 (3 * u * v) (bad5Ico u v 1)) = true := by
  decide +kernel

private lemma icoBounded_mono {lo lo' hi : ℕ} {L : List (ℕ × ℕ)} (hle : lo' ≤ lo)
    (h : icoBounded lo hi L) : icoBounded lo' hi L := by
  cases L with
  | nil => exact le_trans hle h
  | cons p rest => exact ⟨le_trans hle h.1, h.2.1, h.2.2⟩

private lemma icoBounded_mem {lo hi : ℕ} {L : List (ℕ × ℕ)} (h : icoBounded lo hi L) :
    ∀ p ∈ L, lo ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ hi := by
  induction L generalizing lo with
  | nil => simp
  | cons q rest ih =>
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · refine ⟨h.1, h.2.1, ?_⟩
      clear hp ih
      have hbd : ∀ lo' (L' : List (ℕ × ℕ)), icoBounded lo' hi L' → lo' ≤ hi := by
        intro lo' L'
        induction L' generalizing lo' with
        | nil => exact id
        | cons r rs ihr => intro hL'; exact le_trans hL'.1 (le_trans hL'.2.1 (ihr r.2 hL'.2.2))
      exact hbd p.2 rest h.2.2
    · have := ih h.2.2 p hp'
      exact ⟨le_trans (le_trans h.1 h.2.1) this.1, this.2.1, this.2.2⟩

private lemma icoBounded_mul {lo hi q₁ : ℕ} {L : List (ℕ × ℕ)} (h : icoBounded lo hi L) :
    icoBounded (lo * q₁) (hi * q₁) (L.map fun p => (p.1 * q₁, p.2 * q₁)) := by
  induction L generalizing lo with
  | nil => exact Nat.mul_le_mul_right q₁ h
  | cons p rest ih =>
    exact ⟨Nat.mul_le_mul_right q₁ h.1, Nat.mul_le_mul_right q₁ h.2.1, ih h.2.2⟩

lemma abs_sum_filter_icoBounded (N lo : ℕ) (L : List (ℕ × ℕ)) (h : icoBounded lo N L)
    (f : ℕ → ℝ) (B : ℝ) (hB_nonneg : 0 ≤ B)
    (hB : ∀ p ∈ L, |∑ j ∈ Ico p.1 p.2, f j| ≤ B) :
    |∑ j ∈ (range N).filter (fun j => L.any fun p => decide (p.1 ≤ j ∧ j < p.2)), f j| ≤
      (L.length : ℝ) * B := by
  induction L generalizing lo with
  | nil => simp [hB_nonneg]
  | cons p rest ih =>
    have hsplit : (range N).filter (fun j => (p :: rest).any fun q => decide (q.1 ≤ j ∧ j < q.2)) =
        Ico p.1 p.2 ∪ (range N).filter (fun j => rest.any fun q => decide (q.1 ≤ j ∧ j < q.2)) := by
      have hp_bnd := icoBounded_mem h p (by simp)
      ext j
      simp only [mem_filter, mem_range, mem_union, mem_Ico, List.any_cons, Bool.or_eq_true,
        decide_eq_true_eq]
      constructor
      · rintro ⟨hjN, hpj | hrest⟩
        · exact Or.inl hpj
        · exact Or.inr ⟨hjN, hrest⟩
      · rintro (⟨h1, h2⟩ | ⟨hjN, hrest⟩)
        · exact ⟨lt_of_lt_of_le h2 hp_bnd.2.2, Or.inl ⟨h1, h2⟩⟩
        · exact ⟨hjN, Or.inr hrest⟩
    have hdisj : Disjoint (Ico p.1 p.2)
        ((range N).filter (fun j => rest.any fun q => decide (q.1 ≤ j ∧ j < q.2))) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      rw [mem_Ico] at hj1
      rw [mem_filter, List.any_eq_true] at hj2
      rcases hj2.2 with ⟨q, hq_mem, hq_bnd⟩
      rw [decide_eq_true_eq] at hq_bnd
      have hqb := icoBounded_mem h.2.2 q hq_mem
      omega
    rw [hsplit, sum_union hdisj]
    have h1 := hB p (by simp)
    have h2 := ih p.2 h.2.2 (fun q hq => hB q (List.mem_cons_of_mem _ hq))
    have habs : |∑ j ∈ Ico p.1 p.2, f j +
        ∑ j ∈ (range N).filter (fun j => rest.any fun q => decide (q.1 ≤ j ∧ j < q.2)), f j| ≤
        |∑ j ∈ Ico p.1 p.2, f j| +
        |∑ j ∈ (range N).filter (fun j => rest.any fun q => decide (q.1 ≤ j ∧ j < q.2)), f j| :=
      abs_add_le _ _
    simp only [List.length_cons, Nat.cast_succ]
    linarith

lemma bad5Ico_eq_map (u v q₁ : ℕ) (huv : (u, v) ∈ bad5List) :
    bad5Ico u v q₁ = (bad5Ico u v 1).map (fun p => (p.1 * q₁, p.2 * q₁)) := by
  simp only [bad5List, List.mem_cons, List.not_mem_nil, or_false] at huv
  rcases huv with h | h | h | h | h <;> cases h <;> simp [bad5Ico]

lemma bad5_ge10_numeric (u v : ℕ) (huv : (u, v) ∈ bad5List) :
    let puv : ℝ := ((u : ℝ) * v + 2 * (chi3 u : ℝ) * (chi3 v : ℝ)) / (9 * u * v)
    let cuv : ℝ := (900 + (wPair u v : ℝ)) * puv
    2128 * ((u + v : ℕ) : ℝ) / 9 ≤ (16 * (v : ℝ)) * (400 - cuv - 2128 / 9 + 998 * aCoeff 0 * puv) := by
  simp only [bad5List, List.mem_cons, List.not_mem_nil, or_false] at huv
  rcases huv with h | h | h | h | h <;> cases h <;>
    (rw [← fastW2_eq_wPair_coprime _ _ (by decide) (by decide) (by decide)]
     norm_num [fastW2, chi3, aCoeff])

noncomputable def bad5TailErr (u v g : ℕ) : ℝ :=
  ∑ t ∈ Icc 1 (9 / g), |aCoeff (g * t)| * ((bad5Nint u v : ℕ) : ℝ) / (2 * (t : ℝ))

lemma bad5TailErr_nonneg (u v g : ℕ) : 0 ≤ bad5TailErr u v g := by
  unfold bad5TailErr
  apply sum_nonneg
  intro t _
  positivity

set_option maxHeartbeats 2000000 in
lemma bad5_le9_numeric (u v g : ℕ) (huv : (u, v) ∈ bad5List) (hg1 : 1 ≤ g) (hg9 : g ≤ 9) :
    let puv : ℝ := ((u : ℝ) * v + 2 * (chi3 u : ℝ) * (chi3 v : ℝ)) / (9 * u * v)
    let cuv : ℝ := (900 + (wPair u v : ℝ)) * puv
    2128 * ((u + v : ℕ) : ℝ) / 9 + 998 * (g : ℝ) * bad5TailErr u v g ≤
      (16 * (v : ℝ)) * (400 - cuv - 2128 / 9 + 998 * aCoeff 0 * puv) := by
  simp only [bad5List, List.mem_cons, List.not_mem_nil, or_false] at huv
  rcases huv with h | h | h | h | h <;> cases h <;>
    (rw [← fastW2_eq_wPair_coprime _ _ (by decide) (by decide) (by decide)]
     interval_cases g <;>
       norm_num [bad5TailErr, bad5Nint, bad5Ico, Finset.sum_Icc_succ_top, aCoeff, chi3, fastW2])

lemma pair_eq_exact_R (g u v L' : ℕ) (hg : 0 < g) (hu : 0 < u) (huv : u < v) (hcop : u.Coprime v)
    (hdx : g * u ∣ L') (hdy : g * v ∣ L') (hL' : 0 < L') :
    let D := 3 * L'
    let puv : ℝ := ((u : ℝ) * v + 2 * (chi3 u : ℝ) * (chi3 v : ℝ)) / (9 * u * v)
    let cuv : ℝ := (900 + (wPair u v : ℝ)) * puv
    (∑ j ∈ range D, if arcPred (g * u) D j ∧ arcPred (g * v) D j then (1 : ℝ) else 0) = (D : ℝ) * puv ∧
    (900 + (wPair (g * u) (g * v) : ℝ)) *
      (∑ j ∈ range D, if arcPred (g * u) D j ∧ arcPred (g * v) D j then (1 : ℝ) else 0) = (D : ℝ) * cuv := by
  intro D puv cuv
  have hcnt := pair_count_on_D (g * u) (g * v) L' (Nat.mul_pos hg hu) (Nat.mul_pos hg (lt_trans hu huv)) hdx hdy hL'
  have hgcd : (g * u).gcd (g * v) = g := by rw [Nat.gcd_mul_left, hcop.gcd_eq_one, mul_one]
  have hu' : g * u / (g * u).gcd (g * v) = u := by rw [hgcd, Nat.mul_div_cancel_left _ hg]
  have hv' : g * v / (g * u).gcd (g * v) = v := by rw [hgcd, Nat.mul_div_cancel_left _ hg]
  dsimp only at hcnt
  rw [hu', hv'] at hcnt
  have hcntR : (9 * (u : ℝ) * (v : ℝ)) *
      (∑ j ∈ range D, if arcPred (g * u) D j ∧ arcPred (g * v) D j then (1 : ℝ) else 0) =
      (D : ℝ) * ((u : ℝ) * (v : ℝ) + 2 * (chi3 u : ℝ) * (chi3 v : ℝ)) := by
    dsimp only [D]
    have := congrArg (Int.cast (R := ℝ)) hcnt
    push_cast at this
    simpa using this
  have huR : (0 : ℝ) < u := by exact_mod_cast hu
  have hvR : (0 : ℝ) < v := by exact_mod_cast lt_trans hu huv
  have h9uv : (9 * (u : ℝ) * (v : ℝ)) ≠ 0 := by positivity
  have hp : (∑ j ∈ range D, if arcPred (g * u) D j ∧ arcPred (g * v) D j then (1 : ℝ) else 0) = (D : ℝ) * puv := by
    dsimp [puv]
    rw [← mul_div_assoc, eq_div_iff h9uv]
    linarith
  have hw := wPair_mul_gcd g u v hg huv.ne hcop
  refine ⟨hp, ?_⟩
  dsimp [cuv]
  rw [hw, hp]
  ring

set_option maxHeartbeats 2000000 in
theorem bad5_tail_bound (u v g z : ℕ) (huv : (u, v) ∈ bad5List) (hg : 0 < g) (hz : 0 < z)
    (hcop : g.Coprime z) (h16 : 16 * v ≤ g * z) (hne1 : g * u ≠ z) (hne2 : g * v ≠ z)
    (hnot37_1 : (min (g * u) z / ((g * u).gcd z), max (g * u) z / ((g * u).gcd z)) ≠ (3, 7))
    (hnot67_1 : (min (g * u) z / ((g * u).gcd z), max (g * u) z / ((g * u).gcd z)) ≠ (6, 7))
    (hnot37_2 : (min (g * v) z / ((g * v).gcd z), max (g * v) z / ((g * v).gcd z)) ≠ (3, 7))
    (hnot67_2 : (min (g * v) z / ((g * v).gcd z), max (g * v) z / ((g * v).gcd z)) ≠ (6, 7)) :
    let L := (g * u).lcm ((g * v).lcm z)
    let m' := if 10 ≤ g then 1 else 19
    let L' := m' * L
    (900 + wPair (g * u) (g * v)) * (∑ j ∈ range (3 * L'), if arcPred (g * u) (3 * L') j ∧ arcPred (g * v) (3 * L') j then (1 : ℤ) else 0) +
    (900 + wPair (g * u) z) * (∑ j ∈ range (3 * L'), if arcPred (g * u) (3 * L') j ∧ arcPred z (3 * L') j then (1 : ℤ) else 0) +
    (900 + wPair (g * v) z) * (∑ j ∈ range (3 * L'), if arcPred (g * v) (3 * L') j ∧ arcPred z (3 * L') j then (1 : ℤ) else 0) -
    998 * (∑ j ∈ range (3 * L'), if arcPred (g * u) (3 * L') j ∧ arcPred (g * v) (3 * L') j ∧ arcPred z (3 * L') j then (1 : ℤ) else 0) ≤
      400 * (3 * L' : ℤ) := by
  intro L m' L'
  have hu : 0 < u := by
    simp only [bad5List, List.mem_cons, List.not_mem_nil, or_false] at huv
    rcases huv with h | h | h | h | h <;> cases h <;> decide
  have huv_lt : u < v := by
    simp only [bad5List, List.mem_cons, List.not_mem_nil, or_false] at huv
    rcases huv with h | h | h | h | h <;> cases h <;> decide
  have hcop_uv : u.Coprime v := by
    simp only [bad5List, List.mem_cons, List.not_mem_nil, or_false] at huv
    rcases huv with h | h | h | h | h <;> cases h <;> decide
  have hv : 0 < v := lt_trans hu huv_lt
  have hm' : 0 < m' := by dsimp [m']; split_ifs <;> omega
  let d := (u * v).gcd z
  have hd : 0 < d := Nat.gcd_pos_of_pos_left z (Nat.mul_pos hu hv)
  let k₀ := z / d
  let q₀ := (u * v) / d
  have hz_eq : z = k₀ * d := (Nat.div_mul_cancel (Nat.gcd_dvd_right (u * v) z)).symm
  have huv_eq : u * v = q₀ * d := (Nat.div_mul_cancel (Nat.gcd_dvd_left (u * v) z)).symm
  have hk₀ : 0 < k₀ := Nat.div_pos (Nat.gcd_le_right (u * v) hz) hd
  have hq₀ : 0 < q₀ := Nat.div_pos (Nat.gcd_le_left z (Nat.mul_pos hu hv)) hd
  let K₀ := u * v * k₀
  have hK₀_z : K₀ = q₀ * z := by
    dsimp [K₀]
    calc u * v * k₀ = (q₀ * d) * k₀ := by rw [huv_eq]
      _ = q₀ * (k₀ * d) := by ring
      _ = q₀ * z := by rw [← hz_eq]
  have hL_eq : L = g * K₀ := by
    dsimp [L, K₀]
    have hgu_gv : (g * u).lcm (g * v) = g * (u * v) := by
      have h1 := Nat.gcd_mul_lcm (g * u) (g * v)
      have h2 : (g * u).gcd (g * v) = g := by rw [Nat.gcd_mul_left, hcop_uv.gcd_eq_one, mul_one]
      rw [h2] at h1
      exact Nat.eq_of_mul_eq_mul_left hg (by calc g * (g * u).lcm (g * v) = (g * u) * (g * v) := h1
        _ = g * (g * (u * v)) := by ring)
    have hgcd_g : (g * (u * v)).gcd z = d := gcd_mul_left_cancel_of_coprime g (u * v) z hcop
    have hlcm_assoc : (g * u).lcm ((g * v).lcm z) = ((g * u).lcm (g * v)).lcm z := (Nat.lcm_assoc _ _ _).symm
    rw [hlcm_assoc, hgu_gv]
    have h1 := Nat.gcd_mul_lcm (g * (u * v)) z
    rw [hgcd_g] at h1
    have h2 : d * (g * (u * v)).lcm z = d * (g * (u * v * k₀)) := by
      calc d * (g * (u * v)).lcm z = g * (u * v) * z := h1
        _ = g * (u * v) * (k₀ * d) := by rw [← hz_eq]
        _ = d * (g * (u * v * k₀)) := by ring
    exact Nat.eq_of_mul_eq_mul_left hd h2
  let q₁ := m' * k₀
  let K := m' * K₀
  have hq₁ : 0 < q₁ := Nat.mul_pos hm' hk₀
  have hK : K = u * v * q₁ := by dsimp [K, K₀, q₁]; ring
  have hK_z : K = (m' * q₀) * z := by dsimp [K]; rw [hK₀_z]; ring
  have hL'_eq : L' = g * K := by dsimp [L', K]; rw [hL_eq]; ring
  have hL' : 0 < L' := by rw [hL'_eq]; exact Nat.mul_pos hg (Nat.mul_pos hm' (Nat.mul_pos (Nat.mul_pos hu hv) hk₀))
  have hdx : g * u ∣ L' := ⟨m' * v * k₀, by rw [hL'_eq, hK]; dsimp [q₁]; ring⟩
  have hdy : g * v ∣ L' := ⟨m' * u * k₀, by rw [hL'_eq, hK]; dsimp [q₁]; ring⟩
  have hdz : z ∣ L' := ⟨g * (m' * q₀), by rw [hL'_eq, hK_z]; ring⟩
  let D := 3 * L'
  have hD : 0 < D := Nat.mul_pos (by decide) hL'
  have hD_prod : D = g * (3 * K) := by dsimp [D]; rw [hL'_eq]; ring
  have hb1 := pair_term_tail_bound g u v z L' hg hu huv_lt.le hz hcop h16 hne1 hnot37_1 hnot67_1 hdx hdz hL'
  have hb2 := pair_term_tail_bound g v v z L' hg hv le_rfl hz hcop h16 hne2 hnot37_2 hnot67_2 hdy hdz hL'
  obtain ⟨hp_eq, hc_eq⟩ := pair_eq_exact_R g u v L' hg hu huv_lt hcop_uv hdx hdy hL'
  let puv : ℝ := ((u : ℝ) * v + 2 * (chi3 u : ℝ) * (chi3 v : ℝ)) / (9 * u * v)
  let cuv : ℝ := (900 + (wPair u v : ℝ)) * puv
  -- Lower bound qHits on D = g * (3 * K):
  let errTerm : ℝ := if 10 ≤ g then 0 else bad5TailErr u v g / (z : ℝ)
  have hq_lb : (D : ℝ) * (aCoeff 0 * puv - errTerm) ≤
      ∑ j ∈ range D, if arcPred (g * u) D j ∧ arcPred (g * v) D j ∧ arcPred z D j then (1 : ℝ) else 0 := by
    have hD_arc_x : ∀ q j₀, arcPred (g * u) D (q * (3 * K) + j₀) ↔ arcPred (g * u) D j₀ := by
      intro q j₀
      let Mx := v * q₁
      have hMx : 0 < Mx := Nat.mul_pos hv hq₁
      have hD_x : D = 3 * Mx * (g * u) := by dsimp [D, Mx]; rw [hL'_eq, hK]; ring
      have h3K_x : 3 * K = (3 * Mx) * u := by dsimp [Mx]; rw [hK]; ring
      rw [hD_x, arcPred_iff_div (g * u) Mx _ (Nat.mul_pos hg hu) hMx,
          arcPred_iff_div (g * u) Mx j₀ (Nat.mul_pos hg hu) hMx]
      have hm : (q * (3 * K) + j₀) % (3 * Mx) = j₀ % (3 * Mx) := by
        rw [h3K_x, show q * ((3 * Mx) * u) + j₀ = (3 * Mx) * (q * u) + j₀ by ring, Nat.mul_add_mod]
      rw [hm]
    have hD_arc_y : ∀ q j₀, arcPred (g * v) D (q * (3 * K) + j₀) ↔ arcPred (g * v) D j₀ := by
      intro q j₀
      let My := u * q₁
      have hMy : 0 < My := Nat.mul_pos hu hq₁
      have hD_y : D = 3 * My * (g * v) := by dsimp [D, My]; rw [hL'_eq, hK]; ring
      have h3K_y : 3 * K = (3 * My) * v := by dsimp [My]; rw [hK]; ring
      rw [hD_y, arcPred_iff_div (g * v) My _ (Nat.mul_pos hg hv) hMy,
          arcPred_iff_div (g * v) My j₀ (Nat.mul_pos hg hv) hMy]
      have hm : (q * (3 * K) + j₀) % (3 * My) = j₀ % (3 * My) := by
        rw [h3K_y, show q * ((3 * My) * v) + j₀ = (3 * My) * (q * v) + j₀ by ring, Nat.mul_add_mod]
      rw [hm]
    have hsplit :
        (∑ j ∈ range D, if arcPred (g * u) D j ∧ arcPred (g * v) D j ∧ arcPred z D j then (1 : ℝ) else 0) =
        ∑ j₀ ∈ (range (3 * K)).filter (fun j₀ => arcPred (g * u) D j₀ ∧ arcPred (g * v) D j₀),
          ∑ q ∈ range g, if arcPred z D (q * (3 * K) + j₀) then (1 : ℝ) else 0 := by
      rw [hD_prod]
      have hpb := mul_sum_mod_block g (3 * K) (fun j =>
        if arcPred (g * u) D j ∧ arcPred (g * v) D j ∧ arcPred z D j then (1 : ℤ) else 0)
      have hpbR := congrArg (Int.cast (R := ℝ)) hpb
      push_cast at hpbR
      rw [hD_prod] at *
      rw [hpbR, sum_comm]
      rw [sum_filter]
      apply sum_congr rfl
      intro j₀ _
      by_cases hij : arcPred (g * u) (g * (3 * K)) j₀ ∧ arcPred (g * v) (g * (3 * K)) j₀
      · rw [if_pos hij]
        apply sum_congr rfl
        intro q _
        have hx := (hD_arc_x q j₀).mpr hij.1
        have hy := (hD_arc_y q j₀).mpr hij.2
        simp [hx, hy]
      · rw [if_neg hij]
        apply sum_eq_zero
        intro q _
        have : ¬ (arcPred (g * u) (g * (3 * K)) (q * (3 * K) + j₀) ∧
            arcPred (g * v) (g * (3 * K)) (q * (3 * K) + j₀) ∧
            arcPred z (g * (3 * K)) (q * (3 * K) + j₀)) := by
          intro ⟨hx, hy, _⟩
          exact hij ⟨(hD_arc_x q j₀).mp hx, (hD_arc_y q j₀).mp hy⟩
        rw [if_neg this]
    rw [hsplit]
    let S_xy := (range (3 * K)).filter (fun j₀ => arcPred (g * u) D j₀ ∧ arcPred (g * v) D j₀)
    have hS_card : (g : ℝ) * (S_xy.card : ℝ) = (D : ℝ) * puv := by
      have hp_filter : (∑ j ∈ range D, if arcPred (g * u) D j ∧ arcPred (g * v) D j then (1 : ℝ) else 0) =
          (g : ℝ) * (S_xy.card : ℝ) := by
        have hpb := mul_sum_mod_block g (3 * K) (fun j =>
          if arcPred (g * u) D j ∧ arcPred (g * v) D j then (1 : ℤ) else 0)
        have hpbR := congrArg (Int.cast (R := ℝ)) hpb
        push_cast at hpbR
        rw [hD_prod] at hpbR
        conv_lhs => rw [hD_prod]
        rw [hpbR, sum_comm]
        rw [show (S_xy.card : ℝ) = ∑ j₀ ∈ range (3 * K), if arcPred (g * u) D j₀ ∧ arcPred (g * v) D j₀ then (1 : ℝ) else 0 by
          rw [← sum_filter]; simp [S_xy]]
        rw [mul_sum]
        apply sum_congr rfl
        intro j₀ _
        have hconst : ∀ q ∈ range g,
            (if arcPred (g * u) (g * (3 * K)) (q * (3 * K) + j₀) ∧ arcPred (g * v) (g * (3 * K)) (q * (3 * K) + j₀) then (1 : ℝ) else 0) =
            (if arcPred (g * u) D j₀ ∧ arcPred (g * v) D j₀ then (1 : ℝ) else 0) := by
          intro q _
          rw [← hD_prod]
          simp only [hD_arc_x q j₀, hD_arc_y q j₀]
        rw [sum_congr rfl hconst, sum_const, card_range, nsmul_eq_mul, mul_comm]
      dsimp only [D, puv] at hp_filter ⊢
      linarith [hp_eq, hp_filter]
    have hRpoly_ge :
        ∑ j₀ ∈ S_xy, ∑ q ∈ range g,
          R_poly (-Real.cos (2 * Real.pi * (((2 * (q * (3 * K) + j₀) + 1) * z : ℕ) : ℝ) / (2 * (D : ℝ)))) ≤
        ∑ j₀ ∈ S_xy, ∑ q ∈ range g, if arcPred z D (q * (3 * K) + j₀) then (1 : ℝ) else 0 := by
      apply sum_le_sum; intro j₀ _; apply sum_le_sum; intro q _
      exact R_poly_neg_cos_le_arcPred z D (q * (3 * K) + j₀) hz hD
    let θ₀ (j₀ : ℕ) : ℝ := 2 * Real.pi * (((2 * j₀ + 1) * z : ℕ) : ℝ) / (2 * (D : ℝ))
    have hphase : ∀ j₀ q : ℕ,
        2 * Real.pi * (((2 * (q * (3 * K) + j₀) + 1) * z : ℕ) : ℝ) / (2 * (D : ℝ)) =
        θ₀ j₀ + 2 * Real.pi * (q : ℝ) * (z : ℝ) / (g : ℝ) := by
      intro j₀ q
      dsimp [θ₀]
      have hg0 : (g : ℝ) ≠ 0 := by exact_mod_cast hg.ne'
      have hK0 : (K : ℝ) ≠ 0 := by exact_mod_cast (by dsimp [K]; positivity : 0 < K).ne'
      have hD0 : (2 * (D : ℝ)) ≠ 0 := by positivity
      have hD_cast : (D : ℝ) = (g : ℝ) * (3 * (K : ℝ)) := by exact_mod_cast hD_prod
      push_cast
      rw [hD_cast]
      field_simp [hg0, hK0]
      ring
    have hexpand : ∀ j₀ ∈ S_xy,
        ∑ q ∈ range g, R_poly (-Real.cos (2 * Real.pi * (((2 * (q * (3 * K) + j₀) + 1) * z : ℕ) : ℝ) / (2 * (D : ℝ)))) =
        (g : ℝ) * aCoeff 0 + ∑ m ∈ Icc 1 9, aCoeff m *
          ∑ q ∈ range g, Real.cos ((m : ℝ) * θ₀ j₀ + 2 * Real.pi * (q : ℝ) * (((m : ℤ) * (z : ℤ) : ℤ) : ℝ) / (g : ℝ)) := by
      intro j₀ _
      have hterm : ∀ q : ℕ,
          R_poly (-Real.cos (2 * Real.pi * (((2 * (q * (3 * K) + j₀) + 1) * z : ℕ) : ℝ) / (2 * (D : ℝ)))) =
          aCoeff 0 + ∑ m ∈ Icc 1 9, aCoeff m *
            Real.cos ((m : ℝ) * θ₀ j₀ + 2 * Real.pi * (q : ℝ) * (((m : ℤ) * (z : ℤ) : ℤ) : ℝ) / (g : ℝ)) := by
        intro q
        rw [hphase j₀ q, R_poly_neg_cos]
        congr 1
        apply sum_congr rfl
        intro m _
        congr 1
        congr 1
        push_cast
        ring
      simp_rw [hterm, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, sum_comm (s := range g), ← mul_sum]
    have hsum_Rpoly :
        ∑ j₀ ∈ S_xy, ∑ q ∈ range g,
          R_poly (-Real.cos (2 * Real.pi * (((2 * (q * (3 * K) + j₀) + 1) * z : ℕ) : ℝ) / (2 * (D : ℝ)))) =
        (D : ℝ) * (aCoeff 0 * puv) +
        ∑ m ∈ Icc 1 9, aCoeff m * ∑ j₀ ∈ S_xy,
          ∑ q ∈ range g, Real.cos ((m : ℝ) * θ₀ j₀ + 2 * Real.pi * (q : ℝ) * (((m : ℤ) * (z : ℤ) : ℤ) : ℝ) / (g : ℝ)) := by
      rw [sum_congr rfl hexpand, sum_add_distrib, sum_const, nsmul_eq_mul,
          show (S_xy.card : ℝ) * ((g : ℝ) * aCoeff 0) = ((g : ℝ) * (S_xy.card : ℝ)) * aCoeff 0 by ring,
          hS_card, show (D : ℝ) * puv * aCoeff 0 = (D : ℝ) * (aCoeff 0 * puv) by ring]
      congr 1
      rw [sum_comm (s := S_xy)]
      apply sum_congr rfl
      intro m _
      rw [← mul_sum]
    by_cases hg10 : 10 ≤ g
    · have herr0 : errTerm = 0 := if_pos hg10
      rw [herr0, sub_zero]
      have hm0 : ∀ m : ℕ, m ∈ Icc 1 9 → ∀ j₀ : ℕ,
          ∑ q ∈ range g, Real.cos ((m : ℝ) * θ₀ j₀ + 2 * Real.pi * (q : ℝ) * (((m : ℤ) * (z : ℤ) : ℤ) : ℝ) / (g : ℝ)) = 0 := by
        intro m hm j₀
        rw [mem_Icc] at hm
        refine cos_arith_prog_sum_zero g ((m : ℤ) * (z : ℤ)) hg ?_ ((m : ℝ) * θ₀ j₀)
        intro hdvd
        rw [← Int.natCast_mul] at hdvd
        have hm_dvd : g ∣ m := hcop.dvd_of_dvd_mul_right (Int.ofNat_dvd.mp hdvd)
        have := Nat.le_of_dvd hm.1 hm_dvd
        omega
      have hzero : ∑ m ∈ Icc 1 9, aCoeff m * ∑ j₀ ∈ S_xy,
          ∑ q ∈ range g, Real.cos ((m : ℝ) * θ₀ j₀ + 2 * Real.pi * (q : ℝ) * (((m : ℤ) * (z : ℤ) : ℤ) : ℝ) / (g : ℝ)) = 0 := by
        apply sum_eq_zero; intro m hm; rw [sum_eq_zero (fun j₀ _ => hm0 m hm j₀), mul_zero]
      linarith [hRpoly_ge, hsum_Rpoly, hzero]
    · have hg9 : g ≤ 9 := by omega
      have herr_eq : errTerm = bad5TailErr u v g / (z : ℝ) := if_neg hg10
      rw [herr_eq]
      -- For each m ∈ Icc 1 9: if ¬ g ∣ m then sum is 0; if g ∣ m then m = g * t!
      have hSxy_eq : S_xy = (range (3 * K)).filter (fun j₀ => (bad5Ico u v q₁).any fun p => decide (p.1 ≤ j₀ ∧ j₀ < p.2)) := by
        have hcheck := List.all_eq_true.mp bad5IcoCheck_ok (u, v) huv
        ext j₀
        simp only [S_xy, mem_filter, mem_range]
        by_cases hjN : j₀ < 3 * K
        · simp only [hjN, true_and]
          have hq₁_div : j₀ / q₁ < 3 * u * v := by
            rw [hK] at hjN
            have h1 : q₁ * (j₀ / q₁) ≤ j₀ := by rw [mul_comm]; exact Nat.div_mul_le_self j₀ q₁
            nlinarith
          have hmod_spec := List.all_eq_true.mp hcheck (j₀ / q₁) (List.mem_range.mpr hq₁_div)
          simp only [beq_iff_eq] at hmod_spec
          have hAx : arcPred (g * u) D j₀ ↔ v ≤ (j₀ / q₁) % (3 * v) ∧ (j₀ / q₁) % (3 * v) < 2 * v := by
            have hD_x : D = 3 * (v * q₁) * (g * u) := by dsimp [D]; rw [hL'_eq, hK]; ring
            have hdecomp : j₀ = (j₀ / q₁) * q₁ + (j₀ % q₁) := by rw [mul_comm]; exact (Nat.div_add_mod j₀ q₁).symm
            conv_lhs => rw [hD_x, hdecomp]
            exact arcPred_block (g * u) v q₁ (j₀ / q₁) (j₀ % q₁) (Nat.mul_pos hg hu) hv hq₁ (Nat.mod_lt j₀ hq₁)
          have hAy : arcPred (g * v) D j₀ ↔ u ≤ (j₀ / q₁) % (3 * u) ∧ (j₀ / q₁) % (3 * u) < 2 * u := by
            have hD_y : D = 3 * (u * q₁) * (g * v) := by dsimp [D]; rw [hL'_eq, hK]; ring
            have hdecomp : j₀ = (j₀ / q₁) * q₁ + (j₀ % q₁) := by rw [mul_comm]; exact (Nat.div_add_mod j₀ q₁).symm
            conv_lhs => rw [hD_y, hdecomp]
            exact arcPred_block (g * v) u q₁ (j₀ / q₁) (j₀ % q₁) (Nat.mul_pos hg hv) hu hq₁ (Nat.mod_lt j₀ hq₁)
          rw [hAx, hAy]
          have hbm : inBad5Mod u v (j₀ / q₁) = true ↔
              (v ≤ (j₀ / q₁) % (3 * v) ∧ (j₀ / q₁) % (3 * v) < 2 * v ∧
               u ≤ (j₀ / q₁) % (3 * u) ∧ (j₀ / q₁) % (3 * u) < 2 * u) := by
            simp [inBad5Mod]
          simp only [and_assoc]
          rw [← hbm, hmod_spec, bad5Ico_eq_map u v q₁ huv]
          simp only [List.any_map, List.any_eq_true, Function.comp_def, decide_eq_true_eq]
          constructor
          · rintro ⟨p, hp, h1, h2⟩
            refine ⟨p, hp, ?_⟩
            have hlt1 : (p.1 * q₁ ≤ j₀ ↔ p.1 ≤ j₀ / q₁) := by
              have hb := block_lo_hi p.1 (j₀ / q₁) (j₀ % q₁) q₁ (Nat.mod_lt j₀ hq₁)
              rw [show (j₀ / q₁) * q₁ + j₀ % q₁ = j₀ by rw [mul_comm]; exact Nat.div_add_mod j₀ q₁] at hb
              exact hb.1
            have hlt2 : (j₀ < p.2 * q₁ ↔ j₀ / q₁ < p.2) := by
              constructor <;> intro hh
              · by_contra hc
                have : p.2 * q₁ ≤ (j₀ / q₁) * q₁ := Nat.mul_le_mul_right q₁ (by omega)
                have hde : (j₀ / q₁) * q₁ ≤ j₀ := Nat.div_mul_le_self j₀ q₁
                omega
              · have : (j₀ / q₁ + 1) * q₁ ≤ p.2 * q₁ := Nat.mul_le_mul_right q₁ hh
                rw [Nat.add_mul, one_mul] at this
                have hde : j₀ < (j₀ / q₁) * q₁ + q₁ := by
                  have hmr := Nat.mod_lt j₀ hq₁
                  have hde2 : j₀ = (j₀ / q₁) * q₁ + j₀ % q₁ := by rw [mul_comm]; exact (Nat.div_add_mod j₀ q₁).symm
                  omega
                omega
            exact ⟨hlt1.mpr h1, hlt2.mpr h2⟩
          · rintro ⟨p, hp, h1, h2⟩
            refine ⟨p, hp, ?_⟩
            have hlt1 : (p.1 * q₁ ≤ j₀ ↔ p.1 ≤ j₀ / q₁) := by
              have hb := block_lo_hi p.1 (j₀ / q₁) (j₀ % q₁) q₁ (Nat.mod_lt j₀ hq₁)
              rw [show (j₀ / q₁) * q₁ + j₀ % q₁ = j₀ by rw [mul_comm]; exact Nat.div_add_mod j₀ q₁] at hb
              exact hb.1
            have hlt2 : (j₀ < p.2 * q₁ ↔ j₀ / q₁ < p.2) := by
              constructor <;> intro hh
              · by_contra hc
                have : p.2 * q₁ ≤ (j₀ / q₁) * q₁ := Nat.mul_le_mul_right q₁ (by omega)
                have hde : (j₀ / q₁) * q₁ ≤ j₀ := Nat.div_mul_le_self j₀ q₁
                omega
              · have : (j₀ / q₁ + 1) * q₁ ≤ p.2 * q₁ := Nat.mul_le_mul_right q₁ hh
                rw [Nat.add_mul, one_mul] at this
                have hde : j₀ < (j₀ / q₁) * q₁ + q₁ := by
                  have hmr := Nat.mod_lt j₀ hq₁
                  have hde2 : j₀ = (j₀ / q₁) * q₁ + j₀ % q₁ := by rw [mul_comm]; exact (Nat.div_add_mod j₀ q₁).symm
                  omega
                omega
            exact ⟨hlt1.mp h1, hlt2.mp h2⟩
        · simp [hjN]
      have hico_bnd : icoBounded 0 (3 * K) (bad5Ico u v q₁) := by
        have hb0 := (icoBoundedBool_eq 0 (3 * u * v) (bad5Ico u v 1)).mp
          (List.all_eq_true.mp bad5Ico_bounded (u, v) huv)
        rw [bad5Ico_eq_map u v q₁ huv, hK, show 3 * (u * v * q₁) = (3 * u * v) * q₁ by ring,
            show (0 : ℕ) = 0 * q₁ by ring]
        exact icoBounded_mul hb0
      have hterm_m : ∀ m ∈ Icc 1 9,
          |aCoeff m * ∑ j₀ ∈ S_xy, ∑ q ∈ range g, Real.cos ((m : ℝ) * θ₀ j₀ + 2 * Real.pi * (q : ℝ) * (((m : ℤ) * (z : ℤ) : ℤ) : ℝ) / (g : ℝ))| ≤
          if g ∣ m then (D : ℝ) * (|aCoeff m| * ((bad5Nint u v : ℕ) : ℝ) / (2 * ((m / g : ℕ) : ℝ) * (z : ℝ))) else 0 := by
        intro m hm
        rw [mem_Icc] at hm
        by_cases hgm : g ∣ m
        · rw [if_pos hgm]
          rcases hgm with ⟨t, rfl⟩
          have ht : 1 ≤ t := by
            by_contra ht0
            have : t = 0 := by omega
            rw [this, mul_zero] at hm
            omega
          have ht9 : t ≤ 9 := by nlinarith
          have hcos_eq : ∀ j₀ q : ℕ,
              Real.cos (((g * t : ℕ) : ℝ) * θ₀ j₀ + 2 * Real.pi * (q : ℝ) * ((((g * t : ℕ) : ℤ) * (z : ℤ) : ℤ) : ℝ) / (g : ℝ)) =
              Real.cos ((Real.pi * (t : ℝ) * (z : ℝ) / (3 * (K : ℝ))) + (j₀ : ℝ) * (2 * Real.pi * (t : ℝ) * (z : ℝ) / (3 * (K : ℝ)))) := by
            intro j₀ q
            have harg : (((g * t : ℕ) : ℝ) * θ₀ j₀ + 2 * Real.pi * (q : ℝ) * ((((g * t : ℕ) : ℤ) * (z : ℤ) : ℤ) : ℝ) / (g : ℝ)) =
                ((Real.pi * (t : ℝ) * (z : ℝ) / (3 * (K : ℝ))) + (j₀ : ℝ) * (2 * Real.pi * (t : ℝ) * (z : ℝ) / (3 * (K : ℝ)))) +
                ((q * t * z : ℕ) : ℤ) * (2 * Real.pi) := by
              dsimp [θ₀]
              have hD_cast : (D : ℝ) = (g : ℝ) * (3 * (K : ℝ)) := by exact_mod_cast hD_prod
              have hg0 : (g : ℝ) ≠ 0 := by exact_mod_cast hg.ne'
              have hK0 : (K : ℝ) ≠ 0 := by exact_mod_cast (by dsimp [K]; positivity : 0 < K).ne'
              push_cast
              rw [hD_cast]
              field_simp [hg0, hK0]
              ring
            rw [harg, Real.cos_add_int_mul_two_pi]
          simp_rw [hcos_eq, sum_const, card_range, nsmul_eq_mul, ← mul_sum]
          let α₀ : ℝ := Real.pi * (t : ℝ) * (z : ℝ) / (3 * (K : ℝ))
          let Δ : ℝ := 2 * Real.pi * (t : ℝ) * (z : ℝ) / (3 * (K : ℝ))
          have hΔ2 : Δ / 2 = Real.pi * (t : ℝ) * (z : ℝ) / (3 * (K : ℝ)) := by dsimp [Δ]; ring
          have hm'_val : m' = 19 := if_neg hg10
          have hK_z' : (K : ℝ) = (19 : ℝ) * (q₀ : ℝ) * (z : ℝ) := by
            rw [hK_z, hm'_val]; push_cast; ring
          have hΔ2_simpl : Δ / 2 = Real.pi * (t : ℝ) / (57 * (q₀ : ℝ)) := by
            rw [hΔ2, hK_z']
            have hz0 : (z : ℝ) ≠ 0 := by exact_mod_cast hz.ne'
            have hq0 : (q₀ : ℝ) ≠ 0 := by exact_mod_cast hq₀.ne'
            field_simp [hz0, hq0]; ring
          have hΔ2_pos : 0 < Δ / 2 := by rw [hΔ2_simpl]; positivity
          have hΔ2_le_pi2 : Δ / 2 ≤ Real.pi / 2 := by
            rw [hΔ2_simpl]
            have hq1 : (1 : ℝ) ≤ q₀ := by exact_mod_cast hq₀
            have ht9R : (t : ℝ) ≤ 9 := by exact_mod_cast ht9
            have h1 : Real.pi * (t : ℝ) ≤ (Real.pi / 2) * (57 * (q₀ : ℝ)) := by nlinarith [Real.pi_pos]
            exact (div_le_iff₀ (by positivity : (0 : ℝ) < 57 * q₀)).mpr h1
          have hsin_ge : 2 / Real.pi * (Δ / 2) ≤ Real.sin (Δ / 2) :=
            Real.mul_le_sin hΔ2_pos.le hΔ2_le_pi2
          have hsin_pos : 0 < Real.sin (Δ / 2) := by
            have : 0 < 2 / Real.pi * (Δ / 2) := by positivity
            linarith
          have hsin_lb : 2 * (t : ℝ) * (z : ℝ) / (3 * (K : ℝ)) ≤ Real.sin (Δ / 2) := by
            have : 2 / Real.pi * (Δ / 2) = 2 * (t : ℝ) * (z : ℝ) / (3 * (K : ℝ)) := by
              rw [hΔ2]
              have hpi0 : Real.pi ≠ 0 := Real.pi_ne_zero
              have hK0 : (K : ℝ) ≠ 0 := by exact_mod_cast (by dsimp [K]; positivity : 0 < K).ne'
              field_simp [hpi0, hK0]
            linarith
          have hdir : ∀ p ∈ bad5Ico u v q₁,
              |∑ j₀ ∈ Ico p.1 p.2, Real.cos (α₀ + (j₀ : ℝ) * Δ)| ≤ 3 * (K : ℝ) / (2 * (t : ℝ) * (z : ℝ)) := by
            intro p hp
            have h1 := abs_sum_Ico_cos_le p.1 p.2 ((icoBounded_mem hico_bnd p hp).2.1) α₀ Δ hsin_pos.ne'
            have hsin_abs : |Real.sin (Δ / 2)| = Real.sin (Δ / 2) := abs_of_pos hsin_pos
            rw [hsin_abs] at h1
            have h2 : 1 / Real.sin (Δ / 2) ≤ 3 * (K : ℝ) / (2 * (t : ℝ) * (z : ℝ)) := by
              rw [one_div_le hsin_pos (by positivity : 0 < 3 * (K : ℝ) / (2 * (t : ℝ) * (z : ℝ)))]
              rw [one_div_div]
              exact hsin_lb
            exact h1.trans h2
          have hsum_dir := abs_sum_filter_icoBounded (3 * K) 0 (bad5Ico u v q₁) hico_bnd
            (fun j₀ => Real.cos (α₀ + (j₀ : ℝ) * Δ)) (3 * (K : ℝ) / (2 * (t : ℝ) * (z : ℝ))) (by positivity) hdir
          rw [← hSxy_eq] at hsum_dir
          have hlen : ((bad5Ico u v q₁).length : ℝ) = (bad5Nint u v : ℝ) := by
            rw [bad5Ico_eq_map u v q₁ huv, List.length_map]; rfl
          rw [hlen] at hsum_dir
          rw [abs_mul, abs_mul, abs_of_nonneg (by exact_mod_cast hg.le : (0 : ℝ) ≤ g)]
          have hgK : (g : ℝ) * (3 * (K : ℝ)) = (D : ℝ) := by exact_mod_cast hD_prod.symm
          have ht_div : g * t / g = t := Nat.mul_div_cancel_left t hg
          rw [ht_div]
          calc |aCoeff (g * t)| * ((g : ℝ) * |∑ j₀ ∈ S_xy, Real.cos (α₀ + (j₀ : ℝ) * Δ)|)
            _ ≤ |aCoeff (g * t)| * ((g : ℝ) * ((bad5Nint u v : ℝ) * (3 * (K : ℝ) / (2 * (t : ℝ) * (z : ℝ))))) := by
                  apply mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_dir (by positivity)) (abs_nonneg _)
            _ = (D : ℝ) * (|aCoeff (g * t)| * ((bad5Nint u v : ℕ) : ℝ) / (2 * (t : ℝ) * (z : ℝ))) := by
                  rw [← hgK]; ring
        · rw [if_neg hgm]
          have hm0 : ∀ j₀ : ℕ,
              ∑ q ∈ range g, Real.cos ((m : ℝ) * θ₀ j₀ + 2 * Real.pi * (q : ℝ) * (((m : ℤ) * (z : ℤ) : ℤ) : ℝ) / (g : ℝ)) = 0 := by
            intro j₀
            apply cos_arith_prog_sum_zero g ((m : ℤ) * z) hg
            intro hdvd
            exact hgm (hcop.dvd_of_dvd_mul_right (Int.ofNat_dvd.mp hdvd))
          rw [sum_eq_zero (fun j₀ _ => hm0 j₀), mul_zero, abs_zero]
      have htot_err :
          |∑ m ∈ Icc 1 9, aCoeff m * ∑ j₀ ∈ S_xy,
              ∑ q ∈ range g, Real.cos ((m : ℝ) * θ₀ j₀ + 2 * Real.pi * (q : ℝ) * (((m : ℤ) * (z : ℤ) : ℤ) : ℝ) / (g : ℝ))| ≤
          (D : ℝ) * (bad5TailErr u v g / (z : ℝ)) := by
        calc _ ≤ ∑ m ∈ Icc 1 9, |aCoeff m * ∑ j₀ ∈ S_xy,
              ∑ q ∈ range g, Real.cos ((m : ℝ) * θ₀ j₀ + 2 * Real.pi * (q : ℝ) * (((m : ℤ) * (z : ℤ) : ℤ) : ℝ) / (g : ℝ))| :=
            abs_sum_le_sum_abs _ _
          _ ≤ ∑ m ∈ Icc 1 9, if g ∣ m then (D : ℝ) * (|aCoeff m| * ((bad5Nint u v : ℕ) : ℝ) / (2 * ((m / g : ℕ) : ℝ) * (z : ℝ))) else 0 :=
            sum_le_sum hterm_m
          _ = (D : ℝ) * (bad5TailErr u v g / (z : ℝ)) := by
            rw [← sum_filter]
            have hbij : (Icc 1 9).filter (fun m => g ∣ m) = (Icc 1 (9 / g)).image (fun t => g * t) := by
              ext m
              simp only [mem_filter, mem_Icc, mem_image]
              constructor
              · rintro ⟨⟨hm1, hm9⟩, ⟨t, rfl⟩⟩
                refine ⟨t, ⟨?_, ?_⟩, rfl⟩
                · exact Nat.pos_of_ne_zero (fun ht0 => by rw [ht0, mul_zero] at hm1; omega)
                · exact Nat.le_div_iff_mul_le hg |>.mpr (by linarith)
              · rintro ⟨t, ⟨ht1, ht9⟩, rfl⟩
                have hmul_le : t * g ≤ 9 := (Nat.le_div_iff_mul_le hg).mp ht9
                refine ⟨⟨by nlinarith, by linarith⟩, ⟨t, rfl⟩⟩
            rw [hbij, sum_image (fun t1 _ t2 _ h => Nat.eq_of_mul_eq_mul_left hg h)]
            unfold bad5TailErr
            rw [sum_div, mul_sum]
            apply sum_congr rfl
            intro t _
            rw [Nat.mul_div_cancel_left t hg]
            ring
      have hneg := neg_le_abs (∑ m ∈ Icc 1 9, aCoeff m * ∑ j₀ ∈ S_xy,
          ∑ q ∈ range g, Real.cos ((m : ℝ) * θ₀ j₀ + 2 * Real.pi * (q : ℝ) * (((m : ℤ) * (z : ℤ) : ℤ) : ℝ) / (g : ℝ)))
      linarith [hRpoly_ge, hsum_Rpoly, htot_err]
  -- Now combine hb1, hb2, hc_eq, hq_lb via bad5_ge10_numeric / bad5_le9_numeric!
  have hgR : (0 : ℝ) < g := by exact_mod_cast hg
  have hzR : (0 : ℝ) < z := by exact_mod_cast hz
  have hvR : (0 : ℝ) < v := by exact_mod_cast hv
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  have h16R : 16 * (v : ℝ) ≤ (g : ℝ) * (z : ℝ) := by exact_mod_cast h16
  have hslack : 0 < 400 - cuv - 2128 / 9 + 998 * aCoeff 0 * puv := by
    have hn := bad5_ge10_numeric u v huv
    have h21 : 0 < 2128 * ((u + v : ℕ) : ℝ) / 9 := by positivity
    have h16v : 0 < 16 * (v : ℝ) := by positivity
    nlinarith
  have hnum_le : 2128 * ((u + v : ℕ) : ℝ) / 9 + 998 * (g : ℝ) * (z : ℝ) * errTerm ≤
      (16 * (v : ℝ)) * (400 - cuv - 2128 / 9 + 998 * aCoeff 0 * puv) := by
    by_cases hg10 : 10 ≤ g
    · have herr0 : errTerm = 0 := if_pos hg10
      rw [herr0, mul_zero, add_zero]
      exact bad5_ge10_numeric u v huv
    · have hg1 : 1 ≤ g := hg
      have hg9 : g ≤ 9 := by omega
      have herr_eq : errTerm = bad5TailErr u v g / (z : ℝ) := if_neg hg10
      rw [herr_eq]
      have hz0 : (z : ℝ) ≠ 0 := hzR.ne'
      rw [show 998 * (g : ℝ) * (z : ℝ) * (bad5TailErr u v g / (z : ℝ)) = 998 * (g : ℝ) * bad5TailErr u v g by
        field_simp [hz0]]
      exact bad5_le9_numeric u v g huv hg1 hg9
  have hgz_mul : 2128 * ((u + v : ℕ) : ℝ) / 9 + 998 * (g : ℝ) * (z : ℝ) * errTerm ≤
      (g : ℝ) * (z : ℝ) * (400 - cuv - 2128 / 9 + 998 * aCoeff 0 * puv) := by
    calc _ ≤ (16 * (v : ℝ)) * (400 - cuv - 2128 / 9 + 998 * aCoeff 0 * puv) := hnum_le
      _ ≤ ((g : ℝ) * (z : ℝ)) * (400 - cuv - 2128 / 9 + 998 * aCoeff 0 * puv) :=
          mul_le_mul_of_nonneg_right h16R hslack.le
  have hcomb :
      cuv + (1064 / 9 + 2128 * (u : ℝ) / (9 * (g : ℝ) * (z : ℝ))) +
      (1064 / 9 + 2128 * (v : ℝ) / (9 * (g : ℝ) * (z : ℝ))) -
      998 * (aCoeff 0 * puv - errTerm) ≤ 400 := by
    have hdiff_gz :
        ((cuv + (1064 / 9 + 2128 * (u : ℝ) / (9 * (g : ℝ) * (z : ℝ))) +
          (1064 / 9 + 2128 * (v : ℝ) / (9 * (g : ℝ) * (z : ℝ))) -
          998 * (aCoeff 0 * puv - errTerm)) - 400) * ((g : ℝ) * (z : ℝ)) =
        (2128 * ((u + v : ℕ) : ℝ) / 9 + 998 * (g : ℝ) * (z : ℝ) * errTerm) -
        (g : ℝ) * (z : ℝ) * (400 - cuv - 2128 / 9 + 998 * aCoeff 0 * puv) := by
      have hg0 : (g : ℝ) ≠ 0 := hgR.ne'
      have hz0 : (z : ℝ) ≠ 0 := hzR.ne'
      push_cast
      field_simp [hg0, hz0]
      ring
    have hneg_prod : ((cuv + (1064 / 9 + 2128 * (u : ℝ) / (9 * (g : ℝ) * (z : ℝ))) +
        (1064 / 9 + 2128 * (v : ℝ) / (9 * (g : ℝ) * (z : ℝ))) -
        998 * (aCoeff 0 * puv - errTerm)) - 400) * ((g : ℝ) * (z : ℝ)) ≤ 0 := by
      rw [hdiff_gz]; linarith
    have hgz_pos : 0 < (g : ℝ) * (z : ℝ) := by positivity
    nlinarith
  have hR_main :
      (900 + (wPair (g * u) (g * v) : ℝ)) * (∑ j ∈ range D, if arcPred (g * u) D j ∧ arcPred (g * v) D j then (1 : ℝ) else 0) +
      (900 + (wPair (g * u) z : ℝ)) * (∑ j ∈ range D, if arcPred (g * u) D j ∧ arcPred z D j then (1 : ℝ) else 0) +
      (900 + (wPair (g * v) z : ℝ)) * (∑ j ∈ range D, if arcPred (g * v) D j ∧ arcPred z D j then (1 : ℝ) else 0) -
      998 * (∑ j ∈ range D, if arcPred (g * u) D j ∧ arcPred (g * v) D j ∧ arcPred z D j then (1 : ℝ) else 0) ≤
      400 * (D : ℝ) := by
    calc _ ≤ (D : ℝ) * cuv + (D : ℝ) * (1064 / 9 + 2128 * (u : ℝ) / (9 * (g : ℝ) * (z : ℝ))) +
             (D : ℝ) * (1064 / 9 + 2128 * (v : ℝ) / (9 * (g : ℝ) * (z : ℝ))) -
             998 * ((D : ℝ) * (aCoeff 0 * puv - errTerm)) := by
           dsimp only [D, cuv, puv] at hq_lb ⊢
           have h3L_cast : ((3 * L' : ℕ) : ℝ) = 3 * (L' : ℝ) := by push_cast; rfl
           rw [h3L_cast] at hq_lb hc_eq ⊢
           linarith [hb1, hb2, hc_eq, hq_lb]
      _ = (D : ℝ) * (cuv + (1064 / 9 + 2128 * (u : ℝ) / (9 * (g : ℝ) * (z : ℝ))) +
             (1064 / 9 + 2128 * (v : ℝ) / (9 * (g : ℝ) * (z : ℝ))) -
             998 * (aCoeff 0 * puv - errTerm)) := by ring
      _ ≤ (D : ℝ) * 400 := mul_le_mul_of_nonneg_left hcomb hDR.le
      _ = 400 * (D : ℝ) := by ring
  exact_mod_cast hR_main

end BergerManiT3
