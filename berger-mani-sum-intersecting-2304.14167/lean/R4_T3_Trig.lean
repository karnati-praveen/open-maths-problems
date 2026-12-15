import Mathlib
import R4_T3_Poly
import R4_T3_Grid

namespace BergerManiT3

open Finset

lemma R_poly_neg_cos_le_arcPred (x D j : ℕ) (_hx : 0 < x) (hD : 0 < D) :
    R_poly (-Real.cos (2 * Real.pi * (((2 * j + 1) * x : ℕ) : ℝ) / (2 * (D : ℝ)))) ≤
      if arcPred x D j then 1 else 0 := by
  let r : ℕ := (2 * j + 1) * x % (2 * D)
  let q : ℕ := (2 * j + 1) * x / (2 * D)
  have hr_lt : r < 2 * D := Nat.mod_lt _ (by positivity)
  have hdiv : (((2 * j + 1) * x : ℕ) : ℝ) = (2 * (D : ℝ)) * (q : ℝ) + (r : ℝ) := by
    have heq : (2 * j + 1) * x = (2 * D) * q + r := (Nat.div_add_mod ((2 * j + 1) * x) (2 * D)).symm
    exact_mod_cast heq
  have hθ : 2 * Real.pi * (((2 * j + 1) * x : ℕ) : ℝ) / (2 * (D : ℝ)) =
      2 * Real.pi * (r : ℝ) / (2 * (D : ℝ)) + (q : ℤ) * (2 * Real.pi) := by
    have hD0 : (2 * (D : ℝ)) ≠ 0 := by positivity
    rw [show (((2 * j + 1) * x : ℕ) : ℝ) = (2 * (D : ℝ)) * (q : ℝ) + (r : ℝ) from hdiv]
    rw [Int.cast_natCast]
    field_simp [hD0]
    ring
  rw [hθ, Real.cos_add_int_mul_two_pi]
  let y : ℝ := 2 * Real.pi * (r : ℝ) / (2 * (D : ℝ))
  have hy0 : 0 ≤ y := by dsimp [y]; positivity
  have hy2pi : y ≤ 2 * Real.pi := by
    dsimp [y]
    have hD0 : (0 : ℝ) < 2 * (D : ℝ) := by positivity
    rw [div_le_iff₀ hD0]
    have hrle : (r : ℝ) ≤ 2 * (D : ℝ) := by exact_mod_cast hr_lt.le
    nlinarith [Real.pi_pos]
  have hcos_2pi_div_3 : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
    ring
  by_cases harc : arcPred x D j
  · rw [if_pos harc]
    have harc' : 2 * D < 3 * r ∧ 3 * r < 4 * D := harc
    have hy_lo : 2 * Real.pi / 3 ≤ y := by
      dsimp [y]
      have hD0 : (0 : ℝ) < 2 * (D : ℝ) := by positivity
      have h1 : (2 * (D : ℝ)) ≤ 3 * (r : ℝ) := by exact_mod_cast harc'.1.le
      rw [le_div_iff₀ hD0]
      nlinarith [Real.pi_pos]
    have hy_hi : y ≤ 4 * Real.pi / 3 := by
      dsimp [y]
      have hD0 : (0 : ℝ) < 2 * (D : ℝ) := by positivity
      have h2 : 3 * (r : ℝ) ≤ 4 * (D : ℝ) := by exact_mod_cast harc'.2.le
      rw [div_le_iff₀ hD0]
      nlinarith [Real.pi_pos]
    have hcos_le : Real.cos y ≤ -1 / 2 := by
      rcases le_total y Real.pi with hyπ | hyπ
      · calc Real.cos y ≤ Real.cos (2 * Real.pi / 3) :=
            Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) hyπ hy_lo
          _ = -1 / 2 := hcos_2pi_div_3
      · have h2y : 2 * Real.pi - y ≤ Real.pi := by linarith
        have h2y_lo : 2 * Real.pi / 3 ≤ 2 * Real.pi - y := by linarith
        have hcos_eq : Real.cos y = Real.cos (2 * Real.pi - y) := by
          rw [Real.cos_two_pi_sub]
        rw [hcos_eq]
        calc Real.cos (2 * Real.pi - y) ≤ Real.cos (2 * Real.pi / 3) :=
            Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) h2y h2y_lo
          _ = -1 / 2 := hcos_2pi_div_3
    have hlo : 1 / 2 ≤ -Real.cos y := by linarith
    have hhi : -Real.cos y ≤ 1 := by linarith [Real.neg_one_le_cos y]
    exact R_poly_le_one hlo hhi
  · rw [if_neg harc]
    have harc' : 3 * r ≤ 2 * D ∨ 4 * D ≤ 3 * r := by
      have : ¬ (2 * D < 3 * r ∧ 3 * r < 4 * D) := harc
      omega
    have hcos_ge : -1 / 2 ≤ Real.cos y := by
      rcases harc' with h1 | h2
      · have hy_hi : y ≤ 2 * Real.pi / 3 := by
          dsimp [y]
          have hD0 : (0 : ℝ) < 2 * (D : ℝ) := by positivity
          have hr1 : 3 * (r : ℝ) ≤ 2 * (D : ℝ) := by exact_mod_cast h1
          rw [div_le_iff₀ hD0]
          nlinarith [Real.pi_pos]
        calc -1 / 2 = Real.cos (2 * Real.pi / 3) := hcos_2pi_div_3.symm
          _ ≤ Real.cos y := Real.cos_le_cos_of_nonneg_of_le_pi hy0 (by linarith [Real.pi_pos]) hy_hi
      · have hy_lo : 4 * Real.pi / 3 ≤ y := by
          dsimp [y]
          have hD0 : (0 : ℝ) < 2 * (D : ℝ) := by positivity
          have hr2 : 4 * (D : ℝ) ≤ 3 * (r : ℝ) := by exact_mod_cast h2
          rw [le_div_iff₀ hD0]
          nlinarith [Real.pi_pos]
        have h2y0 : 0 ≤ 2 * Real.pi - y := by linarith
        have h2y_hi : 2 * Real.pi - y ≤ 2 * Real.pi / 3 := by linarith
        rw [show Real.cos y = Real.cos (2 * Real.pi - y) from (Real.cos_two_pi_sub y).symm]
        calc -1 / 2 = Real.cos (2 * Real.pi / 3) := hcos_2pi_div_3.symm
          _ ≤ Real.cos (2 * Real.pi - y) :=
              Real.cos_le_cos_of_nonneg_of_le_pi h2y0 (by linarith [Real.pi_pos]) h2y_hi
    exact R_poly_le_zero (by linarith)

lemma cos_arith_prog_sum_zero (g : ℕ) (k : ℤ) (hg : 0 < g) (hdvd : ¬ (g : ℤ) ∣ k) (θ₀ : ℝ) :
    ∑ q ∈ Finset.range g, Real.cos (θ₀ + 2 * Real.pi * (q : ℝ) * (k : ℝ) / (g : ℝ)) = 0 := by
  let α : ℝ := 2 * Real.pi * (k : ℝ) / (g : ℝ)
  let w : ℂ := Complex.exp (Complex.I * (α : ℂ))
  have hw_pow : ∀ q : ℕ, w ^ q = Complex.exp (Complex.I * (((q : ℝ) * α : ℝ) : ℂ)) := by
    intro q
    dsimp [w]
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hwg : w ^ g = 1 := by
    rw [hw_pow g, Complex.exp_eq_one_iff]
    refine ⟨k, ?_⟩
    dsimp [α]
    have hg0 : (g : ℂ) ≠ 0 := by exact_mod_cast hg.ne'
    push_cast
    field_simp [hg0]
  have hw1 : w ≠ 1 := by
    intro h
    dsimp [w] at h
    rw [Complex.exp_eq_one_iff] at h
    rcases h with ⟨m, hm⟩
    have hα : Complex.I * (α : ℂ) = (m : ℂ) * (2 * Real.pi * Complex.I) := hm
    have hk : ((k : ℤ) : ℂ) = ((m * (g : ℤ) : ℤ) : ℂ) := by
      dsimp [α] at hα
      have hg0 : (g : ℂ) ≠ 0 := by exact_mod_cast hg.ne'
      have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      have hI : Complex.I ≠ 0 := Complex.I_ne_zero
      push_cast at hα
      field_simp [hg0, hpi, hI] at hα
      push_cast
      linear_combination hα
    have hk_int : k = m * (g : ℤ) := by exact_mod_cast hk
    exact hdvd ⟨m, by rw [hk_int, mul_comm]⟩
  have hgeom : ∑ q ∈ Finset.range g, w ^ q = 0 := by
    rw [geom_sum_eq hw1, hwg, sub_self, zero_div]
  have hre : (Complex.exp (Complex.I * (θ₀ : ℂ)) * ∑ q ∈ Finset.range g, w ^ q).re = 0 := by
    rw [hgeom, mul_zero, Complex.zero_re]
  rw [Finset.mul_sum] at hre
  have hsum_re : (∑ q ∈ Finset.range g, Complex.exp (Complex.I * (θ₀ : ℂ)) * w ^ q).re =
      ∑ q ∈ Finset.range g, Real.cos (θ₀ + 2 * Real.pi * (q : ℝ) * (k : ℝ) / (g : ℝ)) := by
    rw [Complex.re_sum]
    apply Finset.sum_congr rfl
    intro q _
    rw [hw_pow q, ← Complex.exp_add]
    have heq : Complex.I * (θ₀ : ℂ) + Complex.I * (((q : ℝ) * α : ℝ) : ℂ) =
        ((θ₀ + 2 * Real.pi * (q : ℝ) * (k : ℝ) / (g : ℝ) : ℝ) : ℂ) * Complex.I := by
      dsimp [α]
      push_cast
      ring
    let φ : ℝ := θ₀ + 2 * Real.pi * (q : ℝ) * (k : ℝ) / (g : ℝ)
    change (Complex.exp (Complex.I * (θ₀ : ℂ) + Complex.I * (((q : ℝ) * α : ℝ) : ℂ))).re = Real.cos φ
    rw [heq, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  linarith

lemma abs_sum_Ico_cos_le (a b : ℕ) (hab : a ≤ b) (θ₀ Δ : ℝ) (hsin : Real.sin (Δ / 2) ≠ 0) :
    |∑ j ∈ Finset.Ico a b, Real.cos (θ₀ + (j : ℝ) * Δ)| ≤ 1 / |Real.sin (Δ / 2)| := by
  let k := b - a
  have hb : a + k = b := Nat.add_sub_of_le hab
  have hsplit : ∑ j ∈ Finset.Ico a b, Real.cos (θ₀ + (j : ℝ) * Δ) =
      ∑ t ∈ Finset.range k, Real.cos (θ₀ + ((a + t : ℕ) : ℝ) * Δ) := by
    rw [← hb, Finset.sum_Ico_eq_sum_range]
    simp
  rw [hsplit]
  let f : ℕ → ℝ := fun t => Real.sin (θ₀ + ((a : ℝ) + (t : ℝ) - 1 / 2) * Δ)
  have hstep : ∀ t : ℕ,
      2 * Real.sin (Δ / 2) * Real.cos (θ₀ + ((a + t : ℕ) : ℝ) * Δ) = f (t + 1) - f t := by
    intro t
    dsimp [f]
    have h1 : θ₀ + ((a : ℝ) + ((t + 1 : ℕ) : ℝ) - 1 / 2) * Δ =
        (θ₀ + ((a + t : ℕ) : ℝ) * Δ) + Δ / 2 := by
      push_cast; ring
    have h2 : θ₀ + ((a : ℝ) + (t : ℝ) - 1 / 2) * Δ =
        (θ₀ + ((a + t : ℕ) : ℝ) * Δ) - Δ / 2 := by
      push_cast; ring
    rw [h1, h2, Real.sin_add, Real.sin_sub]
    ring
  have hmul : 2 * Real.sin (Δ / 2) * ∑ t ∈ Finset.range k, Real.cos (θ₀ + ((a + t : ℕ) : ℝ) * Δ) =
      f k - f 0 := by
    rw [Finset.mul_sum]
    simp_rw [hstep, Finset.sum_range_sub]
  have habs_rhs : |f k - f 0| ≤ 2 := by
    calc |f k - f 0| ≤ |f k| + |f 0| := abs_sub _ _
      _ ≤ 1 + 1 := add_le_add (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)
      _ = 2 := by norm_num
  have habs_lhs : |2 * Real.sin (Δ / 2)| * |∑ t ∈ Finset.range k, Real.cos (θ₀ + ((a + t : ℕ) : ℝ) * Δ)| ≤ 2 := by
    rw [← abs_mul, hmul]
    exact habs_rhs
  have h2s : 0 < |2 * Real.sin (Δ / 2)| := by positivity
  rw [abs_mul, show |(2 : ℝ)| = 2 by norm_num] at habs_lhs
  rw [le_div_iff₀ (by positivity : 0 < |Real.sin (Δ / 2)|)]
  linarith

end BergerManiT3
