import Mathlib

namespace BergerManiT3

noncomputable def S_poly (u : ℝ) : ℝ :=
  (-17 * u ^ 4 - 8 * u ^ 3 + 22 * u ^ 2 + 15 * u + 1) / 10

noncomputable def R_poly (u : ℝ) : ℝ :=
  (u - 1 / 2) * (S_poly u) ^ 2

lemma R_poly_le_zero {u : ℝ} (hu : u ≤ 1 / 2) : R_poly u ≤ 0 := by
  unfold R_poly
  have hs : 0 ≤ (S_poly u) ^ 2 := sq_nonneg _
  nlinarith

lemma R_poly_le_one {u : ℝ} (hlo : 1 / 2 ≤ u) (hhi : u ≤ 1) : R_poly u ≤ 1 := by
  let a : ℝ := 2 * (1 - u)
  let b : ℝ := 2 * u - 1
  have ha : 0 ≤ a := by dsimp [a]; linarith
  have hb : 0 ≤ b := by dsimp [b]; linarith
  have hab : a + b = 1 := by dsimp [a, b]; ring
  have hid : (a + b) ^ 3 * (1 - R_poly u) =
      (1 : ℝ) * a ^ 12 +
      (577919 / 51200 : ℝ) * a ^ 11 * b +
      (2909149 / 51200 : ℝ) * a ^ 10 * b ^ 2 +
      (8561229 / 51200 : ℝ) * a ^ 9 * b ^ 3 +
      (16206399 / 51200 : ℝ) * a ^ 8 * b ^ 4 +
      (159491 / 400 : ℝ) * a ^ 7 * b ^ 5 +
      (16633 / 50 : ℝ) * a ^ 6 * b ^ 6 +
      (112163 / 640 : ℝ) * a ^ 5 * b ^ 7 +
      (81689 / 1600 : ℝ) * a ^ 4 * b ^ 8 +
      (4219 / 800 : ℝ) * a ^ 3 * b ^ 9 +
      (3 / 32 : ℝ) * a ^ 2 * b ^ 10 +
      (14 / 25 : ℝ) * a * b ^ 11 +
      (31 / 200 : ℝ) * b ^ 12 := by
    dsimp [a, b, R_poly, S_poly]
    ring
  have hnonneg : 0 ≤ (a + b) ^ 3 * (1 - R_poly u) := by
    rw [hid]
    positivity
  rw [hab, one_pow, one_mul] at hnonneg
  linarith

noncomputable def aCoeff (m : ℕ) : ℝ :=
  match m with
  | 0 => 1113 / 5120
  | 1 => -5207 / 12800
  | 2 => 937 / 3200
  | 3 => -821 / 6400
  | 4 => -143 / 6400
  | 5 => 23 / 256
  | 6 => -53 / 640
  | 7 => 679 / 25600
  | 8 => 51 / 5120
  | 9 => -289 / 25600
  | _ => 0

lemma cos_step (n : ℕ) (x : ℝ) :
    Real.cos (((n + 2 : ℕ) : ℝ) * x) =
      2 * Real.cos x * Real.cos (((n + 1 : ℕ) : ℝ) * x) - Real.cos ((n : ℝ) * x) := by
  have h1 : (((n + 2 : ℕ) : ℝ) * x) = (((n + 1 : ℕ) : ℝ) * x) + x := by push_cast; ring
  have h2 : ((n : ℝ) * x) = (((n + 1 : ℕ) : ℝ) * x) - x := by push_cast; ring
  rw [h1, h2, Real.cos_add, Real.cos_sub]
  ring

lemma R_poly_neg_cos (x : ℝ) :
    R_poly (-Real.cos x) = aCoeff 0 + ∑ m ∈ Finset.Icc 1 9, aCoeff m * Real.cos ((m : ℝ) * x) := by
  have c2 : Real.cos (2 * x) = 2 * (Real.cos x) ^ 2 - 1 := Real.cos_two_mul x
  have c3 : Real.cos ((3 : ℝ) * x) = 2 * Real.cos x * Real.cos ((2 : ℝ) * x) - Real.cos ((1 : ℝ) * x) := by
    simpa using cos_step 1 x
  have c4 : Real.cos ((4 : ℝ) * x) = 2 * Real.cos x * Real.cos ((3 : ℝ) * x) - Real.cos ((2 : ℝ) * x) := by
    simpa using cos_step 2 x
  have c5 : Real.cos ((5 : ℝ) * x) = 2 * Real.cos x * Real.cos ((4 : ℝ) * x) - Real.cos ((3 : ℝ) * x) := by
    simpa using cos_step 3 x
  have c6 : Real.cos ((6 : ℝ) * x) = 2 * Real.cos x * Real.cos ((5 : ℝ) * x) - Real.cos ((4 : ℝ) * x) := by
    simpa using cos_step 4 x
  have c7 : Real.cos ((7 : ℝ) * x) = 2 * Real.cos x * Real.cos ((6 : ℝ) * x) - Real.cos ((5 : ℝ) * x) := by
    simpa using cos_step 5 x
  have c8 : Real.cos ((8 : ℝ) * x) = 2 * Real.cos x * Real.cos ((7 : ℝ) * x) - Real.cos ((6 : ℝ) * x) := by
    simpa using cos_step 6 x
  have c9 : Real.cos ((9 : ℝ) * x) = 2 * Real.cos x * Real.cos ((8 : ℝ) * x) - Real.cos ((7 : ℝ) * x) := by
    simpa using cos_step 7 x
  rw [show Finset.Icc 1 9 = ({1, 2, 3, 4, 5, 6, 7, 8, 9} : Finset ℕ) by decide]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  simp only [aCoeff]
  norm_num
  rw [c9, c8, c7, c6, c5, c4, c3, c2]
  simp only [one_mul, Nat.cast_ofNat, R_poly, S_poly]
  ring

end BergerManiT3
