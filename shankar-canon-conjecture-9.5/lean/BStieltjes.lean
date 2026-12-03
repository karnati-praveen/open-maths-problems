import Mathlib

/-!
Shankar (arXiv:2608.30002v2), Theorem 6.2:
  B_k = C(3k,k) - 2 C(3k,k-1) + C(3k,k-2) = (k^2+k+2)/(2(k+1)(2k+1)) * C(3k,k).
We prove the decomposition
  B_k = (1/9) C(3k+2,k) + (8/9) * C(3k,k) / ((k+1)(2k+1)),
which exhibits B as a convex combination of the binomial moment sequence C(3k+2,k)
and the product sequence C(3k,k) * 1/(2k+1) * 1/(k+1).
-/

open Nat

/-- the three-binomial closed form, with out-of-range binomials equal to 0 -/
def Bbin (k : ℕ) : ℚ :=
  (choose (3*k) k : ℚ)
    - 2 * (if 1 ≤ k then (choose (3*k) (k-1) : ℚ) else 0)
    + (if 2 ≤ k then (choose (3*k) (k-2) : ℚ) else 0)

/-- the decomposition -/
def Bdec (k : ℕ) : ℚ :=
  (choose (3*k+2) k : ℚ) / 9 + 8/9 * (choose (3*k) k : ℚ) / (((k:ℚ)+1) * (2*k+1))

/-- the rational closed form -/
def Brat (k : ℕ) : ℚ :=
  ((k:ℚ)^2 + k + 2) / (2 * ((k:ℚ)+1) * (2*k+1)) * (choose (3*k) k : ℚ)

lemma choose_3k2 (k : ℕ) :
    (choose (3*k+2) k : ℚ) * ((2*k+1) * (2*k+2))
      = (choose (3*k) k : ℚ) * ((3*k+1) * (3*k+2)) := by
  -- Nat.choose_mul_succ_eq : n.choose k * (n + 1) = (n + 1).choose k * (n + 1 - k)
  have a0 := Nat.choose_mul_succ_eq (3*k) k
  have b0 := Nat.choose_mul_succ_eq (3*k+1) k
  rw [show 3*k+1-k = 2*k+1 by omega] at a0
  rw [show 3*k+1+1 = 3*k+2 by omega, show 3*k+2-k = 2*k+2 by omega] at b0
  have a : (choose (3*k) k : ℚ) * (3*k+1) = (choose (3*k+1) k : ℚ) * (2*k+1) := by
    exact_mod_cast a0
  have b : (choose (3*k+1) k : ℚ) * (3*k+2) = (choose (3*k+2) k : ℚ) * (2*k+2) := by
    exact_mod_cast b0
  linear_combination (-(2*(k:ℚ)+1)) * b + (-(3*(k:ℚ)+2)) * a

lemma choose_km1 (m : ℕ) :
    (choose (3*(m+1)) m : ℚ) * (2*m+3) = (choose (3*(m+1)) (m+1) : ℚ) * (m+1) := by
  have h := Nat.choose_succ_right_eq (3*(m+1)) m
  -- choose n (m+1) * (m+1) = choose n m * (n - m)
  have e : 3*(m+1) - m = 2*m+3 := by omega
  rw [e] at h
  exact_mod_cast h.symm

lemma choose_km2 (m : ℕ) :
    (choose (3*(m+2)) m : ℚ) * ((2*m+5)*(2*m+6))
      = (choose (3*(m+2)) (m+2) : ℚ) * ((m+1)*(m+2)) := by
  have h1 := Nat.choose_succ_right_eq (3*(m+2)) m
  have h2 := Nat.choose_succ_right_eq (3*(m+2)) (m+1)
  have e1 : 3*(m+2) - m = 2*m+6 := by omega
  have e2 : 3*(m+2) - (m+1) = 2*m+5 := by omega
  rw [e1] at h1; rw [e2] at h2
  have q1 : (choose (3*(m+2)) (m+1) : ℚ) * (m+1) = (choose (3*(m+2)) m : ℚ) * (2*m+6) := by
    exact_mod_cast h1
  have q2 : (choose (3*(m+2)) (m+2) : ℚ) * (m+2) = (choose (3*(m+2)) (m+1) : ℚ) * (2*m+5) := by
    exact_mod_cast h2
  linear_combination (-(2*(m:ℚ)+5)) * q1 + (-((m:ℚ)+1)) * q2

theorem Brat_eq_Bdec (k : ℕ) : Brat k = Bdec k := by
  unfold Brat Bdec
  have h := choose_3k2 k
  have p1 : ((k:ℚ)+1) ≠ 0 := by positivity
  have p2 : (2*(k:ℚ)+1) ≠ 0 := by positivity
  have p3 : (2*(k:ℚ)+2) ≠ 0 := by positivity
  have hc : (choose (3*k+2) k : ℚ) = (choose (3*k) k : ℚ) * ((3*k+1)*(3*k+2)) / ((2*k+1)*(2*k+2)) := by
    field_simp; linarith [h]
  rw [hc]; field_simp; ring

theorem Bbin_eq_Brat (k : ℕ) : Bbin k = Brat k := by
  unfold Bbin Brat
  rcases k with _ | _ | m
  · norm_num
  · norm_num
  · -- k = m+2
    rw [if_pos (by omega), if_pos (by omega),
      show m + 1 + 1 - 1 = m + 1 by omega, show m + 1 + 1 - 2 = m by omega,
      show m + 1 + 1 = m + 2 by omega]
    have a := choose_km2 m
    have b0 := Nat.choose_succ_right_eq (3*(m+2)) (m+1)
    have e2 : 3*(m+2) - (m+1) = 2*m+5 := by omega
    rw [e2] at b0
    have b : (choose (3*(m+2)) (m+2) : ℚ) * (m+2) = (choose (3*(m+2)) (m+1) : ℚ) * (2*m+5) := by
      exact_mod_cast b0
    set A := (choose (3*(m+2)) (m+2) : ℚ)
    have hb : (choose (3*(m+2)) (m+1) : ℚ) = A * (m+2) / (2*m+5) := by
      field_simp; linarith [b]
    have ha : (choose (3*(m+2)) m : ℚ) = A * ((m+1)*(m+2)) / ((2*m+5)*(2*m+6)) := by
      field_simp; linarith [a]
    rw [hb, ha]
    push_cast
    field_simp
    ring

/-- Main identity: the paper's closed form equals the moment decomposition. -/
theorem B_decomposition (k : ℕ) : Bbin k = Bdec k := by
  rw [Bbin_eq_Brat, Brat_eq_Bdec]

/-- sanity: first values 1,1,4,21,121,728,4488 -/
example : (List.range 7).map Bbin = [1,1,4,21,121,728,4488] := by
  simp [List.range, List.range.loop, Bbin, Nat.choose]; norm_num



open MeasureTheory Set

noncomputable section

/-- volume restricted to [0,1] -/
abbrev unif : Measure ℝ := volume.restrict (Icc (0:ℝ) 1)

instance : IsProbabilityMeasure unif := ⟨by simp [unif]⟩

lemma unif_moment (k : ℕ) : ∫ u, u ^ k ∂unif = 1 / ((k:ℝ) + 1) := by
  rw [unif, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    integral_pow]
  simp

lemma unif_moment_sq (k : ℕ) : ∫ s, (s ^ 2) ^ k ∂unif = 1 / (2 * (k:ℝ) + 1) := by
  simp_rw [← pow_mul]
  rw [unif_moment]; push_cast; ring_nf

lemma integrable_pow_unif (k : ℕ) : Integrable (fun u : ℝ => u ^ k) unif := by
  apply Integrable.of_bound (C := 1)
  · exact (continuous_pow k).aestronglyMeasurable
  · rw [unif, ae_restrict_iff' measurableSet_Icc]
    refine Filter.Eventually.of_forall (fun u hu => ?_)
    rw [Real.norm_eq_abs, abs_pow, abs_of_nonneg hu.1]
    exact pow_le_one₀ hu.1 hu.2

lemma integrable_pow_of_supp (ν : Measure ℝ) [IsFiniteMeasure ν]
    (hs : ∀ᵐ x ∂ν, x ∈ Icc (0:ℝ) (27/4)) (k : ℕ) : Integrable (fun x : ℝ => x ^ k) ν := by
  apply Integrable.of_bound (C := (27/4:ℝ) ^ k)
  · exact (continuous_pow k).aestronglyMeasurable
  · filter_upwards [hs] with x hx
    rw [Real.norm_eq_abs, abs_pow, abs_of_nonneg hx.1]
    exact pow_le_pow_left₀ hx.1 hx.2 k

/-- the multiplicative map (u,s,y) ↦ u s² y -/
def g3 (p : ℝ × ℝ × ℝ) : ℝ := p.1 * (p.2.1 ^ 2 * p.2.2)

lemma g3_meas : Measurable g3 := by unfold g3; fun_prop

/-- The measure ν_B = (1/9) ν₂ + (8/9) Law(U S² Y). -/
def nuB (ν0 ν2 : Measure ℝ) : Measure ℝ :=
  (1/9 : ENNReal) • ν2 + (8/9 : ENNReal) • (unif.prod (unif.prod ν0)).map g3

/-- Moments of Law(U S² Y). -/
lemma moment_prod (ν0 : Measure ℝ) [IsProbabilityMeasure ν0] (k : ℕ) :
    ∫ x, x ^ k ∂((unif.prod (unif.prod ν0)).map g3)
      = 1 / ((k:ℝ) + 1) * (1 / (2 * (k:ℝ) + 1) * ∫ y, y ^ k ∂ν0) := by
  rw [integral_map g3_meas.aemeasurable (continuous_pow k).aestronglyMeasurable]
  have : (fun p : ℝ × ℝ × ℝ => g3 p ^ k)
      = fun p => p.1 ^ k * ((p.2.1 ^ 2) ^ k * p.2.2 ^ k) := by
    funext p; simp [g3, mul_pow]
  rw [this, integral_prod_mul (fun u : ℝ => u ^ k)
      (fun q : ℝ × ℝ => (q.1 ^ 2) ^ k * q.2 ^ k)]
  rw [integral_prod_mul (fun s : ℝ => (s ^ 2) ^ k) (fun y : ℝ => y ^ k)]
  rw [unif_moment, unif_moment_sq]

lemma integrable_map_pow (ν0 : Measure ℝ) [IsProbabilityMeasure ν0]
    (hs : ∀ᵐ x ∂ν0, x ∈ Icc (0:ℝ) (27/4)) (k : ℕ) :
    Integrable (fun x : ℝ => x ^ k) ((unif.prod (unif.prod ν0)).map g3) := by
  refine (integrable_map_measure (μ := unif.prod (unif.prod ν0))
    (continuous_pow k).aestronglyMeasurable g3_meas.aemeasurable).mpr ?_
  have : ((fun x : ℝ => x ^ k) ∘ g3)
      = fun p : ℝ × ℝ × ℝ => p.1 ^ k * ((p.2.1 ^ 2) ^ k * p.2.2 ^ k) := by
    funext p; simp [g3, mul_pow]
  rw [this]
  refine Integrable.mul_prod (f := fun u : ℝ => u ^ k)
    (g := fun q : ℝ × ℝ => (q.1 ^ 2) ^ k * q.2 ^ k) (integrable_pow_unif k) ?_
  refine Integrable.mul_prod (f := fun s : ℝ => (s ^ 2) ^ k) (g := fun y : ℝ => y ^ k)
    ?_ (integrable_pow_of_supp ν0 hs k)
  simp_rw [← pow_mul]; exact integrable_pow_unif _

/-- Main theorem, conditional on the Młotkowski–Penson measures ν(3,0), ν(3,2)
(arXiv:1309.0595), supplied as hypotheses (not axioms). -/
theorem B_is_stieltjes (ν0 ν2 : Measure ℝ) [IsProbabilityMeasure ν0] [IsProbabilityMeasure ν2]
    (s0 : ∀ᵐ x ∂ν0, x ∈ Icc (0:ℝ) (27/4)) (s2 : ∀ᵐ x ∂ν2, x ∈ Icc (0:ℝ) (27/4))
    (m0 : ∀ k : ℕ, ∫ x, x ^ k ∂ν0 = (Nat.choose (3*k) k : ℝ))
    (m2 : ∀ k : ℕ, ∫ x, x ^ k ∂ν2 = (Nat.choose (3*k+2) k : ℝ)) :
    IsProbabilityMeasure (nuB ν0 ν2) ∧
    (nuB ν0 ν2) (Iio 0) = 0 ∧
    ∀ k : ℕ, ∫ x, x ^ k ∂(nuB ν0 ν2)
      = (Nat.choose (3*k+2) k : ℝ) / 9
        + 8/9 * (Nat.choose (3*k) k : ℝ) / (((k:ℝ)+1) * (2*k+1)) := by
  have hP : IsProbabilityMeasure ((unif.prod (unif.prod ν0)).map g3) :=
    Measure.isProbabilityMeasure_map g3_meas.aemeasurable
  refine ⟨⟨?_⟩, ?_, ?_⟩
  · simp only [nuB, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [ENNReal.div_add_div_same]; norm_num
    exact ENNReal.div_self (by norm_num) (by norm_num)
  · have h2 : ν2 (Iio 0) = 0 := by
      rw [ae_iff] at s2
      exact measure_mono_null (fun x hx => fun h => not_le.mpr hx h.1) s2
    have hu : ∀ᵐ p ∂(unif.prod (unif.prod ν0)), p.1 ∈ Icc (0:ℝ) 1 :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
    have hy : ∀ᵐ p ∂(unif.prod (unif.prod ν0)), p.2.2 ∈ Icc (0:ℝ) (27/4) :=
      Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_snd.ae s0)
    have hpos : ∀ᵐ p ∂(unif.prod (unif.prod ν0)), 0 ≤ g3 p := by
      filter_upwards [hu, hy] with p h1 h2
      exact mul_nonneg h1.1 (mul_nonneg (sq_nonneg _) h2.1)
    have hm : ((unif.prod (unif.prod ν0)).map g3) (Iio 0) = 0 := by
      rw [Measure.map_apply g3_meas measurableSet_Iio]
      rw [ae_iff] at hpos
      exact measure_mono_null (fun p hp => not_le.mpr hp) hpos
    simp [nuB, h2, hm]
  · intro k
    simp only [nuB]
    rw [integral_add_measure, integral_smul_measure, integral_smul_measure,
      moment_prod ν0, m0, m2]
    · simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat, smul_eq_mul]
      have p1 : ((k:ℝ)+1) ≠ 0 := by positivity
      have p2 : (2*(k:ℝ)+1) ≠ 0 := by positivity
      field_simp
    · exact (integrable_pow_of_supp ν2 s2 k).smul_measure (by simp)
    · exact (integrable_map_pow ν0 s0 k).smul_measure (ENNReal.div_ne_top (by norm_num) (by norm_num))


/-- **Main result.** Given the Młotkowski–Penson probability measures ν(3,0), ν(3,2)
on [0,27/4] with moments C(3k,k) and C(3k+2,k) (arXiv:1309.0595, p=3, r∈{0,2}),
the probability measure `nuB ν0 ν2` lives on [0,∞) and has k-th moment equal to
Shankar's B_k = C(3k,k) − 2C(3k,k−1) + C(3k,k−2) for every k ≥ 0.
Hence (B_k) is a Stieltjes moment sequence. -/
theorem B_stieltjes_moment (ν0 ν2 : Measure ℝ) [IsProbabilityMeasure ν0] [IsProbabilityMeasure ν2]
    (s0 : ∀ᵐ x ∂ν0, x ∈ Icc (0:ℝ) (27/4)) (s2 : ∀ᵐ x ∂ν2, x ∈ Icc (0:ℝ) (27/4))
    (m0 : ∀ k : ℕ, ∫ x, x ^ k ∂ν0 = (Nat.choose (3*k) k : ℝ))
    (m2 : ∀ k : ℕ, ∫ x, x ^ k ∂ν2 = (Nat.choose (3*k+2) k : ℝ)) :
    IsProbabilityMeasure (nuB ν0 ν2) ∧ (nuB ν0 ν2) (Iio 0) = 0 ∧
    ∀ k : ℕ, ∫ x, x ^ k ∂(nuB ν0 ν2) = ((Bbin k : ℚ) : ℝ) := by
  obtain ⟨h1, h2, h3⟩ := B_is_stieltjes ν0 ν2 s0 s2 m0 m2
  refine ⟨h1, h2, fun k => ?_⟩
  rw [h3 k, B_decomposition k, Bdec]
  push_cast
  ring

#print axioms B_decomposition
#print axioms B_stieltjes_moment
