module

public import InverseConstants.DiskKernel
public import InverseConstants.Plane

@[expose] public section

/-!
# The potential of the unit disk at a boundary point

The normalizing number of the disk form is the integral of `|p - y| ^ (q - 3)` over the unit disk, for the boundary point `p = (0, -1)`.
-/

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace InverseConstants

lemma norm_sq_plane (x : Plane) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

lemma norm_smul_unitVec {r : ℝ} (hr : 0 < r) (φ : ℝ) : ‖r • unitVec φ‖ = r := by
  have h : ‖r • unitVec φ‖ ^ 2 = r ^ 2 := by
    rw [norm_sq_plane]
    simp only [unitVec, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [Real.sin_sq_add_cos_sq φ]
  exact (sq_eq_sq₀ (norm_nonneg _) hr.le).1 h

lemma mem_ball_chord {r : ℝ} (hr : 0 < r) (φ : ℝ) :
    unitVec (-(Real.pi / 2)) + r • unitVec φ ∈ Metric.ball (0 : Plane) 1 ↔ r < 2 * Real.sin φ := by
  rw [mem_ball_zero_iff, ← sq_lt_one_iff₀ (norm_nonneg _), norm_sq_plane]
  simp only [unitVec, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Real.cos_neg,
    Real.cos_pi_div_two, Real.sin_neg, Real.sin_pi_div_two]
  have e : (0 + r * Real.cos φ) ^ 2 + (-1 + r * Real.sin φ) ^ 2 = 1 + r * (r - 2 * Real.sin φ) := by
    linear_combination r ^ 2 * Real.sin_sq_add_cos_sq φ
  rw [e]
  constructor
  · intro h
    by_contra hc
    push Not at hc
    nlinarith [mul_nonneg hr.le (sub_nonneg.2 hc)]
  · intro h
    nlinarith [mul_pos hr (sub_pos.2 h)]

variable {q : ℝ}

lemma lintegral_rpow_Ioo (hq : 1 < q) {c : ℝ} (hc : 0 ≤ c) :
    ∫⁻ r in Ioo 0 c, ENNReal.ofReal (r ^ (q - 2)) = ENNReal.ofReal (c ^ (q - 1) / (q - 1)) := by
  have hi : IntervalIntegrable (fun r : ℝ => r ^ (q - 2)) volume 0 c := intervalIntegral.intervalIntegrable_rpow' (by linarith)
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hc] at hi
  rw [← ofReal_integral_eq_lintegral_ofReal hi ((ae_restrict_mem measurableSet_Ioo).mono fun r hr => Real.rpow_nonneg hr.1.le _),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hc, integral_rpow (Or.inl (by linarith)),
    show q - 2 + 1 = q - 1 by ring, Real.zero_rpow (by linarith), sub_zero]

lemma circInt_one_eq : circInt q 1 = ∫ u in (0 : ℝ)..Real.pi, (2 * Real.sin u) ^ (q - 1) := by
  have h := intervalIntegral.integral_comp_div (a := 0) (b := 2 * Real.pi) (fun u => (2 * Real.sin u) ^ (q - 1)) (two_ne_zero (α := ℝ))
  rw [zero_div, mul_div_cancel_left₀ _ (two_ne_zero (α := ℝ)), smul_eq_mul] at h
  have e : circInt q 1 = ∫ t in (0 : ℝ)..(2 * Real.pi), (2 * Real.sin (t / 2)) ^ (q - 1) / 2 := by
    rw [circInt]
    simp only [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi), integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    have h1 := circDist_pos ht
    have h2 := Real.sin_sq_eq_half_sub (t / 2)
    rw [show 2 * (t / 2) = t by ring] at h2
    have h3 : 1 - Real.cos ((1 : ℕ) * t) = circDist t ^ 2 / 2 := by
      rw [Nat.cast_one, one_mul, circDist, mul_pow, h2]; ring
    show circDist t ^ (q - 3) * (1 - Real.cos ((1 : ℕ) * t)) = circDist t ^ (q - 1) / 2
    rw [h3, show q - 1 = q - 3 + (2 : ℕ) by push_cast; ring, Real.rpow_add_natCast h1.ne']
    ring
  rw [e, intervalIntegral.integral_div, h]
  ring

/-- **The potential of the unit disk at a boundary point.** -/
theorem disk_potential (hq : 1 < q) :
    ∫ y in Metric.ball (0 : Plane) 1, ‖unitVec (-(Real.pi / 2)) - y‖ ^ (q - 3) = circInt q 1 / (q - 1) := by
  set p : Plane := unitVec (-(Real.pi / 2)) with hp
  set F : Plane → ℝ≥0∞ := (Metric.ball (0 : Plane) 1).indicator fun y => ENNReal.ofReal (‖p - y‖ ^ (q - 3)) with hF
  have hm : Measurable fun y : Plane => ‖p - y‖ ^ (q - 3) := by fun_prop
  have hFm : Measurable F := hm.ennreal_ofReal.indicator measurableSet_ball
  have hin : ∀ φ ∈ Ioo (-Real.pi) Real.pi, ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * F (p + r • unitVec φ) =
      (Ioo 0 Real.pi).indicator (fun φ => ENNReal.ofReal ((2 * Real.sin φ) ^ (q - 1) / (q - 1))) φ := by
    intro φ hφ
    have e : ∀ r ∈ Ioi (0 : ℝ), ENNReal.ofReal r * F (p + r • unitVec φ) =
        (Iio (2 * Real.sin φ)).indicator (fun r => ENNReal.ofReal (r ^ (q - 2))) r := by
      intro r hr
      have hr' : 0 < r := hr
      by_cases h : r < 2 * Real.sin φ
      · rw [hF, indicator_of_mem ((mem_ball_chord hr' φ).2 h), indicator_of_mem (mem_Iio.2 h), sub_add_cancel_left, norm_neg,
          norm_smul_unitVec hr', ← ENNReal.ofReal_mul hr'.le, show q - 2 = q - 3 + 1 by ring, Real.rpow_add_one hr'.ne', mul_comm]
      · rw [hF, indicator_of_notMem (fun h' => h ((mem_ball_chord hr' φ).1 h')), indicator_of_notMem (by simpa using h), mul_zero]
    rw [setLIntegral_congr_fun measurableSet_Ioi e, setLIntegral_indicator measurableSet_Iio, inter_comm, Ioi_inter_Iio]
    by_cases h : φ ∈ Ioo 0 Real.pi
    · rw [indicator_of_mem h]
      exact lintegral_rpow_Ioo hq (mul_nonneg zero_le_two (Real.sin_pos_of_mem_Ioo h).le)
    · have h0 : φ ≤ 0 := by
        by_contra hc
        push Not at hc
        exact h ⟨hc, hφ.2⟩
      have := Real.sin_nonpos_of_nonpos_of_neg_pi_le h0 hφ.1.le
      rw [indicator_of_notMem h, Ioo_eq_empty (by linarith), setLIntegral_empty]
  have hc : Continuous fun u : ℝ => (2 * Real.sin u) ^ (q - 1) / (q - 1) :=
    ((by fun_prop : Continuous fun u : ℝ => 2 * Real.sin u).rpow_const fun _ => Or.inr (by linarith)).div_const _
  have hq0 : 0 < q - 1 := by linarith
  have key : ∫⁻ y, F y = ENNReal.ofReal (circInt q 1 / (q - 1)) := by
    rw [← lintegral_add_left_eq_self F p, ← lintegral_polar (F := fun x => F (p + x)) (hFm.comp (measurable_const_add p)),
      setLIntegral_congr_fun measurableSet_Ioo hin, setLIntegral_indicator measurableSet_Ioo,
      inter_eq_left.2 (Ioo_subset_Ioo (by linarith [Real.pi_pos]) le_rfl),
      ← ofReal_integral_eq_lintegral_ofReal ((hc.integrableOn_Icc (a := 0) (b := Real.pi)).mono_set Ioo_subset_Icc_self)
        ((ae_restrict_mem measurableSet_Ioo).mono fun u hu => div_nonneg (Real.rpow_nonneg
          (mul_nonneg zero_le_two (Real.sin_pos_of_mem_Ioo hu).le) _) hq0.le),
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le Real.pi_pos.le, intervalIntegral.integral_div, circInt_one_eq]
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun y => Real.rpow_nonneg (norm_nonneg _) _) hm.aestronglyMeasurable,
    ← lintegral_indicator measurableSet_ball, key, ENNReal.toReal_ofReal (div_nonneg (circInt_one_pos hq).le hq0.le)]

end InverseConstants
