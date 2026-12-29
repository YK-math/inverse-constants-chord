module

public import InverseConstants.FarEnd
public import InverseConstants.DiskPotential

@[expose] public section

/-!
# The average of the powers of the chords through a boundary point
-/

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace InverseConstants

variable {K : Set Plane} {e q : ℝ}

/-- Powers with an exponent between `-1` and `1` of numbers close to one. -/
lemma rpow_ge_of_near {t p ξ : ℝ} (hp : p ∈ Icc (-1 : ℝ) 1) (hξ : 0 ≤ ξ) (hξ1 : ξ < 1) (h1 : 1 - ξ ≤ t) (h2 : t ≤ 1 + ξ) :
    1 - ξ ≤ t ^ p := by
  have ht : 0 < t := by linarith
  rcases le_total t 1 with h | h
  · rcases le_total 0 p with hp0 | hp0
    · refine h1.trans ?_
      nth_rw 1 [← Real.rpow_one t]
      exact Real.rpow_le_rpow_of_exponent_ge ht h hp.2
    · have := Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht h hp0
      linarith
  · rcases le_total 0 p with hp0 | hp0
    · have := Real.one_le_rpow h hp0
      linarith
    · have h3 : t ^ (-1 : ℝ) ≤ t ^ p := Real.rpow_le_rpow_of_exponent_le h hp.1
      refine le_trans ?_ h3
      rw [Real.rpow_neg_one, le_inv_comm₀ (by linarith) ht]
      refine h2.trans ?_
      rw [← one_div, le_div_iff₀ (by linarith)]
      nlinarith

lemma rpow_le_of_near {t p ξ : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (hξ : 0 ≤ ξ) (h0 : 0 ≤ t) (h2 : t ≤ 1 + ξ) :
    t ^ p ≤ 1 + ξ := by
  refine (Real.rpow_le_rpow h0 h2 hp.1).trans ?_
  nth_rw 2 [← Real.rpow_one (1 + ξ)]
  exact Real.rpow_le_rpow_of_exponent_le (by linarith) hp.2

lemma measurable_sin_rpow (r : ℝ) : Measurable fun θ : ℝ => (2 * |Real.sin θ|) ^ r := by fun_prop

/-- The integral of the powers of the chords of the unit disk through a boundary point. -/
lemma lintegral_sin_rpow (hq : 1 ≤ q) (φ : ℝ) :
    ∫⁻ θ in Ioc 0 Real.pi, ENNReal.ofReal ((2 * |Real.sin (θ - φ)|) ^ (q - 1)) = ENNReal.ofReal (circInt q 1) := by
  have hper : Function.Periodic (fun θ => ENNReal.ofReal ((2 * |Real.sin θ|) ^ (q - 1))) Real.pi := fun θ => by
    simp only [Real.sin_add_pi, abs_neg]
  have h := lintegral_shift (fun θ => ENNReal.ofReal ((2 * |Real.sin θ|) ^ (q - 1))) 0 Real.pi (-φ)
  simp only [← sub_eq_add_neg, zero_sub] at h
  rw [h, show Real.pi - φ = -φ + Real.pi by ring, lintegral_periodic Real.pi_pos hper _ 0, zero_add, circInt_one_eq,
    intervalIntegral.integral_of_le Real.pi_pos.le, ofReal_integral_eq_lintegral_ofReal]
  · refine setLIntegral_congr_fun measurableSet_Ioc fun θ hθ => ?_
    simp only [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1.le hθ.2)]
  · have : Continuous fun θ => (2 * Real.sin θ) ^ (q - 1) :=
      (continuous_const.mul Real.continuous_sin).rpow_const fun _ => Or.inr (by linarith)
    exact (this.continuousOn.integrableOn_Icc (a := 0) (b := Real.pi)).mono_set Ioc_subset_Icc_self
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
    exact Real.rpow_nonneg (mul_nonneg two_pos.le (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1.le hθ.2)) _

/-- The directions that are close to `φ`. -/
def nearDir (η φ : ℝ) : Set ℝ := {θ | |Real.sin (θ - φ)| < η}

lemma measurableSet_nearDir (η φ : ℝ) : MeasurableSet (nearDir η φ) :=
  measurableSet_lt (by fun_prop) measurable_const

lemma volume_nearDir_le {η : ℝ} (φ : ℝ) : volume (nearDir η φ ∩ Ioc 0 Real.pi) ≤ ENNReal.ofReal (Real.pi * η) := by
  have hp := Real.pi_pos
  have hper : Function.Periodic ((nearDir η 0).indicator (1 : ℝ → ℝ≥0∞)) Real.pi := fun θ => by
    have : θ + Real.pi ∈ nearDir η 0 ↔ θ ∈ nearDir η 0 := by
      simp only [nearDir, mem_ofPred_eq, sub_zero, Real.sin_add_pi, abs_neg]
    by_cases h : θ ∈ nearDir η 0
    · rw [indicator_of_mem h, indicator_of_mem (this.2 h)]; rfl
    · rw [indicator_of_notMem h, indicator_of_notMem (mt this.1 h)]
  have e : volume (nearDir η φ ∩ Ioc 0 Real.pi) = ∫⁻ θ in Ioc 0 Real.pi, (nearDir η 0).indicator (1 : ℝ → ℝ≥0∞) (θ + -φ) := by
    rw [← Measure.restrict_apply (measurableSet_nearDir η φ), ← lintegral_indicator_one (measurableSet_nearDir η φ)]
    refine lintegral_congr fun θ => ?_
    by_cases h : θ ∈ nearDir η φ
    · rw [indicator_of_mem h, indicator_of_mem (by simpa [nearDir, sub_eq_add_neg] using h)]; rfl
    · rw [indicator_of_notMem h, indicator_of_notMem (by simpa [nearDir, sub_eq_add_neg] using h)]
  rw [e, lintegral_shift, show Real.pi + -φ = 0 + -φ + Real.pi by ring, lintegral_periodic hp hper _ (-(Real.pi / 2)),
    lintegral_indicator_one (measurableSet_nearDir η 0), Measure.restrict_apply (measurableSet_nearDir η 0)]
  have sub : nearDir η 0 ∩ Ioc (-(Real.pi / 2)) (-(Real.pi / 2) + Real.pi) ⊆ Icc (-(Real.pi / 2 * η)) (Real.pi / 2 * η) := by
    rintro θ ⟨h1, h2, h3⟩
    have h1 : |Real.sin (θ - 0)| < η := h1
    rw [sub_zero] at h1
    have h4 := Real.mul_abs_le_abs_sin (x := θ) (abs_le.2 ⟨by linarith, by linarith⟩)
    have h5 : |θ| ≤ Real.pi / 2 * η := by
      have h6 : 2 / Real.pi * |θ| ≤ η := h4.trans h1.le
      have := mul_le_mul_of_nonneg_left h6 (half_pos hp).le
      rwa [← mul_assoc, show Real.pi / 2 * (2 / Real.pi) = 1 by field_simp, one_mul] at this
    exact abs_le.1 h5
  refine (measure_mono sub).trans ?_
  rw [Real.volume_Icc]; exact ENNReal.ofReal_le_ofReal (by linarith)

lemma two_le_circInt (hq : 1 ≤ q) : 2 ≤ circInt q 1 := by
  have hp := Real.pi_gt_three
  rw [circInt_one_eq]
  have cont : Continuous fun θ => (2 * Real.sin θ) ^ (q - 1) :=
    (continuous_const.mul Real.continuous_sin).rpow_const fun _ => Or.inr (by linarith)
  have h1 : ∫ θ in (Real.pi / 6)..(Real.pi - Real.pi / 6), (1 : ℝ) ≤
      ∫ θ in (Real.pi / 6)..(Real.pi - Real.pi / 6), (2 * Real.sin θ) ^ (q - 1) := by
    refine intervalIntegral.integral_mono_on (by linarith) (by simp) (cont.intervalIntegrable _ _) fun θ hθ => ?_
    refine Real.one_le_rpow ?_ (by linarith)
    have : 1 / 2 ≤ Real.sin θ := by
      rw [← Real.sin_pi_div_six]
      rcases le_total θ (Real.pi / 2) with h | h
      · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) h hθ.1
      · rw [← Real.sin_pi_sub θ]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith [hθ.2])
    linarith
  have h2 : ∫ θ in (Real.pi / 6)..(Real.pi - Real.pi / 6), (2 * Real.sin θ) ^ (q - 1) ≤
      ∫ θ in (0 : ℝ)..Real.pi, (2 * Real.sin θ) ^ (q - 1) := by
    refine intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith) ?_ (cont.intervalIntegrable _ _)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
    exact Real.rpow_nonneg (mul_nonneg two_pos.le (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1.le hθ.2)) _
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at h1
  linarith

/-- The quotient of a chord and the chord of the unit disk. -/
lemma chord_ratio {η S ℓ : ℝ} (hη : 0 < η) (hS : η ≤ S) (hl : 0 ≤ ℓ) (he : 0 ≤ e) (h1 : S ^ 2 - e ≤ (ℓ / 2) ^ 2) :
    1 - e / η ^ 2 ≤ ℓ / (2 * S) ∧ ((ℓ / 2) ^ 2 ≤ S ^ 2 + e → ℓ / (2 * S) ≤ 1 + e / η ^ 2) := by
  have hS0 : 0 < S := hη.trans_le hS
  have hS2 : η ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ hη.le hS 2
  have hr : 0 ≤ ℓ / (2 * S) := by positivity
  have e1 : (ℓ / 2) ^ 2 = (ℓ / (2 * S)) ^ 2 * S ^ 2 := by field_simp
  have h3 : e ≤ e / η ^ 2 * S ^ 2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; exact mul_le_mul_of_nonneg_left hS2 he
  have hξ : 0 ≤ e / η ^ 2 := by positivity
  generalize ℓ / (2 * S) = r at *
  generalize e / η ^ 2 = ξ at *
  have pS : 0 < S ^ 2 := by positivity
  constructor
  · by_contra! h
    rw [e1] at h1
    have h4 : r ^ 2 < 1 - ξ := by nlinarith
    nlinarith [mul_lt_mul_of_pos_right h4 pS]
  · intro h5
    by_contra! h
    rw [e1] at h5
    have h4 : 1 + ξ < r ^ 2 := by nlinarith
    nlinarith [mul_lt_mul_of_pos_right h4 pS]

lemma sq_rpow_half {t p : ℝ} (ht : 0 ≤ t) : t ^ p = (t ^ (p / 2)) ^ 2 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ht]; congr 1; push_cast; ring

lemma lintegral_near {η : ℝ} (hη : 0 < η) (hq : 1 ≤ q) (φ : ℝ) :
    ∫⁻ θ in Ioc 0 Real.pi, (nearDir η φ).indicator 1 θ ≤ ENNReal.ofReal (2 * η * circInt q 1) := by
  rw [lintegral_indicator_one (measurableSet_nearDir η φ), Measure.restrict_apply (measurableSet_nearDir η φ)]
  refine (volume_nearDir_le φ).trans (ENNReal.ofReal_le_ofReal ?_)
  nlinarith [two_le_circInt hq, Real.pi_le_four]

/-- Lower bound for the average, for a set that contains a disk of radius close to one. -/
lemma le_lintegral_chord {η r R ρ φ : ℝ} (hq : 1 ≤ q) (hq3 : q ≤ 3) (hη : 0 < η) (hη2 : η ≤ 1 / 3) (he : 0 ≤ e) (he2 : e < η ^ 2) (hr : 0 ≤ r)
    (hR : ∀ x ∈ K, ‖x‖ ≤ R) (hK : Metric.closedBall 0 r ⊆ K)
    (h : ρ ^ 2 - r ^ 2 ≤ e) (hρ : 1 ≤ ρ ^ 2 ∨ ρ ^ 2 ≤ 1 ∧ 1 - r ^ 2 ≤ e) :
    ENNReal.ofReal ((1 - 2 * (e / η ^ 2) - 2 * η) * circInt q 1) ≤
      ∫⁻ θ in Ioc 0 Real.pi, ENNReal.ofReal (chord K θ (inner ℝ (unitVec θ) (ρ • unitVec φ)) ^ (q - 1)) := by
  set ξ := e / η ^ 2 with hξ
  have ξ0 : 0 ≤ ξ := by positivity
  have ξ1 : ξ < 1 := by rw [hξ, div_lt_one (by positivity)]; exact he2
  have I2 := two_le_circInt hq
  set ℓ : ℝ → ℝ := fun θ => chord K θ (inner ℝ (unitVec θ) (ρ • unitVec φ)) with hℓ
  rcases le_or_gt (1 - 2 * ξ - 2 * η) 0 with h0 | h0
  · rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg h0 (by linarith))]; exact zero_le
  have pt : ∀ θ, ENNReal.ofReal (1 - 2 * ξ) * ENNReal.ofReal ((2 * |Real.sin (θ - φ)|) ^ (q - 1)) ≤
      ENNReal.ofReal (ℓ θ ^ (q - 1)) + (nearDir η φ).indicator 1 θ := fun θ => by
    have l0 : 0 ≤ ℓ θ := chord_nonneg _ _ _
    have S0 : 0 ≤ 2 * |Real.sin (θ - φ)| := by positivity
    rw [← ENNReal.ofReal_mul (by linarith)]
    by_cases hS : θ ∈ nearDir η φ
    · rw [indicator_of_mem hS]
      refine le_add_left ?_
      rw [Pi.one_apply, ENNReal.ofReal_le_one]
      have hS : |Real.sin (θ - φ)| < η := hS
      have := Real.rpow_le_one S0 (by linarith : 2 * |Real.sin (θ - φ)| ≤ 1) (by linarith : 0 ≤ q - 1)
      nlinarith [Real.rpow_nonneg S0 (q - 1)]
    · rw [indicator_of_notMem hS, add_zero]
      refine ENNReal.ofReal_le_ofReal ?_
      have hS : η ≤ |Real.sin (θ - φ)| := not_lt.1 hS
      have pS : 0 < 2 * |Real.sin (θ - φ)| := by linarith
      have h1 := le_chord_sq (θ := θ) (φ := φ) hr hR hK h hρ
      rw [← sq_abs (Real.sin _)] at h1
      have h2 := (chord_ratio hη hS l0 he h1).1
      have h3 : (1 - ξ) ^ 2 ≤ (ℓ θ / (2 * |Real.sin (θ - φ)|)) ^ (q - 1) := by
        rw [sq_rpow_half (by positivity)]
        refine pow_le_pow_left₀ (by linarith) ?_ 2
        rcases le_total (ℓ θ / (2 * |Real.sin (θ - φ)|)) 1 with h4 | h4
        · exact rpow_ge_of_near ⟨by linarith, by linarith⟩ ξ0 ξ1 h2 (by linarith)
        · have := Real.one_le_rpow h4 (by linarith : 0 ≤ (q - 1) / 2); linarith
      rw [Real.div_rpow l0 S0, le_div_iff₀ (Real.rpow_pos_of_pos pS _)] at h3
      refine le_trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg S0 _)) h3
      nlinarith
  have key := lintegral_mono (μ := volume.restrict (Ioc 0 Real.pi)) pt
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_sin_rpow hq,
    lintegral_add_right _ (measurable_one.indicator (measurableSet_nearDir η φ)), ← ENNReal.ofReal_mul (by linarith)] at key
  have key := key.trans (add_le_add le_rfl (lintegral_near hη hq φ))
  rw [show (1 - 2 * ξ) * circInt q 1 = (1 - 2 * ξ - 2 * η) * circInt q 1 + 2 * η * circInt q 1 by ring,
    ENNReal.ofReal_add (by nlinarith) (by nlinarith)] at key
  exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 key

/-- Upper bound for the average, for a set in the unit disk. -/
lemma lintegral_chord_le {η r ρ φ : ℝ} (hq : 1 ≤ q) (hq3 : q ≤ 3) (hη : 0 < η) (hη2 : η ≤ 1 / 3) (he : 0 ≤ e) (he2 : e < η ^ 2) (hr : 0 ≤ r)
    (hK : K ⊆ Metric.closedBall 0 1) (hlow : Metric.closedBall 0 r ⊆ K) (hr1 : 1 - r ^ 2 ≤ e) (h : 1 - ρ ^ 2 ≤ e) (hρ : ρ ^ 2 ≤ 1) :
    ∫⁻ θ in Ioc 0 Real.pi, ENNReal.ofReal (chord K θ (inner ℝ (unitVec θ) (ρ • unitVec φ)) ^ (q - 1)) ≤
      ENNReal.ofReal ((1 + 3 * (e / η ^ 2) + 2 * η) * circInt q 1) := by
  set ξ := e / η ^ 2 with hξ
  have ξ0 : 0 ≤ ξ := by positivity
  have ξ1 : ξ < 1 := by rw [hξ, div_lt_one (by positivity)]; exact he2
  have I2 := two_le_circInt hq
  set ℓ : ℝ → ℝ := fun θ => chord K θ (inner ℝ (unitVec θ) (ρ • unitVec φ)) with hℓ
  have pt : ∀ θ, ENNReal.ofReal (ℓ θ ^ (q - 1)) ≤
      ENNReal.ofReal (1 + 3 * ξ) * ENNReal.ofReal ((2 * |Real.sin (θ - φ)|) ^ (q - 1)) + (nearDir η φ).indicator 1 θ := fun θ => by
    have l0 : 0 ≤ ℓ θ := chord_nonneg _ _ _
    have S0 : 0 ≤ 2 * |Real.sin (θ - φ)| := by positivity
    have h5 := chord_sq_le (θ := θ) (φ := φ) hK h hρ
    rw [← sq_abs (Real.sin _)] at h5
    rw [← ENNReal.ofReal_mul (by linarith)]
    by_cases hS : θ ∈ nearDir η φ
    · rw [indicator_of_mem hS]
      refine le_add_left ?_
      rw [Pi.one_apply, ENNReal.ofReal_le_one]
      have hS : |Real.sin (θ - φ)| < η := hS
      refine Real.rpow_le_one l0 ?_ (by linarith : 0 ≤ q - 1)
      change (ℓ θ / 2) ^ 2 ≤ _ at h5
      nlinarith [abs_nonneg (Real.sin (θ - φ))]
    · rw [indicator_of_notMem hS, add_zero]
      refine ENNReal.ofReal_le_ofReal ?_
      have hS : η ≤ |Real.sin (θ - φ)| := not_lt.1 hS
      have pS : 0 < 2 * |Real.sin (θ - φ)| := by linarith
      have h1 := le_chord_sq (θ := θ) (φ := φ) hr (fun x hx => mem_closedBall_zero_iff.1 (hK hx)) hlow (by linarith) (Or.inr ⟨hρ, hr1⟩)
      rw [← sq_abs (Real.sin _)] at h1
      have h2 := (chord_ratio hη hS l0 he h1).2 h5
      have h3 : (ℓ θ / (2 * |Real.sin (θ - φ)|)) ^ (q - 1) ≤ (1 + ξ) ^ 2 := by
        rw [sq_rpow_half (by positivity)]
        exact pow_le_pow_left₀ (Real.rpow_nonneg (by positivity) _)
          (rpow_le_of_near ⟨by linarith, by linarith⟩ ξ0 (by positivity) h2) 2
      rw [Real.div_rpow l0 S0, div_le_iff₀ (Real.rpow_pos_of_pos pS _)] at h3
      refine h3.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg S0 _))
      nlinarith
  refine (lintegral_mono pt).trans ?_
  rw [lintegral_add_right _ (measurable_one.indicator (measurableSet_nearDir η φ)),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_sin_rpow hq, ← ENNReal.ofReal_mul (by linarith)]
  refine (add_le_add le_rfl (lintegral_near hη hq φ)).trans ?_
  rw [← ENNReal.ofReal_add (by nlinarith) (by nlinarith)]
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

end InverseConstants
