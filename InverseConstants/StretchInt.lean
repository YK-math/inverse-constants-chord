module

public import InverseConstants.StretchWeight
public import InverseConstants.Area

@[expose] public section

/-!
# The chord integral of a stretched body

The sum of the chord integrals of the two images of a body under `stretch t` and `stretch (-t)` is at least twice the chord integral of the
body, up to an error of the order `(q - 1) (3 - q) t²`.
-/

open Set Filter Topology MeasureTheory
open scoped ENNReal Pointwise

namespace InverseConstants

variable {K : Set Plane} {q r t : ℝ}

/-- The real-valued form of `cov`. -/
noncomputable def covR (K : Set Plane) (d : Plane) : ℝ := (cov K d).toReal

lemma covR_nonneg (K : Set Plane) (d : Plane) : 0 ≤ covR K d := ENNReal.toReal_nonneg

lemma IsBody.covR_le (hK : IsBody K) (d : Plane) : covR K d ≤ (volume K).toReal :=
  ENNReal.toReal_mono hK.volume_ne_top (cov_le hK.measurableSet d)

lemma IsBody.ofReal_covR (hK : IsBody K) (d : Plane) : ENNReal.ofReal (covR K d) = cov K d :=
  ENNReal.ofReal_toReal ((cov_le hK.measurableSet d).trans_lt hK.volume_ne_top.lt_top).ne

lemma IsBody.measurable_covR (hK : IsBody K) : Measurable (covR K) := (measurable_cov hK.measurableSet).ennreal_toReal

lemma IsBody.le_covR (hK : IsBody K) (hr : 0 < r) (hb : Metric.closedBall 0 r ⊆ K) {d : Plane} (hd : ‖d‖ ≤ r) :
    (1 - 2 / r * ‖d‖) * (volume K).toReal ≤ covR K d := by
  set s := ‖d‖ / r with hs
  have hs0 : 0 ≤ s := by positivity
  have hs1 : s ≤ 1 := (div_le_one hr).2 hd
  have h1 : (1 - s) • K ⊆ {x | x ∈ K ∧ x + d ∈ K} := by
    rintro _ ⟨x, hx, rfl⟩
    have h0 : (0 : Plane) ∈ K := interior_subset hK.zero_mem_interior
    have key : ∀ y, ‖y‖ ≤ ‖d‖ → (1 - s) • x + y ∈ K := fun y hy => by
      rcases eq_or_lt_of_le hs0 with h | h
      · have : ‖d‖ = 0 := by
          have := h.symm
          rw [hs, div_eq_zero_iff] at this
          exact this.resolve_right hr.ne'
        rw [this] at hy
        rw [norm_le_zero_iff.1 hy, ← h]; simpa using hx
      · have hy' : s⁻¹ • y ∈ K := hb (by
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity), hs]
          have : 0 < ‖d‖ := by
            by_contra hc
            have : ‖d‖ = 0 := le_antisymm (not_lt.1 hc) (norm_nonneg _)
            rw [hs, this, zero_div] at h; exact lt_irrefl _ h
          rw [inv_div, div_mul_eq_mul_div, div_le_iff₀ this]
          exact mul_le_mul_of_nonneg_left hy hr.le)
        have := hK.convex hx hy' (sub_nonneg.2 hs1) hs0 (by ring)
        rwa [smul_smul, mul_inv_cancel₀ h.ne', one_smul] at this
    exact ⟨by simpa using key 0 (by simp), key d le_rfl⟩
  have h2 : volume ((1 - s) • K) ≤ cov K d := by
    have hm : MeasurableSet {x | x ∈ K ∧ x + d ∈ K} := hK.measurableSet.inter (measurable_add_const d hK.measurableSet)
    refine (measure_mono h1).trans ?_
    rw [← lintegral_indicator_one hm, cov]
    refine lintegral_mono fun x => ?_
    by_cases h : x ∈ {x | x ∈ K ∧ x + d ∈ K}
    · rw [indicator_of_mem h, indicator_of_mem h.1, indicator_of_mem h.2]; simp
    · rw [indicator_of_notMem h]; exact zero_le
  have h3 := ENNReal.toReal_mono ((cov_le hK.measurableSet d).trans_lt hK.volume_ne_top.lt_top).ne h2
  rw [Measure.addHaar_smul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _), finrank_euclideanSpace_fin,
    abs_of_nonneg (sq_nonneg _)] at h3
  refine le_trans (mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg) h3
  have : 2 / r * ‖d‖ = 2 * s := by rw [hs]; ring
  rw [this]; nlinarith

/-- The weight times the covariogram. -/
lemma IsBody.integrable_weight (hK : IsBody K) (hq : 1 < q) (t : ℝ) :
    Integrable (fun d => ‖stretch t d‖ ^ (q - 3) * covR K d) ∧
      chordInt q (stretched t K) = q * (q - 1) / 2 * ∫ d, ‖stretch t d‖ ^ (q - 3) * covR K d := by
  have hc : 0 < q * (q - 1) / 2 := by have := sub_pos.2 hq; positivity
  have h := hK.ofReal_chordInt_stretched hq t
  have e : ∀ d, ENNReal.ofReal (‖stretch t d‖ ^ (q - 3)) * cov K d = ENNReal.ofReal (‖stretch t d‖ ^ (q - 3) * covR K d) := fun d => by
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) _), hK.ofReal_covR]
  simp only [e] at h
  have hm : Measurable fun d => ‖stretch t d‖ ^ (q - 3) * covR K d :=
    (((continuous_stretch t).measurable.norm).pow_const _).mul hK.measurable_covR
  have h0 : ∀ d, 0 ≤ ‖stretch t d‖ ^ (q - 3) * covR K d := fun d => mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (covR_nonneg _ _)
  have hf : ∫⁻ d, ENNReal.ofReal (‖stretch t d‖ ^ (q - 3) * covR K d) ≠ ⊤ := fun hT => by
    rw [hT, ENNReal.mul_top (ENNReal.ofReal_pos.2 hc).ne'] at h
    exact ENNReal.ofReal_ne_top h
  have hi : Integrable (fun d => ‖stretch t d‖ ^ (q - 3) * covR K d) :=
    ⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (ae_of_all _ h0)).2 hf.lt_top⟩
  refine ⟨hi, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ h0), ← ENNReal.ofReal_mul hc.le] at h
  refine (ENNReal.ofReal_eq_ofReal_iff ?_ (mul_nonneg hc.le (integral_nonneg h0))).1 h
  exact integral_nonneg fun p => Real.rpow_nonneg (chord_nonneg _ _ _) _

lemma stretch_zero : stretch 0 = LinearMap.id := by
  ext x i; fin_cases i <;> simp

lemma stretched_zero (K : Set Plane) : stretched 0 K = K := by
  rw [stretched, neg_zero, stretch_zero]; rfl

lemma ae_ne_zero : ∀ᵐ d : Plane, d ≠ 0 := compl_mem_ae_iff.2 (measure_singleton (0 : Plane))

/-- The second difference of the chord integral, relative form. -/
lemma IsBody.chordInt_stretched_ge (hK : IsBody K) (hq : 1 < q) (hq3 : q ≤ 3) (t : ℝ) :
    2 * (1 - (3 - q) / 2 * (Real.cosh (2 * t) - 1)) * chordInt q K ≤
      chordInt q (stretched t K) + chordInt q (stretched (-t) K) := by
  have hc : 0 < q * (q - 1) / 2 := by have := sub_pos.2 hq; positivity
  obtain ⟨i1, e1⟩ := hK.integrable_weight hq t
  obtain ⟨i2, e2⟩ := hK.integrable_weight hq (-t)
  obtain ⟨i0, e0⟩ := hK.integrable_weight hq 0
  rw [stretched_zero] at e0
  rw [e1, e2, e0, ← mul_add, ← integral_add i1 i2, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ hc.le
  rw [← integral_const_mul]
  refine integral_mono_ae (i0.const_mul _) (i1.add i2) ?_
  filter_upwards [ae_ne_zero] with d hd
  have := mul_le_mul_of_nonneg_right (weight_stretch_ge hq3 hd t) (covR_nonneg K d)
  simp only [stretch_zero, LinearMap.id_apply]
  linarith

end InverseConstants
