module

public import InverseConstants.StretchSmall

@[expose] public section

/-!
# The second difference of the chord integral under a stretch

Uniformly over the bodies between two fixed disks and over the exponents in `(1, 3]`, the chord integral of a body is at most the mean of
the chord integrals of its two stretched images plus a multiple of `(q - 1) (3 - q) t²`.
-/

open Set Filter Topology MeasureTheory
open scoped ENNReal Pointwise

namespace InverseConstants

variable {K : Set Plane} {q r R t : ℝ}

lemma cov_eq_zero (hR : ∀ x ∈ K, ‖x‖ ≤ R) {d : Plane} (hd : 2 * R < ‖d‖) : covR K d = 0 := by
  have : cov K d = 0 := by
    rw [cov, ← lintegral_zero (μ := (volume : Measure Plane))]
    refine lintegral_congr fun x => ?_
    by_cases h1 : x ∈ K <;> by_cases h2 : x + d ∈ K
    · have h3 := norm_sub_le (x + d) x
      rw [add_sub_cancel_left] at h3
      linarith [hR _ h1, hR _ h2]
    · rw [indicator_of_notMem h2, mul_zero]
    · rw [indicator_of_notMem h1, zero_mul]
    · rw [indicator_of_notMem h1, zero_mul]
  rw [covR, this, ENNReal.toReal_zero]

/-- The second difference of the weight. -/
noncomputable def weightDiff (q t : ℝ) (d : Plane) : ℝ := ‖stretch t d‖ ^ (q - 3) + ‖stretch (-t) d‖ ^ (q - 3) - 2 * ‖d‖ ^ (q - 3)

lemma abs_weightDiff_le (hq1 : 1 ≤ q) (hq : q ≤ 3) (ht : |t| ≤ 1 / 2) {d : Plane} (hd : d ≠ 0) :
    |weightDiff q t d| ≤ 8 * t ^ 2 * ‖d‖ ^ (q - 3) := by
  have h0 : 0 ≤ ‖d‖ ^ (q - 3) := Real.rpow_nonneg (norm_nonneg _) _
  have hc := cosh_sub_one_le ht
  have hc1 := Real.one_le_cosh (2 * t)
  have h1 := weight_stretch_ge hq hd t
  have h2 := weight_stretch_le hq1 hq hd t
  have h3 : ‖d‖ ^ (q - 3) * (Real.cosh (2 * t) - 1) ≤ ‖d‖ ^ (q - 3) * (4 * t ^ 2) := mul_le_mul_of_nonneg_left hc h0
  have h4 : 0 ≤ ‖d‖ ^ (q - 3) * (Real.cosh (2 * t) - 1) := mul_nonneg h0 (by linarith)
  rw [weightDiff, abs_le]
  constructor
  · nlinarith
  · nlinarith

lemma integrableOn_weightDiff (hq : 1 < q) (t : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    IntegrableOn (weightDiff q t) (Metric.closedBall 0 ρ) :=
  ((integrableOn_weight hq t hρ).add (integrableOn_weight hq (-t) hρ)).sub ((integrableOn_norm hq hρ).const_mul 2)

lemma setIntegral_weightDiff_ge (hq : 1 < q) (hq3 : q ≤ 3) (ht : |t| ≤ 1 / 2) :
    -(64 * Real.pi * t ^ 2) ≤ ∫ d in Metric.closedBall (0 : Plane) 1, weightDiff q t d := by
  have h1 := setIntegral_weight_ge hq hq3 ht
  have h2 := setIntegral_weight_ge hq hq3 (t := -t) (by rwa [abs_neg])
  have i1 := integrableOn_weight hq t one_pos
  have i2 := integrableOn_weight hq (-t) one_pos
  have i0 := (integrableOn_norm hq one_pos).const_mul 2
  have e : ∫ d in Metric.closedBall (0 : Plane) 1, weightDiff q t d =
      (∫ d in Metric.closedBall (0 : Plane) 1, ‖stretch t d‖ ^ (q - 3)) +
        (∫ d in Metric.closedBall (0 : Plane) 1, ‖stretch (-t) d‖ ^ (q - 3)) -
          2 * ∫ d in Metric.closedBall (0 : Plane) 1, ‖d‖ ^ (q - 3) := by
    rw [← integral_const_mul, ← integral_add i1 i2]
    exact integral_sub (i1.add i2) i0
  rw [neg_sq] at h2
  rw [e]; linarith

lemma IsBody.integrable_weightDiff (hK : IsBody K) (hq : 1 < q) (t : ℝ) :
    Integrable (fun d => weightDiff q t d * covR K d) ∧
      chordInt q (stretched t K) + chordInt q (stretched (-t) K) - 2 * chordInt q K = q * (q - 1) / 2 * ∫ d, weightDiff q t d * covR K d := by
  obtain ⟨i1, e1⟩ := hK.integrable_weight hq t
  obtain ⟨i2, e2⟩ := hK.integrable_weight hq (-t)
  obtain ⟨i0, e0⟩ := hK.integrable_weight hq 0
  rw [stretched_zero] at e0
  simp only [stretch_zero, LinearMap.id_apply] at i0 e0
  have e : (fun d => weightDiff q t d * covR K d) =
      fun d => ‖stretch t d‖ ^ (q - 3) * covR K d + ‖stretch (-t) d‖ ^ (q - 3) * covR K d - 2 * (‖d‖ ^ (q - 3) * covR K d) := by
    funext d; rw [weightDiff]; ring
  rw [e]
  refine ⟨(i1.add i2).sub (i0.const_mul 2), ?_⟩
  have h := integral_sub (i1.add i2) (i0.const_mul 2)
  simp only [Pi.add_apply] at h
  rw [h, integral_add i1 i2, integral_const_mul, e1, e2, e0]; ring

/-- The bound for exponents in `(1, 2]`. -/
lemma IsBody.weightDiff_low (hK : IsBody K) (hr : 0 < r) (hb : Metric.closedBall 0 r ⊆ K) (hR : ∀ x ∈ K, ‖x‖ ≤ R)
    (hR1 : 1 ≤ 2 * R) (hq : 1 < q) (hq2 : q ≤ 2) (ht : |t| ≤ 1 / 2) :
    -((64 * Real.pi + 16 / r * (∫ d in Metric.closedBall (0 : Plane) 1, ‖d‖ ^ ((2 : ℝ) - 3)) +
      8 * (volume (Metric.closedBall (0 : Plane) (2 * R))).toReal) * (volume K).toReal * t ^ 2) ≤ ∫ d, weightDiff q t d * covR K d := by
  set V := (volume K).toReal with hV
  have hV0 : 0 < V := hK.area_pos
  set B := Metric.closedBall (0 : Plane) 1 with hB
  set D := Metric.closedBall (0 : Plane) (2 * R) with hD
  have hBm : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  have hDm : MeasurableSet D := Metric.isClosed_closedBall.measurableSet
  have hBD : B ⊆ D := Metric.closedBall_subset_closedBall hR1
  have key : ∀ᵐ d : Plane, V * B.indicator (weightDiff q t) d - (16 / r * V * t ^ 2 * B.indicator (fun d => ‖d‖ ^ ((2 : ℝ) - 3)) d +
      8 * V * t ^ 2 * D.indicator 1 d) ≤ weightDiff q t d * covR K d := by
    filter_upwards [ae_ne_zero] with d hd
    have h0 : 0 < ‖d‖ := norm_pos_iff.2 hd
    have hw : 0 < ‖d‖ ^ (q - 3) := Real.rpow_pos_of_pos h0 _
    have h1 := abs_le.1 (abs_weightDiff_le hq.le (by linarith) ht hd)
    have c0 := covR_nonneg K d
    have c1 := hK.covR_le d
    have ht2 := sq_nonneg t
    by_cases hdB : d ∈ B
    · have hd1 : ‖d‖ ≤ 1 := by simpa [hB] using hdB
      rw [indicator_of_mem hdB, indicator_of_mem hdB, indicator_of_mem (hBD hdB), Pi.one_apply]
      have h2 : V - covR K d ≤ 2 / r * V * ‖d‖ := by
        rcases le_total ‖d‖ r with h | h
        · have := hK.le_covR hr hb h; rw [← hV] at this; linarith
        · have : 1 ≤ ‖d‖ / r := (one_le_div hr).2 h
          have e : 2 / r * V * ‖d‖ = 2 * V * (‖d‖ / r) := by ring
          rw [e]; nlinarith
      have h3 : ‖d‖ * ‖d‖ ^ (q - 3) ≤ ‖d‖ ^ ((2 : ℝ) - 3) := by
        rw [show ‖d‖ * ‖d‖ ^ (q - 3) = ‖d‖ ^ (q - 2) by
          rw [show q - 2 = 1 + (q - 3) by ring, Real.rpow_add h0, Real.rpow_one]]
        exact Real.rpow_le_rpow_of_exponent_ge h0 hd1 (by linarith)
      have h4 : weightDiff q t d * (V - covR K d) ≤ 8 * t ^ 2 * ‖d‖ ^ (q - 3) * (2 / r * V * ‖d‖) :=
        (mul_le_mul_of_nonneg_right h1.2 (by linarith)).trans (mul_le_mul_of_nonneg_left h2 (by positivity))
      have h5 : 8 * t ^ 2 * ‖d‖ ^ (q - 3) * (2 / r * V * ‖d‖) ≤ 16 / r * V * t ^ 2 * ‖d‖ ^ ((2 : ℝ) - 3) := by
        have := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 16 / r * V * t ^ 2)
        calc _ = 16 / r * V * t ^ 2 * (‖d‖ * ‖d‖ ^ (q - 3)) := by ring
          _ ≤ _ := this
      have h6 : 0 ≤ 8 * V * t ^ 2 * 1 := by positivity
      nlinarith
    · have hd1 : 1 < ‖d‖ := by simpa [hB] using hdB
      rw [indicator_of_notMem hdB, indicator_of_notMem hdB]
      by_cases hdD : d ∈ D
      · rw [indicator_of_mem hdD, Pi.one_apply]
        have h2 : ‖d‖ ^ (q - 3) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hd1.le (by linarith)
        have h3 : -(8 * t ^ 2) ≤ weightDiff q t d := by nlinarith
        have h4 : -(8 * t ^ 2) * covR K d ≤ weightDiff q t d * covR K d := mul_le_mul_of_nonneg_right h3 c0
        have h5 : t ^ 2 * covR K d ≤ t ^ 2 * V := mul_le_mul_of_nonneg_left c1 ht2
        linarith
      · have : 2 * R < ‖d‖ := by simpa [hD] using hdD
        rw [indicator_of_notMem hdD, cov_eq_zero hR this]; simp
  have iw := (integrable_indicator_iff hBm).2 (integrableOn_weightDiff hq t one_pos)
  have i2 := (integrable_indicator_iff hBm).2 (integrableOn_norm (q := 2) one_lt_two one_pos)
  have i1 : Integrable (D.indicator (1 : Plane → ℝ)) :=
    (integrable_indicator_iff hDm).2 (integrableOn_const measure_closedBall_lt_top.ne)
  have hint := integral_mono_ae ((iw.const_mul V).sub ((i2.const_mul (16 / r * V * t ^ 2)).add (i1.const_mul (8 * V * t ^ 2))))
    (hK.integrable_weightDiff hq t).1 key
  have e1 := integral_sub (iw.const_mul V) ((i2.const_mul (16 / r * V * t ^ 2)).add (i1.const_mul (8 * V * t ^ 2)))
  have e2 := integral_add (i2.const_mul (16 / r * V * t ^ 2)) (i1.const_mul (8 * V * t ^ 2))
  simp only [Pi.add_apply] at e1
  have e3 : ∫ d, D.indicator (1 : Plane → ℝ) d = (volume D).toReal := by rw [integral_indicator_one hDm]; rfl
  have h7 := setIntegral_weightDiff_ge hq (by linarith) ht
  have hint' := hint
  simp only [Pi.sub_apply, Pi.add_apply] at hint'
  rw [e1, e2, integral_const_mul, integral_const_mul, integral_const_mul, integral_indicator hBm, integral_indicator hBm, e3] at hint'
  refine le_trans ?_ hint'
  have := mul_le_mul_of_nonneg_left h7 hV0.le
  linarith

/-- The second difference of the chord integral under a stretch. -/
theorem exists_stretch_second {r R : ℝ} (hr : 0 < r) (hR1 : 1 ≤ R) : ∃ C, 0 ≤ C ∧ ∀ (K : Set Plane) (q t : ℝ), IsBody K →
    Metric.closedBall 0 r ⊆ K → (∀ x ∈ K, ‖x‖ ≤ R) → 1 ≤ q → q ≤ 3 → |t| ≤ 1 / 2 →
      2 * chordInt q K - C * ((q - 1) * (3 - q)) * t ^ 2 ≤ chordInt q (stretched t K) + chordInt q (stretched (-t) K) := by
  set J := ∫ d in Metric.closedBall (0 : Plane) 1, ‖d‖ ^ ((2 : ℝ) - 3) with hJ
  have hJ0 : 0 ≤ J := integral_nonneg fun d => Real.rpow_nonneg (norm_nonneg _) _
  set V := (volume (Metric.closedBall (0 : Plane) R)).toReal with hV
  set D := (volume (Metric.closedBall (0 : Plane) (2 * R))).toReal with hD
  have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
  have hD0 : 0 ≤ D := ENNReal.toReal_nonneg
  set M := Real.pi * (2 * R) * (2 * R) ^ (3 : ℝ) with hM
  have hM0 : 0 ≤ M := by have := Real.pi_pos; positivity
  set C1 := (64 * Real.pi + 16 / r * J + 8 * D) * V with hC1
  have hC1' : 0 ≤ C1 := by have := Real.pi_pos; positivity
  refine ⟨C1 + 4 * M, by positivity, fun K q t hK hb hR hq1 hq3 ht => ?_⟩
  have ht2 := sq_nonneg t
  have hq3' : 0 ≤ 3 - q := by linarith
  rcases hq1.eq_or_lt with rfl | hq
  · have hv : ∀ t, volume (stretched t K) = volume K := fun t =>
      (measurePreserving_stretch (-t)).measure_preimage hK.measurableSet.nullMeasurableSet
    rw [hK.chordInt_one, (isBody_stretched hK t).chordInt_one, (isBody_stretched hK (-t)).chordInt_one, hv, hv]
    linarith
  rcases le_total q 2 with hq2 | hq2
  · have h1 := hK.weightDiff_low hr hb hR (by linarith) hq hq2 ht
    have h2 := (hK.integrable_weightDiff hq t).2
    have hKV : (volume K).toReal ≤ V :=
      ENNReal.toReal_mono measure_closedBall_lt_top.ne (measure_mono fun x hx => mem_closedBall_zero_iff.2 (hR x hx))
    have h3 : (64 * Real.pi + 16 / r * J + 8 * D) * (volume K).toReal * t ^ 2 ≤ C1 * t ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hKV (by have := Real.pi_pos; positivity)) ht2
    have hc : 0 ≤ q * (q - 1) / 2 := by have := sub_pos.2 hq; positivity
    have h4 := mul_le_mul_of_nonneg_left ((neg_le_neg h3).trans h1) hc
    have h5 : q * (q - 1) / 2 ≤ (q - 1) * (3 - q) := by nlinarith
    have h6 := mul_le_mul_of_nonneg_right h5 (mul_nonneg hC1' ht2)
    have h7 : 0 ≤ 4 * M * ((q - 1) * (3 - q)) * t ^ 2 := by have := sub_pos.2 hq; positivity
    nlinarith
  · have h1 := hK.chordInt_stretched_ge hq hq3 t
    have h2 : chordInt q K ≤ M := (chordInt_le hK.measurableSet (by linarith) (by linarith) hR).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith) hq3) (by have := Real.pi_pos; positivity))
    have h0 : 0 ≤ chordInt q K := integral_nonneg fun p => Real.rpow_nonneg (chord_nonneg _ _ _) _
    have hc1 := Real.one_le_cosh (2 * t)
    have h3 : (Real.cosh (2 * t) - 1) * chordInt q K ≤ 4 * t ^ 2 * M := mul_le_mul (cosh_sub_one_le ht) h2 h0 (by positivity)
    have h4 := mul_le_mul_of_nonneg_left h3 hq3'
    have h5 : (3 - q) * (4 * t ^ 2 * M) ≤ (q - 1) * ((3 - q) * (4 * t ^ 2 * M)) :=
      le_mul_of_one_le_left (by positivity) (by linarith)
    have h7 : 0 ≤ C1 * ((q - 1) * (3 - q)) * t ^ 2 := by have := sub_pos.2 hq; positivity
    nlinarith

end InverseConstants
