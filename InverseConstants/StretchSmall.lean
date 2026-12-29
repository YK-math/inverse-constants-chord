module

public import InverseConstants.StretchInt

@[expose] public section

/-!
# The chord integral of a stretched body for exponents near one
-/

open Set Filter Topology MeasureTheory
open scoped ENNReal Pointwise

namespace InverseConstants

variable {K : Set Plane} {q r t : ℝ}

lemma isBody_closedBall' {ρ : ℝ} (hρ : 0 < ρ) : IsBody (Metric.closedBall (0 : Plane) ρ) where
  compact := isCompact_closedBall _ _
  convex := convex_closedBall _ _
  symm := by intro x hx; simpa using hx
  interior_nonempty := ⟨0, mem_interior_iff_mem_nhds.2 (Metric.closedBall_mem_nhds _ hρ)⟩

lemma integrableOn_weight (hq : 1 < q) (t : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    IntegrableOn (fun d : Plane => ‖stretch t d‖ ^ (q - 3)) (Metric.closedBall 0 ρ) := by
  have hB := isBody_closedBall' (ρ := 4 * ρ) (by positivity)
  have hV := hB.area_pos
  set V := (volume (Metric.closedBall (0 : Plane) (4 * ρ))).toReal
  have h := ((hB.integrable_weight hq t).1.const_mul (2 / V)).integrableOn (s := Metric.closedBall 0 ρ)
  refine h.mono' ((((continuous_stretch t).measurable.norm).pow_const _).aestronglyMeasurable) ?_
  refine (ae_restrict_iff' Metric.isClosed_closedBall.measurableSet).2 (ae_of_all _ fun d hd => ?_)
  rw [mem_closedBall_zero_iff] at hd
  have h1 := hB.le_covR (by positivity : 0 < 4 * ρ) le_rfl (d := d) (by linarith)
  have h2 : 2 / (4 * ρ) * ‖d‖ ≤ 1 / 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; linarith
  have h3 : V / 2 ≤ covR (Metric.closedBall 0 (4 * ρ)) d := by
    refine le_trans ?_ h1
    have := mul_le_mul_of_nonneg_right h2 hV.le
    change V / 2 ≤ (1 - 2 / (4 * ρ) * ‖d‖) * V
    linarith
  have h0 : 0 ≤ ‖stretch t d‖ ^ (q - 3) := Real.rpow_nonneg (norm_nonneg _) _
  rw [Real.norm_of_nonneg h0]
  have h4 : 1 ≤ 2 / V * covR (Metric.closedBall 0 (4 * ρ)) d := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hV]; linarith
  calc _ = ‖stretch t d‖ ^ (q - 3) * 1 := (mul_one _).symm
    _ ≤ ‖stretch t d‖ ^ (q - 3) * (2 / V * covR (Metric.closedBall 0 (4 * ρ)) d) := mul_le_mul_of_nonneg_left h4 h0
    _ = _ := by ring

lemma integrableOn_norm (hq : 1 < q) {ρ : ℝ} (hρ : 0 < ρ) :
    IntegrableOn (fun d : Plane => ‖d‖ ^ (q - 3)) (Metric.closedBall 0 ρ) := by
  simpa [stretch_zero] using integrableOn_weight hq 0 hρ

lemma exp_two_abs_sub_one_le (ht : |t| ≤ 1 / 2) : Real.exp (2 * |t|) - 1 ≤ 4 * |t| := by
  have h1 : |(2 * |t|)| ≤ 1 := by rw [abs_mul, abs_two, abs_abs]; linarith
  have h2 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le h1)).2
  nlinarith [abs_nonneg t]

/-- The integral of the weight over the unit disk decreases only to second order under a stretch. -/
lemma setIntegral_weight_ge (hq : 1 < q) (hq3 : q ≤ 3) (ht : |t| ≤ 1 / 2) :
    (∫ d in Metric.closedBall (0 : Plane) 1, ‖d‖ ^ (q - 3)) - 32 * Real.pi * t ^ 2 ≤
      ∫ d in Metric.closedBall (0 : Plane) 1, ‖stretch t d‖ ^ (q - 3) := by
  set B := Metric.closedBall (0 : Plane) 1 with hB
  have hBm : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  set A := stretched t B with hA
  have hAm : MeasurableSet A := (continuous_stretch (-t)).measurable hBm
  set e := Real.exp |t| with he
  have he1 : 1 ≤ e := Real.one_le_exp (abs_nonneg t)
  have he0 : 0 < e := by linarith
  have mA : ∀ d, d ∈ A ↔ ‖stretch (-t) d‖ ≤ 1 := fun d => by
    rw [hA, stretched, mem_preimage, hB, mem_closedBall_zero_iff]
  have hA1 : ∀ d ∈ A, ‖d‖ ≤ e := fun d hd => by
    have := norm_stretch_le t (stretch (-t) d)
    rw [stretch_stretch_neg] at this
    nlinarith [(mA d).1 hd]
  have hA2 : ∀ d, ‖d‖ ≤ e⁻¹ → d ∈ A := fun d hd => by
    have := norm_stretch_le (-t) d
    rw [abs_neg] at this
    exact (mA d).2 (this.trans ((mul_le_mul_of_nonneg_left hd he0.le).trans (mul_inv_cancel₀ he0.ne').le))
  have e1 : ∫ d in B, ‖stretch t d‖ ^ (q - 3) = ∫ d in A, ‖d‖ ^ (q - 3) := by
    have hpre : stretch t ⁻¹' A = B := by
      ext d; rw [hA, stretched, mem_preimage, mem_preimage, stretch_neg_stretch]
    have hmp := measurePreserving_stretch t
    have hme : MeasurableEmbedding (stretch t) := by
      refine MeasurableEquiv.measurableEmbedding (⟨⟨stretch t, stretch (-t), stretch_neg_stretch t, stretch_stretch_neg t⟩,
        (continuous_stretch t).measurable, (continuous_stretch (-t)).measurable⟩ : Plane ≃ᵐ Plane)
    rw [← hpre]
    exact hmp.setIntegral_preimage_emb hme (fun d => ‖d‖ ^ (q - 3)) A
  rw [e1]
  set D := Metric.closedBall (0 : Plane) e with hD
  set D' := Metric.closedBall (0 : Plane) e⁻¹ with hD'
  have hDm : MeasurableSet D := Metric.isClosed_closedBall.measurableSet
  have hDm' : MeasurableSet D' := Metric.isClosed_closedBall.measurableSet
  have hAD : A ⊆ D := fun d hd => mem_closedBall_zero_iff.2 (hA1 d hd)
  have hBD : B ⊆ D := Metric.closedBall_subset_closedBall he1
  have iw := integrableOn_norm hq he0
  have iwA := iw.mono_set hAD
  have iwB := iw.mono_set hBD
  have volD : volume D ≠ ⊤ := measure_closedBall_lt_top.ne
  have volA : volume A = volume B := by
    rw [hA, stretched]; exact (measurePreserving_stretch (-t)).measure_preimage hBm.nullMeasurableSet
  have vA : volume A ≠ ⊤ := measure_ne_top_of_subset hAD volD
  have vB : volume B ≠ ⊤ := measure_ne_top_of_subset hBD volD
  have vD' : volume D' ≠ ⊤ := measure_closedBall_lt_top.ne
  have key : ∀ᵐ d : Plane, -((e ^ 2 - 1) * (D.indicator 1 d - D'.indicator 1 d)) ≤
      A.indicator (fun d => ‖d‖ ^ (q - 3)) d - B.indicator (fun d => ‖d‖ ^ (q - 3)) d - (A.indicator 1 d - B.indicator 1 d) := by
    filter_upwards [ae_ne_zero] with d hd
    have h0 : 0 < ‖d‖ := norm_pos_iff.2 hd
    have he2 : 0 ≤ e ^ 2 - 1 := by nlinarith
    have hDD : 0 ≤ D.indicator (1 : Plane → ℝ) d - D'.indicator 1 d := by
      by_cases h : d ∈ D'
      · have : d ∈ D := Metric.closedBall_subset_closedBall ((inv_le_one_of_one_le₀ he1).trans he1) h
        rw [indicator_of_mem h, indicator_of_mem this]; simp
      · rw [indicator_of_notMem h, sub_zero]; exact indicator_nonneg (fun _ _ => zero_le_one) _
    by_cases hdA : d ∈ A <;> by_cases hdB : d ∈ B
    · simp only [indicator_of_mem hdA, indicator_of_mem hdB]; nlinarith
    · have h1 : 1 < ‖d‖ := by simpa [hB] using hdB
      have h2 : d ∉ D' := fun h => absurd ((mem_closedBall_zero_iff.1 h).trans (inv_le_one_of_one_le₀ he1)) (not_le.2 h1)
      simp only [indicator_of_mem hdA, indicator_of_notMem hdB, indicator_of_mem (hAD hdA), indicator_of_notMem h2, Pi.one_apply]
      have h3 : e⁻¹ ^ 2 ≤ ‖d‖ ^ (q - 3) := by
        calc e⁻¹ ^ 2 = e ^ (-2 : ℝ) := by rw [Real.rpow_neg he0.le, inv_pow]; norm_num
          _ ≤ e ^ (q - 3) := Real.rpow_le_rpow_of_exponent_le he1 (by linarith)
          _ ≤ _ := Real.rpow_le_rpow_of_nonpos h0 (hA1 d hdA) (by linarith)
      have h4 : 1 - e⁻¹ ^ 2 ≤ e ^ 2 - 1 := by
        have : e⁻¹ * e = 1 := inv_mul_cancel₀ he0.ne'
        nlinarith [sq_nonneg (e - e⁻¹)]
      linarith
    · have h1 : ‖d‖ ≤ 1 := by simpa [hB] using hdB
      have h2 : d ∉ D' := fun h => hdA (hA2 d (mem_closedBall_zero_iff.1 h))
      have h2' : e⁻¹ < ‖d‖ := by simpa [hD'] using h2
      simp only [indicator_of_notMem hdA, indicator_of_mem hdB, indicator_of_mem (hBD hdB), indicator_of_notMem h2, Pi.one_apply]
      have h3 : ‖d‖ ^ (q - 3) ≤ e ^ 2 := by
        calc ‖d‖ ^ (q - 3) ≤ (e⁻¹) ^ (q - 3) := Real.rpow_le_rpow_of_nonpos (by positivity) h2'.le (by linarith)
          _ = e ^ (3 - q) := by rw [Real.inv_rpow he0.le, ← Real.rpow_neg he0.le]; congr 1; ring
          _ ≤ e ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le he1 (by linarith)
          _ = e ^ 2 := by norm_num
      linarith
    · simp only [indicator_of_notMem hdA, indicator_of_notMem hdB]; nlinarith
  have i1 : ∀ {S : Set Plane}, MeasurableSet S → volume S ≠ ⊤ → Integrable (S.indicator (1 : Plane → ℝ)) := fun hS hv =>
    (integrable_indicator_iff hS).2 (integrableOn_const hv)
  have v1 : ∀ {S : Set Plane}, MeasurableSet S → ∫ d, S.indicator (1 : Plane → ℝ) d = (volume S).toReal := fun hS => by
    rw [integral_indicator_one hS]; rfl
  have iA := (integrable_indicator_iff hAm).2 iwA
  have iB := (integrable_indicator_iff hBm).2 iwB
  have hint : ∫ d, -((e ^ 2 - 1) * (D.indicator (1 : Plane → ℝ) d - D'.indicator 1 d)) ≤
      ∫ d, (A.indicator (fun d : Plane => ‖d‖ ^ (q - 3)) d - B.indicator (fun d => ‖d‖ ^ (q - 3)) d -
        (A.indicator (1 : Plane → ℝ) d - B.indicator 1 d)) :=
    integral_mono_ae (((i1 hDm volD).sub (i1 hDm' vD')).const_mul (e ^ 2 - 1)).neg
      ((iA.sub iB).sub ((i1 hAm vA).sub (i1 hBm vB))) key
  have j1 : ∫ d, (D.indicator (1 : Plane → ℝ) d - D'.indicator 1 d) = (volume D).toReal - (volume D').toReal := by
    rw [integral_sub (i1 hDm volD) (i1 hDm' vD'), v1 hDm, v1 hDm']
  have j2 : ∫ d, (A.indicator (1 : Plane → ℝ) d - B.indicator 1 d) = 0 := by
    rw [integral_sub (i1 hAm vA) (i1 hBm vB), v1 hAm, v1 hBm, volA, sub_self]
  have j3 : ∫ d, (A.indicator (fun d : Plane => ‖d‖ ^ (q - 3)) d - B.indicator (fun d => ‖d‖ ^ (q - 3)) d) =
      (∫ d in A, ‖d‖ ^ (q - 3)) - ∫ d in B, ‖d‖ ^ (q - 3) := by
    rw [integral_sub iA iB, integral_indicator hAm, integral_indicator hBm]
  have j4 := integral_sub (iA.sub iB) ((i1 hAm vA).sub (i1 hBm vB))
  simp only [Pi.sub_apply] at j4
  rw [integral_neg, integral_const_mul, j1, j4, j2, j3, sub_zero] at hint
  have volb : ∀ {ρ : ℝ}, 0 ≤ ρ → (volume (Metric.closedBall (0 : Plane) ρ)).toReal = Real.pi * ρ ^ 2 := fun hρ => by
    rw [EuclideanSpace.volume_closedBall_fin_two, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hρ, ENNReal.toReal_ofReal Real.pi_pos.le, mul_comm]
  rw [volb he0.le, volb (inv_pos.2 he0).le] at hint
  have h5 : e ^ 2 - 1 ≤ 4 * |t| := by
    rw [he, ← Real.exp_natCast_mul]; push_cast; exact exp_two_abs_sub_one_le ht
  have h6 : e ^ 2 - e⁻¹ ^ 2 ≤ 8 * |t| := by
    have : e⁻¹ * e = 1 := inv_mul_cancel₀ he0.ne'
    nlinarith [sq_nonneg (e - e⁻¹)]
  have h7 : 0 ≤ e ^ 2 - e⁻¹ ^ 2 := by
    have := inv_le_one_of_one_le₀ he1
    have : 0 < e⁻¹ := inv_pos.2 he0
    nlinarith
  have h8 : (e ^ 2 - 1) * (e ^ 2 - e⁻¹ ^ 2) ≤ 32 * t ^ 2 := by
    rw [← sq_abs t]
    calc _ ≤ (4 * |t|) * (8 * |t|) := mul_le_mul h5 h6 h7 (by positivity)
      _ = _ := by ring
  have h9 : (e ^ 2 - 1) * (Real.pi * e ^ 2 - Real.pi * e⁻¹ ^ 2) ≤ 32 * Real.pi * t ^ 2 := by
    calc _ = Real.pi * ((e ^ 2 - 1) * (e ^ 2 - e⁻¹ ^ 2)) := by ring
      _ ≤ Real.pi * (32 * t ^ 2) := mul_le_mul_of_nonneg_left h8 Real.pi_pos.le
      _ = _ := by ring
  linarith

end InverseConstants
