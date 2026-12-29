module

public import InverseConstants.FirstVarInt

@[expose] public section

/-!
# The normalized cone chord measure and the first variation

`coneChord ν K` is the normalized cone chord measure of a planar body for a law `ν` of exponents: the image under the outer
normal of the measure on lines whose density is the average of `2 q ℓ ^ (q - 1) / ((q + 1) I_q(K))` times the speed
`h_K / |n · d|` of the end point. It is a probability measure and represents the first variation of `logChord ν`.
-/

open Set Filter Topology MeasureTheory
open scoped Pointwise ENNReal NNReal

namespace InverseConstants

variable {K L : Set Plane} {ν : Measure ℝ}

/-- The weight of a line. -/
noncomputable def lineWeight (ν : Measure ℝ) (K : Set Plane) (p : ℝ × ℝ) : ℝ :=
  ∫ q, 2 * q * chord K p.1 p.2 ^ (q - 1) / ((q + 1) * chordInt q K) ∂ν

/-- The normalized cone chord measure of the law `ν`. -/
noncomputable def coneChord (ν : Measure ℝ) (K : Set Plane) : Measure Dir :=
  ((volume.restrict (lines K)).withDensity fun p => ENNReal.ofReal (lineWeight ν K p * speed K p)).map (normal K)

lemma IsBody.kernel_bound (hK : IsBody K) : ∃ C, 0 ≤ C ∧ ∀ q ∈ Icc (1 : ℝ) 3, ∀ p : ℝ × ℝ,
    0 ≤ 2 * q * chord K p.1 p.2 ^ (q - 1) / ((q + 1) * chordInt q K) ∧
      2 * q * chord K p.1 p.2 ^ (q - 1) / ((q + 1) * chordInt q K) ≤ C := by
  obtain ⟨R, hR0, hR⟩ := hK.exists_norm_le
  obtain ⟨a, b, ha, hab⟩ := hK.chordInt_bounds
  refine ⟨6 * (2 * R + 1) ^ (2 : ℝ) / (2 * a), by positivity, fun q hq p => ?_⟩
  have h0 := chord_nonneg K p.1 p.2
  have h1 := chord_le hR0.le hR p.1 p.2
  have hI := (hab q hq).1
  have hq1 := hq.1
  have hq2 := hq.2
  have h2 : chord K p.1 p.2 ^ (q - 1) ≤ (2 * R + 1) ^ (2 : ℝ) :=
    (Real.rpow_le_rpow h0 (by linarith : chord K p.1 p.2 ≤ 2 * R + 1) (by linarith)).trans
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
  have h3 : 0 ≤ chord K p.1 p.2 ^ (q - 1) := Real.rpow_nonneg h0 _
  have h4 : 0 < chordInt q K := ha.trans_le hI
  refine ⟨by positivity, div_le_div₀ (by positivity) ?_ (by positivity) ?_⟩
  · exact mul_le_mul (by linarith) h2 h3 (by norm_num)
  · nlinarith

lemma IsBody.measurable_kernel (hK : IsBody K) : Measurable fun x : ℝ × ℝ × ℝ =>
    2 * x.1 * chord K x.2.1 x.2.2 ^ (x.1 - 1) / ((x.1 + 1) * chordInt x.1 K) := by
  have h1 : Measurable fun x : ℝ × ℝ × ℝ => chord K x.2.1 x.2.2 ^ (x.1 - 1) :=
    ((measurable_chord hK.measurableSet).comp measurable_snd).pow (measurable_fst.sub_const 1)
  have h2 : Measurable fun x : ℝ × ℝ × ℝ => chordInt x.1 K := (measurable_chordInt hK).comp measurable_fst
  exact ((measurable_fst.const_mul 2).mul h1).div ((measurable_fst.add_const 1).mul h2)

variable [IsProbabilityMeasure ν]

lemma IsBody.measurable_lineWeight (hK : IsBody K) : Measurable (lineWeight ν K) := by
  have h : StronglyMeasurable fun x : (ℝ × ℝ) × ℝ =>
      2 * x.2 * chord K x.1.1 x.1.2 ^ (x.2 - 1) / ((x.2 + 1) * chordInt x.2 K) :=
    (hK.measurable_kernel.comp measurable_swap).stronglyMeasurable
  exact h.integral_prod_right.measurable

omit [IsProbabilityMeasure ν] in
lemma IsBody.lineWeight_nonneg (hν : ∀ᵐ q ∂ν, q ∈ Icc (1 : ℝ) 3) (hK : IsBody K) (p : ℝ × ℝ) : 0 ≤ lineWeight ν K p := by
  obtain ⟨C, -, hC⟩ := hK.kernel_bound
  exact integral_nonneg_of_ae (hν.mono fun q hq => (hC q hq p).1)

lemma IsBody.lineWeight_le (hν : ∀ᵐ q ∂ν, q ∈ Icc (1 : ℝ) 3) (hK : IsBody K) : ∃ C, ∀ p, ‖lineWeight ν K p‖ ≤ C := by
  obtain ⟨C, hC0, hC⟩ := hK.kernel_bound
  refine ⟨C, fun p => ?_⟩
  have := norm_integral_le_of_norm_le_const (μ := ν) (C := C)
    (f := fun q => 2 * q * chord K p.1 p.2 ^ (q - 1) / ((q + 1) * chordInt q K))
    (hν.mono fun q hq => by rw [Real.norm_of_nonneg (hC q hq p).1]; exact (hC q hq p).2)
  rw [probReal_univ, mul_one] at this
  exact this

lemma IsBody.aemeasurable_density (hK : IsBody K) :
    AEMeasurable (fun p => lineWeight ν K p * speed K p) (volume.restrict (lines K)) :=
  hK.measurable_lineWeight.aemeasurable.mul (hK.aemeasurable_speed.mono_measure restrict_lines_le)

omit [IsProbabilityMeasure ν] in
lemma IsBody.density_nonneg (hν : ∀ᵐ q ∂ν, q ∈ Icc (1 : ℝ) 3) (hK : IsBody K) :
    ∀ᵐ p ∂volume.restrict (lines K), 0 ≤ lineWeight ν K p * speed K p := by
  filter_upwards [ae_restrict_mem hK.measurableSet_lines] with p hp
  exact mul_nonneg (hK.lineWeight_nonneg hν p) (hK.speed_nonneg hp.2)

/-- Integration against the cone chord measure. -/
lemma IsBody.integral_coneChord (hν : ∀ᵐ q ∂ν, q ∈ Icc (1 : ℝ) 3) (hK : IsBody K) {V : Dir → ℝ} (hV : Continuous V) :
    ∫ φ, V φ ∂coneChord ν K = ∫ p in lines K, lineWeight ν K p * (speed K p * V (normal K p)) := by
  have hn : AEMeasurable (normal K) (volume.restrict (lines K)) := hK.aemeasurable_normal.mono_measure restrict_lines_le
  rw [coneChord, integral_map (hn.mono_ac (withDensity_absolutelyContinuous _ _)) hV.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul₀ hK.aemeasurable_density.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae ?_
  filter_upwards [hK.density_nonneg hν] with p hp
  rw [ENNReal.toReal_ofReal hp, smul_eq_mul, mul_assoc]

lemma IsBody.isFiniteMeasure_coneChord (hν : ∀ᵐ q ∂ν, q ∈ Icc (1 : ℝ) 3) (hK : IsBody K) :
    IsFiniteMeasure (coneChord ν K) := by
  have hn : AEMeasurable (normal K) (volume.restrict (lines K)) := hK.aemeasurable_normal.mono_measure restrict_lines_le
  obtain ⟨C, hC⟩ := hK.lineWeight_le hν
  have hi : IntegrableOn (fun p => lineWeight ν K p * speed K p) (lines K) :=
    hK.integrableOn_speed.bdd_mul (c := C) hK.measurable_lineWeight.aestronglyMeasurable (ae_of_all _ hC)
  refine ⟨?_⟩
  rw [coneChord, Measure.map_apply_of_aemeasurable (hn.mono_ac (withDensity_absolutelyContinuous _ _)) MeasurableSet.univ,
    preimage_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact (hasFiniteIntegral_iff_ofReal (hK.density_nonneg hν)).1 hi.2

/-- The average of the first variations of the chord integrals. -/
lemma IsBody.integral_rate_law (hν : ∀ᵐ q ∂ν, q ∈ Icc (1 : ℝ) 3) (hK : IsBody K) {V : Dir → ℝ} (hV : Continuous V) :
    ∫ q, (∫ p in lines K, rate q K V p) / ((q + 1) * chordInt q K) ∂ν = ∫ φ, V φ ∂coneChord ν K := by
  rw [hK.integral_coneChord hν hV]
  obtain ⟨C, hC0, hC⟩ := hK.kernel_bound
  set f : ℝ × ℝ → ℝ := fun p => speed K p * V (normal K p) with hf
  have hfi : IntegrableOn f (lines K) := hK.integrableOn_speed_mul hV
  have hint : Integrable (fun x : ℝ × ℝ × ℝ => 2 * x.1 * chord K x.2.1 x.2.2 ^ (x.1 - 1) / ((x.1 + 1) * chordInt x.1 K) * f x.2)
      (ν.prod (volume.restrict (lines K))) := by
    refine (hfi.comp_snd ν).bdd_mul (c := C) hK.measurable_kernel.aestronglyMeasurable ?_
    have : ∀ᵐ x ∂ν.prod (volume.restrict (lines K)), x.1 ∈ Icc (1 : ℝ) 3 := Measure.quasiMeasurePreserving_fst.ae hν
    filter_upwards [this] with x hx
    rw [Real.norm_of_nonneg (hC _ hx _).1]; exact (hC _ hx _).2
  calc ∫ q, (∫ p in lines K, rate q K V p) / ((q + 1) * chordInt q K) ∂ν
      = ∫ q, (∫ p in lines K, 2 * q * chord K p.1 p.2 ^ (q - 1) / ((q + 1) * chordInt q K) * f p) ∂ν := by
        refine integral_congr_ae (ae_of_all _ fun q => ?_)
        dsimp only
        rw [← integral_div]
        refine integral_congr_ae (ae_of_all _ fun p => ?_)
        simp only [rate, hf]; ring
    _ = ∫ p in lines K, (∫ q, 2 * q * chord K p.1 p.2 ^ (q - 1) / ((q + 1) * chordInt q K) * f p ∂ν) :=
        integral_integral_swap hint
    _ = _ := by
        refine integral_congr_ae (ae_of_all _ fun p => ?_)
        dsimp only
        rw [integral_mul_const, lineWeight]

section Main

variable {ι : Type*} [TopologicalSpace ι] [CompactSpace ι] {u : ι → Dir} {c : ι → ℝ} {V : Dir → ℝ}

lemma isBody_var (hu : Continuous u) (hc : Continuous c) (hV : Continuous V) (h : IsBody (wulff u c)) (t : ℝ) :
    IsBody (wulff u fun i => c i + t * V (u i)) := by
  have hcont : Continuous fun i => c i + t * V (u i) := by fun_prop
  obtain ⟨a, ha⟩ := (isCompact_range hcont).bddBelow
  obtain ⟨b, hb⟩ := (isCompact_range (by fun_prop : Continuous fun i => t * V (u i))).bddAbove
  exact isBody_wulff (fun i => ha (mem_range_self i))
    (isBounded_wulff_of_le (s := b) h.compact.isBounded fun i => by linarith [hb (mem_range_self i)])

/-- The right derivative of `logChord ν` for nonnegative variations. -/
theorem tendsto_logChord (hν : ∀ᵐ q ∂ν, q ∈ Icc (1 : ℝ) 3) (hu : Continuous u) (hc : Continuous c) (hV : Continuous V)
    (hV0 : ∀ φ, 0 ≤ V φ) (hKb : IsBody K) (hK : K = wulff u c) :
    Tendsto (fun t : ℝ => (logChord ν (wulff u fun i => c i + t * V (u i)) - logChord ν K) / t) (𝓝[>] 0)
      (𝓝 (∫ φ, V φ ∂coneChord ν K)) := by
  have hb := fun t => isBody_var hu hc hV (hK ▸ hKb) t
  set L : ℝ → Set Plane := fun t => wulff u fun i => c i + t * V (u i) with hL
  have hL0 : L 0 = K := by simp [hL, hK]
  obtain ⟨M, hM⟩ := (isCompact_range hV).bddAbove
  have hM' : ∀ φ, V φ ≤ M := fun φ => hM (mem_range_self φ)
  have hKL : ∀ {t : ℝ}, 0 < t → K ⊆ L t := fun {t} ht => by
    rw [hK]; exact wulff_mono fun i => by have := mul_nonneg ht.le (hV0 (u i)); linarith
  have hLK : ∀ {t : ℝ}, 0 < t → L t ⊆ Real.exp (t * M) • K := fun {t} ht => by
    rw [hK, smul_wulff]; exact wulff_mono fun i => by
      have := mul_le_mul_of_nonneg_left (hM' (u i)) ht.le; linarith
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  rw [← hKb.integral_rate_law hν hV]
  have hlim : Tendsto (fun t : ℝ => ∫ q, (Real.log (chordInt q (L t)) / (q + 1) - Real.log (chordInt q K) / (q + 1)) / t ∂ν)
      (𝓝[>] 0) (𝓝 (∫ q, (∫ p in lines K, rate q K V p) / ((q + 1) * chordInt q K) ∂ν)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => M) ?_ ?_ (integrable_const _) ?_
    · exact Eventually.of_forall fun t =>
        (((integrable_logChord hν (hb t)).sub (integrable_logChord hν hKb)).div_const t).aestronglyMeasurable
    · filter_upwards [hpos] with t ht
      filter_upwards [hν] with q hq
      have h1 : 0 < q + 1 := by linarith [hq.1]
      have h2 : Real.log (chordInt q K) / (q + 1) ≤ Real.log (chordInt q (L t)) / (q + 1) :=
        div_le_div_of_nonneg_right (Real.log_le_log (hKb.chordInt_pos hq) (hKb.chordInt_mono (hb t) (hKL ht) hq)) h1.le
      have h3 : Real.log (chordInt q (L t)) / (q + 1) ≤ Real.log (chordInt q K) / (q + 1) + t * M := by
        rw [← hKb.chordInt_exp_smul hq]
        exact div_le_div_of_nonneg_right (Real.log_le_log ((hb t).chordInt_pos hq)
          ((hb t).chordInt_mono (hKb.smul (Real.exp_pos _)) (hLK ht) hq)) h1.le
      rw [Real.norm_of_nonneg (div_nonneg (sub_nonneg.2 h2) ht.le), div_le_iff₀ ht]
      linarith
    · filter_upwards [hν] with q hq
      have h1 : q + 1 ≠ 0 := by linarith [hq.1]
      have h2 := (hKb.chordInt_pos hq).ne'
      have h := tendsto_chordInt hu hc hV hV0 hb hK hq.1
      have hd : HasDerivWithinAt (fun t => chordInt q (L t)) (∫ p in lines K, rate q K V p) (Ioi 0) 0 := by
        rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)]
        refine h.congr fun t => ?_
        rw [slope_def_field, sub_zero, hL0]
      have hd2 := (hd.log (by rw [hL0]; exact h2)).div_const (q + 1)
      rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)] at hd2
      rw [hL0, div_div, mul_comm (chordInt q K)] at hd2
      refine hd2.congr fun t => ?_
      rw [slope_def_field, sub_zero, hL0]
  refine hlim.congr fun t => ?_
  rw [integral_div, integral_sub (integrable_logChord hν (hb t)) (integrable_logChord hν hKb)]
  rfl

/-- The normalized cone chord measure is a probability measure. -/
theorem IsBody.isProbabilityMeasure_coneChord (hν : ∀ᵐ q ∂ν, q ∈ Icc (1 : ℝ) 3) (hK : IsBody K) :
    IsProbabilityMeasure (coneChord ν K) := by
  have hf := hK.isFiniteMeasure_coneChord hν
  have h := tendsto_logChord (V := fun _ => (1 : ℝ)) hν continuous_id hK.continuous_logSupp continuous_const
    (fun _ => zero_le_one) hK hK.wulff_logSupp.symm
  have e : ∀ᶠ t : ℝ in 𝓝[>] 0, (logChord ν (wulff id fun i => logSupp K i + t * (1 : ℝ)) - logChord ν K) / t = 1 := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : t ≠ 0 := ne_of_gt ht
    rw [← smul_wulff, hK.wulff_logSupp, logChord_exp_smul hν hK, mul_one, add_sub_cancel_left, div_self ht']
  have h1 := tendsto_nhds_unique (h.congr' e) tendsto_const_nhds
  rw [integral_const, smul_eq_mul, mul_one] at h1
  refine ⟨?_⟩
  rw [← ENNReal.toReal_eq_one_iff]; exact h1

/-- The first variation of `logChord ν` is integration against the normalized cone chord measure. -/
theorem hasDerivAt_logChord (hν : ∀ᵐ q ∂ν, q ∈ Icc (1 : ℝ) 3) (hu : Continuous u) (hc : Continuous c) (hV : Continuous V)
    (hKb : IsBody (wulff u c)) :
    HasDerivAt (fun t : ℝ => logChord ν (wulff u fun i => c i + t * V (u i))) (∫ φ, V φ ∂coneChord ν (wulff u c)) 0 := by
  have hp := hKb.isProbabilityMeasure_coneChord hν
  have key : ∀ {W : Dir → ℝ}, Continuous W → Tendsto (fun t : ℝ =>
      (logChord ν (wulff u fun i => c i + t * W (u i)) - logChord ν (wulff u c)) / t) (𝓝[>] 0)
      (𝓝 (∫ φ, W φ ∂coneChord ν (wulff u c))) := fun {W} hW => by
    obtain ⟨M, hM⟩ := (isCompact_range hW).bddBelow
    have h := tendsto_logChord (V := fun φ => W φ - M) hν hu hc (hW.sub continuous_const)
      (fun φ => sub_nonneg.2 (hM (mem_range_self φ))) hKb rfl
    have hWi : Integrable W (coneChord ν (wulff u c)) := by
      obtain ⟨B, hB⟩ := (isCompact_range hW.norm).bddAbove
      exact Integrable.of_bound hW.aestronglyMeasurable B (ae_of_all _ fun φ => hB (mem_range_self φ))
    rw [integral_sub hWi (integrable_const _), integral_const, probReal_univ, one_smul] at h
    have h2 := h.add_const M
    rw [sub_add_cancel] at h2
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : t ≠ 0 := ne_of_gt ht
    have e : (wulff u fun i => c i + t * (W (u i) - M)) = Real.exp (-(t * M)) • wulff u fun i => c i + t * W (u i) := by
      rw [smul_wulff]; congr 1; funext i; ring
    rw [e, logChord_exp_smul hν (isBody_var hu hc hW hKb t)]
    field_simp; ring
  have e0 : (wulff u fun i => c i + (0 : ℝ) * V (u i)) = wulff u c := by simp
  rw [hasDerivAt_iff_tendsto_slope_left_right]
  refine ⟨?_, ?_⟩
  · have h := (key hV.neg).neg
    rw [← integral_neg] at h
    simp only [Pi.neg_apply, neg_neg] at h
    have hneg : Tendsto (fun t : ℝ => -t) (𝓝[<] 0) (𝓝[>] 0) := by
      have := tendsto_neg_nhdsLT (a := (0 : ℝ)); simpa using this
    refine (h.comp hneg).congr fun t => ?_
    simp only [Function.comp_apply]
    rw [slope_def_field, sub_zero, e0, div_neg, neg_neg]
    simp only [neg_mul_neg]
  · refine (key hV).congr fun t => ?_
    rw [slope_def_field, sub_zero, e0]

end Main

end InverseConstants
