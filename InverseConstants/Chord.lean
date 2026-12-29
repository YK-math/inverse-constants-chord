module

public import InverseConstants.Planar
public import InverseConstants.Defs

@[expose] public section

/-!
# Chord integrals

`chord K θ s` is the length of the intersection of `K` with the line `{x | x · (cos θ, sin θ) = s}`, and
`chordInt q K` is the integral of its `q`-th power over all undirected lines with respect to `dθ ds`.
-/

open Set Filter Topology MeasureTheory
open scoped Pointwise ENNReal

namespace InverseConstants

lemma linePt_zero (θ s τ : ℝ) : linePt θ s τ 0 = s * Real.cos θ - τ * Real.sin θ := by
  simp [linePt, unitVec, Real.cos_add_pi_div_two]; ring

lemma linePt_one (θ s τ : ℝ) : linePt θ s τ 1 = s * Real.sin θ + τ * Real.cos θ := by
  simp [linePt, unitVec, Real.sin_add_pi_div_two]

lemma norm_sq_linePt (θ s τ : ℝ) : ‖linePt θ s τ‖ ^ 2 = s ^ 2 + τ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, linePt_zero,
    linePt_one]
  linear_combination (s ^ 2 + τ ^ 2) * Real.sin_sq_add_cos_sq θ

lemma abs_le_norm_linePt (θ s τ : ℝ) : |s| ≤ ‖linePt θ s τ‖ ∧ |τ| ≤ ‖linePt θ s τ‖ := by
  have h := norm_sq_linePt θ s τ
  exact ⟨abs_le_of_sq_le_sq (by nlinarith [sq_nonneg τ]) (norm_nonneg _),
    abs_le_of_sq_le_sq (by nlinarith [sq_nonneg s]) (norm_nonneg _)⟩

lemma continuous_linePt : Continuous fun p : (ℝ × ℝ) × ℝ => linePt p.1.1 p.1.2 p.2 := by
  have h : Continuous unitVec := by
    unfold unitVec
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i <;> simp <;> fun_prop
  unfold linePt
  exact (continuous_fst.snd.smul (h.comp continuous_fst.fst)).add
    (continuous_snd.smul (h.comp (continuous_fst.fst.add continuous_const)))

lemma smul_linePt (a θ s τ : ℝ) : a • linePt θ s τ = linePt θ (a * s) (a * τ) := by
  simp [linePt, smul_add, smul_smul]

variable {K L : Set Plane} {q R : ℝ}

lemma chord_nonneg (K : Set Plane) (θ s : ℝ) : 0 ≤ chord K θ s := ENNReal.toReal_nonneg

lemma chord_set_subset (hR : ∀ x ∈ K, ‖x‖ ≤ R) (θ s : ℝ) : {τ | linePt θ s τ ∈ K} ⊆ Icc (-R) R := fun τ hτ =>
  abs_le.1 ((abs_le_norm_linePt θ s τ).2.trans (hR _ hτ))

lemma chord_set_ne_top (hR : ∀ x ∈ K, ‖x‖ ≤ R) (θ s : ℝ) : volume {τ | linePt θ s τ ∈ K} ≠ ∞ :=
  ((measure_mono (chord_set_subset hR θ s)).trans_lt measure_Icc_lt_top).ne

lemma chord_le (hR0 : 0 ≤ R) (hR : ∀ x ∈ K, ‖x‖ ≤ R) (θ s : ℝ) : chord K θ s ≤ 2 * R := by
  have h := ENNReal.toReal_mono (measure_Icc_lt_top (μ := volume) (a := -R) (b := R)).ne
    (measure_mono (chord_set_subset hR θ s))
  rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)] at h
  unfold chord; linarith

lemma chord_eq_zero (hR : ∀ x ∈ K, ‖x‖ ≤ R) (θ : ℝ) {s : ℝ} (hs : R < |s|) : chord K θ s = 0 := by
  have : {τ | linePt θ s τ ∈ K} = ∅ := eq_empty_of_forall_notMem fun τ hτ =>
    absurd ((abs_le_norm_linePt θ s τ).1.trans (hR _ hτ)) (not_le.2 hs)
  simp [chord, this]

lemma chord_mono (h : K ⊆ L) (hR : ∀ x ∈ L, ‖x‖ ≤ R) (θ s : ℝ) : chord K θ s ≤ chord L θ s :=
  ENNReal.toReal_mono (chord_set_ne_top hR θ s) (measure_mono fun _ hτ => h hτ)

lemma measurable_chord (hK : MeasurableSet K) : Measurable fun p : ℝ × ℝ => chord K p.1 p.2 :=
  (measurable_measure_prodMk_left (continuous_linePt.measurable hK)).ennreal_toReal

lemma measurable_chord_rpow (hK : MeasurableSet K) : Measurable fun p : ℝ × ℝ × ℝ => chord K p.2.1 p.2.2 ^ p.1 :=
  ((measurable_chord hK).comp measurable_snd).pow measurable_fst

lemma chord_rpow_le (hq : 0 < q) (hR0 : 0 ≤ R) (hR : ∀ x ∈ K, ‖x‖ ≤ R) (p : ℝ × ℝ) :
    chord K p.1 p.2 ^ q ≤ (univ ×ˢ Icc (-R) R).indicator (fun _ => (2 * R) ^ q) p := by
  by_cases h : p.2 ∈ Icc (-R) R
  · rw [indicator_of_mem (by simpa using h)]
    exact Real.rpow_le_rpow (chord_nonneg _ _ _) (chord_le hR0 hR _ _) hq.le
  · rw [indicator_of_notMem (by simpa using h), chord_eq_zero hR _ (by rw [mem_Icc, ← abs_le, not_le] at h; exact h),
      Real.zero_rpow hq.ne']

lemma integrableOn_bound (R C : ℝ) :
    IntegrableOn ((univ ×ˢ Icc (-R) R).indicator fun _ : ℝ × ℝ => C) (Ioc 0 Real.pi ×ˢ univ) := by
  rw [IntegrableOn, integrable_indicator_iff (MeasurableSet.univ.prod measurableSet_Icc), IntegrableOn,
    Measure.restrict_restrict (MeasurableSet.univ.prod measurableSet_Icc), Set.prod_inter_prod, univ_inter, inter_univ]
  refine integrableOn_const ?_
  rw [Measure.volume_eq_prod, Measure.prod_prod]
  exact ENNReal.mul_ne_top measure_Ioc_lt_top.ne measure_Icc_lt_top.ne

lemma integrableOn_chord (hK : MeasurableSet K) (hq : 0 < q) (hR0 : 0 ≤ R) (hR : ∀ x ∈ K, ‖x‖ ≤ R) :
    IntegrableOn (fun p : ℝ × ℝ => chord K p.1 p.2 ^ q) (Ioc 0 Real.pi ×ˢ univ) := by
  refine (integrableOn_bound R ((2 * R) ^ q)).mono' ((measurable_chord hK).pow_const q).aestronglyMeasurable
    (ae_of_all _ fun p => ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (chord_nonneg _ _ _) _)]
  exact chord_rpow_le hq hR0 hR p

lemma chordInt_mono (hK : MeasurableSet K) (hL : MeasurableSet L) (h : K ⊆ L) (hq : 0 < q) (hR0 : 0 ≤ R)
    (hR : ∀ x ∈ L, ‖x‖ ≤ R) : chordInt q K ≤ chordInt q L :=
  integral_mono (integrableOn_chord hK hq hR0 fun x hx => hR x (h hx)) (integrableOn_chord hL hq hR0 hR) fun _ =>
    Real.rpow_le_rpow (chord_nonneg _ _ _) (chord_mono h hR _ _) hq.le

lemma setIntegral_strip (R C : ℝ) (hR0 : 0 ≤ R) :
    ∫ p in Ioc 0 Real.pi ×ˢ univ, (univ ×ˢ Icc (-R) R).indicator (fun _ : ℝ × ℝ => C) p = Real.pi * (2 * R) * C := by
  rw [setIntegral_indicator (MeasurableSet.univ.prod measurableSet_Icc), Set.prod_inter_prod, univ_inter, inter_univ,
    setIntegral_const, Measure.real, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, Real.volume_Icc,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith [Real.pi_pos]), ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
  ring

lemma chordInt_le (hK : MeasurableSet K) (hq : 0 < q) (hR0 : 0 ≤ R) (hR : ∀ x ∈ K, ‖x‖ ≤ R) :
    chordInt q K ≤ Real.pi * (2 * R) * (2 * R) ^ q := by
  rw [← setIntegral_strip R _ hR0]
  exact integral_mono (integrableOn_chord hK hq hR0 hR) (integrableOn_bound _ _) (chord_rpow_le hq hR0 hR)

lemma le_chordInt (hK : MeasurableSet K) (hq : 0 < q) (hR0 : 0 ≤ R) (hR : ∀ x ∈ K, ‖x‖ ≤ R) {r : ℝ} (hr : 0 ≤ r)
    (h : Metric.closedBall 0 (2 * r) ⊆ K) : Real.pi * (2 * r) * (2 * r) ^ q ≤ chordInt q K := by
  rw [← setIntegral_strip r _ hr]
  refine integral_mono (integrableOn_bound _ _) (integrableOn_chord hK hq hR0 hR) fun p => ?_
  by_cases hp : p.2 ∈ Icc (-r) r
  · rw [indicator_of_mem (by simpa using hp)]
    refine Real.rpow_le_rpow (by linarith) ?_ hq.le
    have hs : Icc (-r) r ⊆ {τ | linePt p.1 p.2 τ ∈ K} := fun τ hτ => h (by
      rw [mem_closedBall_zero_iff]
      refine (sq_le_sq₀ (norm_nonneg _) (by linarith)).1 ?_
      rw [norm_sq_linePt]
      nlinarith [sq_le_sq' hp.1 hp.2, sq_le_sq' hτ.1 hτ.2, sq_nonneg r])
    have := ENNReal.toReal_mono (chord_set_ne_top hR p.1 p.2) (measure_mono hs)
    rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)] at this
    unfold chord; linarith
  · rw [indicator_of_notMem (by simpa using hp)]
    exact Real.rpow_nonneg (chord_nonneg _ _ _) _

lemma chord_smul {a : ℝ} (ha : 0 < a) (K : Set Plane) (θ s : ℝ) : chord (a • K) θ s = a * chord K θ (a⁻¹ * s) := by
  have : {τ | linePt θ s τ ∈ a • K} = a • {τ | linePt θ (a⁻¹ * s) τ ∈ K} := by
    ext τ
    rw [mem_smul_set_iff_inv_smul_mem₀ ha.ne', mem_ofPred_eq, mem_smul_set_iff_inv_smul_mem₀ ha.ne', smul_linePt]
    rfl
  rw [chord, this, Measure.addHaar_smul, chord, ENNReal.toReal_mul]
  simp [abs_of_pos ha, ha.le]

lemma chordInt_smul {a : ℝ} (ha : 0 < a) (K : Set Plane) (hK : MeasurableSet K) (hq : 0 < q) (hR0 : 0 ≤ R)
    (hR : ∀ x ∈ K, ‖x‖ ≤ R) : chordInt q (a • K) = a ^ (q + 1) * chordInt q K := by
  have hm : MeasurableSet (a • K) := hK.const_smul₀ a
  have hR' : ∀ x ∈ a • K, ‖x‖ ≤ a * R := by
    rintro _ ⟨x, hx, rfl⟩
    simp only [norm_smul, Real.norm_of_nonneg ha.le]
    exact mul_le_mul_of_nonneg_left (hR x hx) ha.le
  have i1 := integrableOn_chord hm hq (by positivity) hR'
  have i2 := integrableOn_chord hK hq hR0 hR
  unfold chordInt
  rw [Measure.volume_eq_prod] at i1 i2 ⊢
  rw [setIntegral_prod _ i1, setIntegral_prod _ i2, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioc fun θ _ => ?_
  simp only [setIntegral_univ]
  have e : ∀ s, chord (a • K) θ s ^ q = a ^ q * (fun s => chord K θ s ^ q) (a⁻¹ * s) := fun s => by
    rw [chord_smul ha, Real.mul_rpow ha.le (chord_nonneg _ _ _)]
  simp only [e]
  rw [integral_const_mul, Measure.integral_comp_mul_left (fun s => chord K θ s ^ q), inv_inv, abs_of_pos ha, smul_eq_mul,
    Real.rpow_add ha, Real.rpow_one]
  ring

end InverseConstants
