module

public import InverseConstants.Mixture
public import InverseConstants.Endpoint

@[expose] public section

/-!
# The chord integrals of exponent one and three

Integration over all points of one family of parallel lines, and over all lines through a point, is integration over the
plane. Hence `I_1(K) = π |K|` and `I_3(K) = 3 |K|²`.
-/

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace InverseConstants

/-- The coordinates `(s, τ)` of a direction are measure preserving. -/
lemma measurePreserving_linePt (θ : ℝ) : MeasurePreserving (fun p : ℝ × ℝ => linePt θ p.1 p.2) := by
  have h1 := Complex.volume_preserving_equiv_real_prod.symm
  have h2 := (rotation (Circle.exp θ)).measurePreserving
  have h3 := Complex.orthonormalBasisOneI.measurePreserving_repr
  have h := h3.comp (h2.comp h1)
  convert h using 1
  funext p
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, linePt_zero]
    simp [Complex.orthonormalBasisOneI_repr_apply, Complex.exp_mul_I, Complex.measurableEquivRealProd,
      Circle.coe_exp, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    ring
  · simp only [Fin.mk_one, linePt_one]
    simp [Complex.orthonormalBasisOneI_repr_apply, Complex.exp_mul_I, Complex.measurableEquivRealProd,
      Circle.coe_exp, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    ring

lemma lintegral_linePt (θ : ℝ) {F : Plane → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ s, ∫⁻ τ, F (linePt θ s τ) = ∫⁻ x, F x := by
  rw [← (measurePreserving_linePt θ).lintegral_comp hF, Measure.volume_eq_prod]
  exact (lintegral_prod (fun p : ℝ × ℝ => F (linePt θ p.1 p.2))
    (hF.comp (measurePreserving_linePt θ).measurable).aemeasurable).symm

lemma unitVec_add_two_pi (t : ℝ) : unitVec (t + 2 * Real.pi) = unitVec t := by simp [unitVec]

lemma unitVec_add_pi (t : ℝ) : unitVec (t + Real.pi) = -unitVec t := by
  ext i; fin_cases i <;> simp [unitVec]

/-- Polar coordinates in the plane. -/
lemma lintegral_polar {F : Plane → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ φ in Ioo (-Real.pi) Real.pi, ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * F (r • unitVec φ) = ∫⁻ x, F x := by
  have h3 := Complex.orthonormalBasisOneI.measurePreserving_repr
  rw [← h3.lintegral_comp hF, ← Complex.lintegral_comp_polarCoord_symm, polarCoord_target,
    Measure.volume_eq_prod, ← Measure.prod_restrict]
  have hu : Measurable fun p : ℝ × ℝ => p.1 • unitVec p.2 :=
    (continuous_fst.smul (continuous_unitVec.comp continuous_snd)).measurable
  rw [lintegral_congr (g := fun p : ℝ × ℝ => ENNReal.ofReal p.1 * F (p.1 • unitVec p.2)) fun p => ?_]
  · rw [lintegral_prod_symm']
    exact (measurable_fst.ennreal_ofReal).mul (hF.comp hu)
  · rw [smul_eq_mul]
    congr 2
    ext i
    fin_cases i <;> simp [unitVec, Complex.orthonormalBasisOneI_repr_apply, Complex.cos_ofReal_re, Complex.sin_ofReal_re]

/-- Integration over all lines through the origin. -/
lemma lintegral_along {F : Plane → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ θ in Ioc 0 Real.pi, ∫⁻ r, ENNReal.ofReal |r| * F (r • along θ) = ∫⁻ x, F x := by
  set g : ℝ → ℝ≥0∞ := fun φ => ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * F (r • unitVec φ) with hg
  have hu : Measurable fun p : ℝ × ℝ => p.2 • unitVec p.1 :=
    (continuous_snd.smul (continuous_unitVec.comp continuous_fst)).measurable
  have gm : Measurable g := by
    have : Measurable fun p : ℝ × ℝ => ENNReal.ofReal p.2 * F (p.2 • unitVec p.1) :=
      (measurable_snd.ennreal_ofReal).mul (hF.comp hu)
    exact this.lintegral_prod_right'
  have per : ∀ t, g (t + 2 * Real.pi) = g t := fun t => by simp only [hg, unitVec_add_two_pi]
  have e1 : ∀ θ, ∫⁻ r, ENNReal.ofReal |r| * F (r • along θ) = g (θ + Real.pi / 2) + g (θ - Real.pi / 2) := by
    intro θ
    rw [← lintegral_add_compl _ (measurableSet_Ioi (a := (0 : ℝ))), compl_Ioi]
    congr 1
    · exact setLIntegral_congr_fun measurableSet_Ioi fun r hr => by rw [abs_of_pos hr]; rfl
    · rw [setLIntegral_congr Iio_ae_eq_Iic.symm]
      have hp := (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage_emb
        (MeasurableEquiv.neg ℝ).measurableEmbedding (fun r => ENNReal.ofReal |r| * F (r • along θ)) (Iio 0)
      rw [← hp]
      have : Neg.neg ⁻¹' Iio (0 : ℝ) = Ioi 0 := by ext; simp
      rw [this]
      refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
      have e : along θ = -unitVec (θ - Real.pi / 2) := by
        rw [along, ← unitVec_add_pi]; congr 1; ring
      simp only [abs_neg, abs_of_pos (mem_Ioi.1 hr), e, neg_smul, smul_neg, neg_neg]
  have sh : ∀ a, ∫⁻ θ in Ioc 0 Real.pi, g (θ + a) = ∫⁻ θ in Ioc a (Real.pi + a), g θ := fun a => by
    have hp := (measurePreserving_add_right (volume : Measure ℝ) a).setLIntegral_comp_preimage_emb
      (measurableEmbedding_addRight a) g (Ioc a (Real.pi + a))
    rw [← hp]; congr 2; ext; simp
  simp only [e1]
  rw [lintegral_add_left (f := fun θ => g (θ + Real.pi / 2)) (gm.comp (measurable_add_const _)), sh]
  have s2 := sh (-(Real.pi / 2))
  simp only [← sub_eq_add_neg] at s2
  rw [s2, add_comm, ← lintegral_polar hF, setLIntegral_congr Ioo_ae_eq_Ioc]
  have e3 : Real.pi - Real.pi / 2 = Real.pi / 2 := by ring
  rw [e3, ← lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl), Ioc_union_Ioc_eq_Ioc (by linarith [Real.pi_pos])
    (by linarith [Real.pi_pos])]
  have h2 : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  have := (isAddFundamentalDomain_Ioc h2 (-(Real.pi / 2))).setLIntegral_eq (isAddFundamentalDomain_Ioc h2 (-Real.pi)) g ?_
  · convert this using 3 <;> congr 1 <;> ring
  · rintro ⟨_, n, rfl⟩ x
    have hper : Function.Periodic g (2 * Real.pi) := per
    have := hper.int_mul n x
    simpa [AddSubgroup.vadd_def, add_comm] using this

lemma lintegral_abs_sub {a b : ℝ} (hab : a ≤ b) :
    ∫⁻ τ in Icc a b, ∫⁻ r, ENNReal.ofReal |r| * (Icc a b).indicator 1 (τ + r) = ENNReal.ofReal ((b - a) ^ 3 / 3) := by
  have h1 : ∀ τ ∈ Icc a b, ∫⁻ r, ENNReal.ofReal |r| * (Icc a b).indicator 1 (τ + r) =
      ENNReal.ofReal (((τ - a) ^ 2 + (b - τ) ^ 2) / 2) := by
    intro τ hτ
    have e : ∀ r, ENNReal.ofReal |r| * (Icc a b).indicator 1 (τ + r) =
        (Icc (a - τ) (b - τ)).indicator (fun r => ENNReal.ofReal |r|) r := fun r => by
      by_cases h : r ∈ Icc (a - τ) (b - τ)
      · rw [indicator_of_mem h, indicator_of_mem (by constructor <;> linarith [h.1, h.2])]; simp
      · rw [indicator_of_notMem h, indicator_of_notMem fun h' => h (by constructor <;> linarith [h'.1, h'.2])]; simp
    simp only [e]
    rw [lintegral_indicator measurableSet_Icc, ← ofReal_integral_eq_lintegral_ofReal
      (continuous_abs.integrableOn_Icc) (ae_of_all _ fun r => abs_nonneg r), integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith [hτ.1, hτ.2])]
    congr 1
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0) (continuous_abs.intervalIntegrable _ _)
      (continuous_abs.intervalIntegrable _ _)]
    have i1 : ∫ r in (a - τ)..0, |r| = ∫ r in (a - τ)..0, -r := intervalIntegral.integral_congr fun r hr => by
      rw [uIcc_of_le (by linarith [hτ.1])] at hr; exact abs_of_nonpos hr.2
    have i2 : ∫ r in (0 : ℝ)..(b - τ), |r| = ∫ r in (0 : ℝ)..(b - τ), r := intervalIntegral.integral_congr fun r hr => by
      rw [uIcc_of_le (by linarith [hτ.2])] at hr; exact abs_of_nonneg hr.1
    rw [i1, i2, intervalIntegral.integral_neg, integral_id, integral_id]
    ring
  rw [setLIntegral_congr_fun measurableSet_Icc h1, ← ofReal_integral_eq_lintegral_ofReal
    (Continuous.integrableOn_Icc (by fun_prop)) (ae_of_all _ fun r => by positivity), integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hab]
  congr 1
  have : ∀ x ∈ uIcc a b, HasDerivAt (fun τ => ((τ - a) ^ 3 - (b - τ) ^ 3) / 6) (((x - a) ^ 2 + (b - x) ^ 2) / 2) x := by
    intro x _
    have d1 := ((hasDerivAt_id x).sub_const a).pow 3
    have d2 := ((hasDerivAt_id x).const_sub b).pow 3
    refine ((d1.sub d2).div_const 6).congr_deriv ?_
    simp only [id]; norm_num; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt this (Continuous.intervalIntegrable (by fun_prop) _ _)]
  ring

variable {K : Set Plane}

lemma IsBody.ofReal_chord (hK : IsBody K) (θ s : ℝ) :
    ENNReal.ofReal (chord K θ s) = ∫⁻ τ, K.indicator 1 (linePt θ s τ) := by
  obtain ⟨R, -, hR⟩ := hK.exists_norm_le
  rw [chord, ENNReal.ofReal_toReal (chord_set_ne_top hR θ s)]
  have hm : MeasurableSet {τ | linePt θ s τ ∈ K} := (isClosed_chord_set hK.compact.isClosed θ s).measurableSet
  rw [← lintegral_indicator_one hm]
  rfl

lemma IsBody.ofReal_chord_cube (hK : IsBody K) (θ s : ℝ) :
    ENNReal.ofReal (chord K θ s ^ 3 / 3) = ∫⁻ τ, K.indicator 1 (linePt θ s τ) *
      ∫⁻ r, ENNReal.ofReal |r| * K.indicator 1 (linePt θ s τ + r • along θ) := by
  simp only [← linePt_add]
  by_cases h : ∃ τ, linePt θ s τ ∈ K
  · have e := hK.chord_set_eq h
    have e' : ∀ τ, K.indicator (1 : Plane → ℝ≥0∞) (linePt θ s τ) =
        (Icc (-top K θ (-s)) (top K θ s)).indicator 1 τ := fun τ => by rw [← e]; rfl
    have hab : -top K θ (-s) ≤ top K θ s := by
      obtain ⟨τ, hτ⟩ := h
      have : τ ∈ Icc (-top K θ (-s)) (top K θ s) := by rw [← e]; exact hτ
      exact this.1.trans this.2
    simp only [e']
    rw [hK.chord_eq h, show top K θ s + top K θ (-s) = top K θ s - -top K θ (-s) by ring, ← lintegral_abs_sub hab,
      ← lintegral_indicator measurableSet_Icc]
    refine lintegral_congr fun τ => ?_
    by_cases hτ : τ ∈ Icc (-top K θ (-s)) (top K θ s)
    · rw [indicator_of_mem hτ, indicator_of_mem hτ]; simp
    · rw [indicator_of_notMem hτ, indicator_of_notMem hτ]; simp
  · push Not at h
    have h0 : chord K θ s = 0 := by simp [chord, h]
    simp [h0, h]

lemma IsBody.ofReal_chordInt (hK : IsBody K) {q : ℝ} (hq : 0 < q) :
    ENNReal.ofReal (chordInt q K) = ∫⁻ θ in Ioc 0 Real.pi, ∫⁻ s, ENNReal.ofReal (chord K θ s ^ q) := by
  obtain ⟨R, hR0, hR⟩ := hK.exists_norm_le
  have hm : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (chord K p.1 p.2 ^ q) :=
    ((measurable_chord hK.measurableSet).pow_const q).ennreal_ofReal
  rw [chordInt, ofReal_integral_eq_lintegral_ofReal (integrableOn_chord hK.measurableSet hq hR0.le hR)
    (ae_of_all _ fun p => Real.rpow_nonneg (chord_nonneg _ _ _) _), Measure.volume_eq_prod, ← Measure.prod_restrict,
    lintegral_prod _ hm.aemeasurable, Measure.restrict_univ]

lemma IsBody.volume_ne_top (hK : IsBody K) : volume K ≠ ∞ := hK.compact.measure_lt_top.ne

/-- `I_1(K) = π |K|`. -/
theorem IsBody.chordInt_one (hK : IsBody K) : chordInt 1 K = Real.pi * (volume K).toReal := by
  have hm : Measurable (K.indicator (1 : Plane → ℝ≥0∞)) := measurable_one.indicator hK.measurableSet
  have h := hK.ofReal_chordInt one_pos
  simp only [Real.rpow_one, hK.ofReal_chord, lintegral_linePt _ hm, lintegral_indicator_one hK.measurableSet,
    setLIntegral_const, Real.volume_Ioc, sub_zero] at h
  have := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_ofReal (hK.chordInt_pos (by constructor <;> norm_num)).le, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal Real.pi_pos.le] at this
  rw [this, mul_comm]

/-- `I_3(K) = 3 |K|²`. -/
theorem IsBody.chordInt_three (hK : IsBody K) : chordInt 3 K = 3 * (volume K).toReal ^ 2 := by
  set F : Plane → ℝ≥0∞ := K.indicator 1 with hF
  have hm : Measurable F := measurable_one.indicator hK.measurableSet
  have hal : Continuous along := continuous_unitVec.comp (continuous_id.add continuous_const)
  have h := hK.ofReal_chordInt (by norm_num : (0 : ℝ) < 3)
  have e : ∀ θ s, ENNReal.ofReal (chord K θ s ^ (3 : ℝ)) = 3 * ENNReal.ofReal (chord K θ s ^ 3 / 3) := fun θ s => by
    rw [show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by simp, ← ENNReal.ofReal_mul (by norm_num),
      show ((3 : ℝ)) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    congr 1; push_cast; ring
  have m3 : Measurable fun x : (ℝ × Plane) × ℝ => ENNReal.ofReal |x.2| * F (x.1.2 + x.2 • along x.1.1) := by
    refine (measurable_snd.abs.ennreal_ofReal).mul (hm.comp ?_)
    exact (continuous_fst.snd.add (continuous_snd.smul (hal.comp continuous_fst.fst))).measurable
  have m2 : Measurable fun x : ℝ × Plane => F x.2 * ∫⁻ r, ENNReal.ofReal |r| * F (x.2 + r • along x.1) :=
    (hm.comp measurable_snd).mul m3.lintegral_prod_right'
  have e1 : ∀ θ, ∫⁻ s, ENNReal.ofReal (chord K θ s ^ 3 / 3) =
      ∫⁻ x, F x * ∫⁻ r, ENNReal.ofReal |r| * F (x + r • along θ) := fun θ => by
    simp only [hK.ofReal_chord_cube]
    exact lintegral_linePt θ (F := fun x => F x * ∫⁻ r, ENNReal.ofReal |r| * F (x + r • along θ))
      (m2.comp measurable_prodMk_left)
  have e2 : ∀ x, ∫⁻ θ in Ioc 0 Real.pi, F x * ∫⁻ r, ENNReal.ofReal |r| * F (x + r • along θ) = F x * volume K := by
    intro x
    have m4 : Measurable fun θ => ∫⁻ r, ENNReal.ofReal |r| * F (x + r • along θ) :=
      m3.lintegral_prod_right'.comp (measurable_id.prodMk measurable_const)
    rw [lintegral_const_mul _ m4, lintegral_along (F := fun y => F (x + y)) (hm.comp (measurable_const_add x)),
      lintegral_add_left_eq_self F x, hF, lintegral_indicator_one hK.measurableSet]
  have e3 : ∫⁻ θ in Ioc 0 Real.pi, ∫⁻ s, ENNReal.ofReal (chord K θ s ^ (3 : ℝ)) = 3 * volume K ^ 2 := by
    simp only [e]
    have : ∀ θ, ∫⁻ s, 3 * ENNReal.ofReal (chord K θ s ^ 3 / 3) =
        3 * ∫⁻ x, F x * ∫⁻ r, ENNReal.ofReal |r| * F (x + r • along θ) := fun θ => by
      rw [← e1, lintegral_const_mul' _ _ (by simp)]
    simp only [this]
    rw [lintegral_const_mul' _ _ (by simp), lintegral_lintegral_swap m2.aemeasurable]
    simp only [e2]
    rw [lintegral_mul_const _ hm, hF, lintegral_indicator_one hK.measurableSet, sq]
  rw [e3] at h
  have := congrArg ENNReal.toReal h
  rwa [ENNReal.toReal_ofReal (hK.chordInt_pos (by constructor <;> norm_num)).le, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofNat] at this

end InverseConstants
