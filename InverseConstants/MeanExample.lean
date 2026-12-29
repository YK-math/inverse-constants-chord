/-
Copyright (c) 2026 YK-math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: YK-math
-/
module

public import InverseConstants.UpperUniform
public import InverseConstants.BoxCrit

@[expose] public section

/-!
# The mean exponent does not determine the asymptotics

For laws near the exponent `3` the best constant is relatively asymptotic to an explicit average. As a consequence, two laws with
the same mean exponent have best constants whose quotient is unbounded.
-/

open Set Filter Topology MeasureTheory

namespace InverseConstants

variable {κ ε H : ℝ}

/-- The part of a law near the upper end bounds the best constant from below, whatever the rest of the law is. -/
theorem exists_highTerm_le_bestConst (hBM : ∀ q ∈ Icc (1 : ℝ) 3, LogBrunnMinkowski q) (h4 : VolumeLogBrunnMinkowski 4) (hε : 0 < ε) :
    ∃ e₀ > 0, ∀ P : ExpLaw, (∀ᵐ q ∂P.law, q < 2 ∨ 3 - e₀ ≤ q) → ∀ κ, 0 < κ → κ ≤ 1 / √2 →
      (1 - ε) * highTerm P (sideRatio κ) ≤ bestConst P κ := by
  have s2 : (1 : ℝ) / √2 < 1 := by
    rw [div_lt_one (by positivity)]; exact Real.lt_sqrt_of_sq_lt (by norm_num)
  obtain ⟨e₀, he, h⟩ := exists_highTerm_le hBM h4 hε
  refine ⟨e₀, he, fun P hP κ hκ hκ1 => (h P hP κ hκ hκ1).trans ?_⟩
  have hκ2 : κ < 1 := by linarith
  refine le_trans ?_ (integral_bestConst_le hBM P hκ.le hκ2)
  exact setIntegral_le_integral (integrable_bestConst hBM P hκ.le hκ2) (ae_of_all _ fun q => bestConst_nonneg hBM _ hκ.le hκ2)

lemma lowTerm_eq_zero {P : ExpLaw} (hP : ∀ᵐ q ∂P.law, 2 ≤ q) (H : ℝ) : lowTerm P H = 0 := by
  have : P.law (Iio 2) = 0 := by
    refine measure_mono_null (fun q hq => ?_) (ae_iff.1 hP)
    exact not_le.2 hq
  rw [lowTerm, Measure.restrict_eq_zero.2 this, integral_zero_measure, mul_zero]

/-- **The relative asymptotics at the upper end.** The number `e₀` depends neither on the law nor on the ratio. -/
theorem exists_bestConst_high (hBM : ∀ q ∈ Icc (1 : ℝ) 3, LogBrunnMinkowski q) (h4 : VolumeLogBrunnMinkowski 4) (hε : 0 < ε) :
    ∃ e₀ > 0, ∀ P : ExpLaw, (∀ᵐ q ∂P.law, 3 - e₀ ≤ q) → ∀ κ, 0 < κ → κ < 1 / √2 →
      (1 - ε) * highTerm P (sideRatio κ) ≤ bestConst P κ ∧ bestConst P κ ≤ (1 + ε) * highTerm P (sideRatio κ) := by
  obtain ⟨e₁, h1, l⟩ := exists_highTerm_le_bestConst hBM h4 hε
  obtain ⟨e₂, h2, r⟩ := exists_bestConst_ends_le hBM hε
  refine ⟨min (min e₁ e₂) 1, by positivity, fun P hP κ hκ hκ1 => ⟨?_, ?_⟩⟩
  · refine l P (hP.mono fun q hq => Or.inr ?_) κ hκ hκ1.le
    linarith [(min_le_left (min e₁ e₂) 1).trans (min_le_left _ _)]
  · have := r P (hP.mono fun q hq => Or.inr (by linarith [(min_le_left (min e₁ e₂) 1).trans (min_le_right _ _)])) κ hκ hκ1
    rwa [lowTerm_eq_zero (hP.mono fun q hq => by linarith [min_le_right (min e₁ e₂) 1]), add_zero] at this

lemma highTerm_single {q : Icc (1 : ℝ) 3} (hq : 2 ≤ (q : ℝ)) (H : ℝ) :
    highTerm (ExpLaw.single q) H = dPlus H * ((3 - q) * H ^ (3 - (q : ℝ))) := by
  rw [highTerm]
  have : (ExpLaw.single q).law.restrict (Ici 2) = (ExpLaw.single q).law :=
    Measure.restrict_eq_self_of_ae_mem ((ae_dirac_iff (p := fun x => x ∈ Ici (2 : ℝ)) measurableSet_Ici).2 hq)
  rw [this, ExpLaw.single, integral_dirac]

lemma integrable_highInt (P : ExpLaw) (hH : 0 < H) : Integrable (fun q : ℝ => (3 - q) * H ^ (3 - q)) P.law := by
  have hc : Continuous fun q : ℝ => (3 - q) * H ^ (3 - q) :=
    (continuous_const.sub continuous_id).mul ((Real.continuous_const_rpow hH.ne').comp (by fun_prop))
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (1 : ℝ) 3) hc.continuousOn
  exact Integrable.of_bound hc.aestronglyMeasurable C (P.mem.mono hC)

lemma highTerm_mix (P Q : ExpLaw) (t : Icc (0 : ℝ) 1) (hH : 0 < H) :
    highTerm (P.mix Q t) H = (1 - t) * highTerm P H + t * highTerm Q H := by
  have iP := (integrable_highInt P hH).integrableOn (s := Ici 2)
  have iQ := (integrable_highInt Q hH).integrableOn (s := Ici 2)
  rw [highTerm, highTerm, highTerm, ExpLaw.mix, Measure.restrict_add, Measure.restrict_smul, Measure.restrict_smul,
    integral_add_measure (iP.smul_measure ENNReal.ofReal_ne_top) (iQ.smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal (by linarith [t.2.2]), ENNReal.toReal_ofReal t.2.1,
    smul_eq_mul, smul_eq_mul]
  ring

/-- The weight one half. -/
noncomputable def halfWeight : Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩

/-- The point mass at the exponent `3 - t`. -/
noncomputable def pointLaw (t : ℝ) : ExpLaw := ExpLaw.single (expProj (3 - t))

/-- The two exponents `3 - t / 2` and `3 - 3 t / 2` with equal weights. The mean exponent is `3 - t`. -/
noncomputable def pairLaw (t : ℝ) : ExpLaw :=
  (ExpLaw.single (expProj (3 - t / 2))).mix (ExpLaw.single (expProj (3 - 3 * t / 2))) halfWeight

/-- The ratio for which the rectangle has the quotient `exp (1 / t²)` of the sides. -/
noncomputable def expRatio (t : ℝ) : ℝ := (√(1 + Real.exp (1 / t ^ 2) ^ 2))⁻¹

lemma integral_pointLaw {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : ∫ q, q ∂(pointLaw t).law = 3 - t := by
  rw [pointLaw, ExpLaw.single, integral_dirac, expProj_eq ⟨by linarith [ht.2], by linarith [ht.1]⟩]

/-- The two laws have the same mean exponent. -/
lemma integral_pairLaw {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : ∫ q, q ∂(pairLaw t).law = 3 - t := by
  have i : ∀ q : Icc (1 : ℝ) 3, Integrable (fun x : ℝ => x) (ExpLaw.single q).law := fun q => integrable_dirac (by simp)
  rw [pairLaw, ExpLaw.mix, integral_add_measure ((i _).smul_measure ENNReal.ofReal_ne_top) ((i _).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, ExpLaw.single, ExpLaw.single, integral_dirac, integral_dirac,
    expProj_eq ⟨by linarith [ht.2], by linarith [ht.1]⟩, expProj_eq ⟨by linarith [ht.2], by linarith [ht.1]⟩,
    ENNReal.toReal_ofReal (by norm_num [halfWeight]), ENNReal.toReal_ofReal (by norm_num [halfWeight])]
  simp only [halfWeight, smul_eq_mul]; ring

lemma sideRatio_expRatio (t : ℝ) : sideRatio (expRatio t) = Real.exp (1 / t ^ 2) := by
  rw [sideRatio, expRatio, inv_inv, Real.sq_sqrt (by positivity), add_sub_cancel_left, Real.sqrt_sq (Real.exp_pos _).le]

lemma expRatio_pos (t : ℝ) : 0 < expRatio t := by unfold expRatio; positivity

lemma expRatio_lt {t : ℝ} (ht : 0 < t) : expRatio t < 1 / √2 := by
  rw [expRatio, one_div (√2)]
  refine inv_strictAnti₀ (by positivity) (Real.sqrt_lt_sqrt zero_le_two ?_)
  have : 1 < Real.exp (1 / t ^ 2) := Real.one_lt_exp_iff.2 (one_div_pos.2 (pow_pos ht 2))
  nlinarith

lemma tendsto_div_of_rel {α : Type*} {l : Filter α} {x a : α → ℝ} (ha : ∀ᶠ i in l, 0 < a i)
    (h : ∀ ε > (0 : ℝ), ∀ᶠ i in l, (1 - ε) * a i ≤ x i ∧ x i ≤ (1 + ε) * a i) : Tendsto (fun i => x i / a i) l (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [ha, h (ε / 2) (by positivity)] with i h0 h1
  rw [Real.dist_eq, abs_lt]
  have e1 : 1 - ε / 2 ≤ x i / a i := (le_div_iff₀ h0).2 h1.1
  have e2 : x i / a i ≤ 1 + ε / 2 := (div_le_iff₀ h0).2 h1.2
  constructor <;> linarith

/-- **The quotient of the best constants of two laws with the same mean exponent.** -/
theorem tendsto_pair_div_point (hBM : ∀ q ∈ Icc (1 : ℝ) 3, LogBrunnMinkowski q) (h4 : VolumeLogBrunnMinkowski 4) :
    Tendsto (fun t : ℝ => bestConst (pairLaw t) (expRatio t) / bestConst (pointLaw t) (expRatio t) /
      (1 / 4 * Real.exp (-(1 / (2 * t))) + 3 / 4 * Real.exp (1 / (2 * t)))) (𝓝[>] 0) (𝓝 1) := by
  have small : ∀ e₀ > (0 : ℝ), ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ t ≤ 1 / 2 ∧ 3 * t / 2 ≤ e₀ := fun e₀ he => by
    filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < min (1 / 2) (e₀ / 2) by positivity)] with t ht
    exact ⟨ht.1, ht.2.trans (min_le_left _ _), by linarith [ht.2.trans (min_le_right _ _)]⟩
  have aeSingle : ∀ (q : Icc (1 : ℝ) 3) (a : ℝ), a ≤ (q : ℝ) → ∀ᵐ x ∂(ExpLaw.single q).law, a ≤ x := fun q a h =>
    (ae_dirac_iff (p := fun x => a ≤ x) measurableSet_Ici).2 h
  -- the principal terms
  have eP : ∀ t : ℝ, 0 < t → t ≤ 1 / 2 → highTerm (pointLaw t) (sideRatio (expRatio t)) =
      dPlus (Real.exp (1 / t ^ 2)) * (t * Real.exp (1 / t)) := fun t h0 h1 => by
    have e := expProj_eq (q := 3 - t) ⟨by linarith, by linarith⟩
    rw [pointLaw, highTerm_single (by rw [e]; linarith), e, sideRatio_expRatio, ← Real.exp_mul]
    congr 3 <;> [ring; (field_simp; ring)]
  have eQ : ∀ t : ℝ, 0 < t → t ≤ 1 / 2 → highTerm (pairLaw t) (sideRatio (expRatio t)) =
      dPlus (Real.exp (1 / t ^ 2)) * (t * Real.exp (1 / t)) *
        (1 / 4 * Real.exp (-(1 / (2 * t))) + 3 / 4 * Real.exp (1 / (2 * t))) := fun t h0 h1 => by
    have e := expProj_eq (q := 3 - t / 2) ⟨by linarith, by linarith⟩
    have e' := expProj_eq (q := 3 - 3 * t / 2) ⟨by linarith, by linarith⟩
    have a1 : Real.exp (1 / t ^ 2) ^ (3 - (3 - t / 2)) = Real.exp (1 / t) * Real.exp (-(1 / (2 * t))) := by
      rw [← Real.exp_mul, ← Real.exp_add]; congr 1; field_simp; ring
    have a2 : Real.exp (1 / t ^ 2) ^ (3 - (3 - 3 * t / 2)) = Real.exp (1 / t) * Real.exp (1 / (2 * t)) := by
      rw [← Real.exp_mul, ← Real.exp_add]; congr 1; field_simp; ring
    rw [sideRatio_expRatio, pairLaw, highTerm_mix _ _ _ (Real.exp_pos _), highTerm_single (by rw [e]; linarith),
      highTerm_single (by rw [e']; linarith), e, e', a1, a2]
    simp only [halfWeight]; ring
  have pos : ∀ t : ℝ, 0 < t → 0 < dPlus (Real.exp (1 / t ^ 2)) * (t * Real.exp (1 / t)) := fun t h0 =>
    mul_pos (dPlus_pos (Real.exp_pos _)) (by positivity)
  have T1 : Tendsto (fun t : ℝ => bestConst (pointLaw t) (expRatio t) / highTerm (pointLaw t) (sideRatio (expRatio t)))
      (𝓝[>] 0) (𝓝 1) := by
    refine tendsto_div_of_rel ?_ fun ε hε => ?_
    · filter_upwards [small 1 one_pos] with t ht
      rw [eP t ht.1 ht.2.1]; exact pos t ht.1
    · obtain ⟨e₀, he, h⟩ := exists_bestConst_high hBM h4 hε
      filter_upwards [small e₀ he] with t ht
      refine h _ (aeSingle _ _ ?_) _ (expRatio_pos t) (expRatio_lt ht.1)
      rw [expProj_eq ⟨by linarith [ht.2.1], by linarith [ht.1]⟩]; linarith [ht.1, ht.2.2]
  have T2 : Tendsto (fun t : ℝ => bestConst (pairLaw t) (expRatio t) / highTerm (pairLaw t) (sideRatio (expRatio t)))
      (𝓝[>] 0) (𝓝 1) := by
    refine tendsto_div_of_rel ?_ fun ε hε => ?_
    · filter_upwards [small 1 one_pos] with t ht
      rw [eQ t ht.1 ht.2.1]; exact mul_pos (pos t ht.1) (by positivity)
    · obtain ⟨e₀, he, h⟩ := exists_bestConst_high hBM h4 hε
      filter_upwards [small e₀ he] with t ht
      refine h _ (ae_add_measure_iff.2 ⟨Measure.ae_smul_measure (aeSingle _ _ ?_) _, Measure.ae_smul_measure (aeSingle _ _ ?_) _⟩) _
        (expRatio_pos t) (expRatio_lt ht.1)
      · rw [expProj_eq ⟨by linarith [ht.2.1], by linarith [ht.1]⟩]; linarith [ht.1, ht.2.2]
      · rw [expProj_eq ⟨by linarith [ht.2.1], by linarith [ht.1]⟩]; linarith [ht.1, ht.2.2]
  have T := T2.div T1 one_ne_zero
  rw [div_one] at T
  refine T.congr' ?_
  filter_upwards [small 1 one_pos] with t ht
  have p := pos t ht.1
  have p2 : 0 < 1 / 4 * Real.exp (-(1 / (2 * t))) + 3 / 4 * Real.exp (1 / (2 * t)) := by positivity
  simp only [Pi.div_apply]
  rw [eP t ht.1 ht.2.1, eQ t ht.1 ht.2.1]
  set a := dPlus (Real.exp (1 / t ^ 2)) * (t * Real.exp (1 / t))
  set b := 1 / 4 * Real.exp (-(1 / (2 * t))) + 3 / 4 * Real.exp (1 / (2 * t))
  rw [div_div_div_eq, div_div, ← mul_div_mul_right (bestConst (pairLaw t) (expRatio t)) _ p.ne']
  congr 1; ring

/-- **The mean exponent does not determine the best constant up to a bounded factor.** -/
theorem tendsto_pair_div_point_atTop (hBM : ∀ q ∈ Icc (1 : ℝ) 3, LogBrunnMinkowski q) (h4 : VolumeLogBrunnMinkowski 4) :
    Tendsto (fun t : ℝ => bestConst (pairLaw t) (expRatio t) / bestConst (pointLaw t) (expRatio t)) (𝓝[>] 0) atTop := by
  have h1 : Tendsto (fun t : ℝ => 1 / 4 * Real.exp (-(1 / (2 * t))) + 3 / 4 * Real.exp (1 / (2 * t))) (𝓝[>] 0) atTop := by
    have h2 : Tendsto (fun t : ℝ => 3 / 4 * Real.exp (1 / (2 * t))) (𝓝[>] 0) atTop := by
      refine (Real.tendsto_exp_atTop.comp ?_).const_mul_atTop (by norm_num)
      have := (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).const_mul_atTop (show (0 : ℝ) < 1 / 2 by norm_num)
      refine this.congr fun t => ?_
      rw [one_div, one_div, mul_inv]
    refine tendsto_atTop_mono (fun t => ?_) h2
    have := Real.exp_pos (-(1 / (2 * t)))
    linarith
  refine ((tendsto_pair_div_point hBM h4).pos_mul_atTop one_pos h1).congr fun t => ?_
  exact div_mul_cancel₀ _ (by positivity)

end InverseConstants
