/-
Copyright (c) 2026 YK-math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: YK-math
-/
module

public import InverseConstants.LowUniform

/-!
# The mean exponent at the lower end

Two laws near the exponent one with the same mean exponent can have best constants of different orders.
-/

@[expose] public section

open Set Filter Topology MeasureTheory

namespace InverseConstants

variable {H : ℝ}

lemma lowTerm_single {q : Icc (1 : ℝ) 3} (hq : (q : ℝ) < 2) (H : ℝ) :
    lowTerm (ExpLaw.single q) H = dMinus H * ((H ^ ((q : ℝ) - 1) - 1) / Real.log H) := by
  rw [lowTerm]
  have : (ExpLaw.single q).law.restrict (Iio 2) = (ExpLaw.single q).law :=
    Measure.restrict_eq_self_of_ae_mem ((ae_dirac_iff (p := fun x => x ∈ Iio (2 : ℝ)) measurableSet_Iio).2 hq)
  rw [this, ExpLaw.single, integral_dirac]

lemma highTerm_eq_zero {P : ExpLaw} (hP : ∀ᵐ q ∂P.law, q < 2) (H : ℝ) : highTerm P H = 0 := by
  have : P.law (Ici 2) = 0 := by
    refine measure_mono_null (fun q hq => ?_) (ae_iff.1 hP)
    exact not_lt.2 hq
  rw [highTerm, Measure.restrict_eq_zero.2 this, integral_zero_measure, mul_zero]

lemma integrable_lowTerm (P : ExpLaw) (hH : 0 < H) : Integrable (fun q : ℝ => (H ^ (q - 1) - 1) / Real.log H) P.law := by
  have hc : Continuous fun q : ℝ => (H ^ (q - 1) - 1) / Real.log H :=
    (((Real.continuous_const_rpow hH.ne').comp (by fun_prop)).sub continuous_const).div_const _
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (1 : ℝ) 3) hc.continuousOn
  exact Integrable.of_bound hc.aestronglyMeasurable C (P.mem.mono hC)

lemma lowTerm_mix (P Q : ExpLaw) (t : Icc (0 : ℝ) 1) (hH : 0 < H) :
    lowTerm (P.mix Q t) H = (1 - t) * lowTerm P H + t * lowTerm Q H := by
  have iP := (integrable_lowTerm P hH).integrableOn (s := Iio 2)
  have iQ := (integrable_lowTerm Q hH).integrableOn (s := Iio 2)
  rw [lowTerm, lowTerm, lowTerm, ExpLaw.mix, Measure.restrict_add, Measure.restrict_smul, Measure.restrict_smul,
    integral_add_measure (iP.smul_measure ENNReal.ofReal_ne_top) (iQ.smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal (by linarith [t.2.2]), ENNReal.toReal_ofReal t.2.1,
    smul_eq_mul, smul_eq_mul]
  ring

/-- The point mass at the exponent `1 + t`. -/
noncomputable def lowPointLaw (t : ℝ) : ExpLaw := ExpLaw.single (expProj (1 + t))

/-- The two exponents `1 + t / 2` and `1 + 3 t / 2` with equal weights. The mean exponent is `1 + t`. -/
noncomputable def lowPairLaw (t : ℝ) : ExpLaw :=
  (ExpLaw.single (expProj (1 + t / 2))).mix (ExpLaw.single (expProj (1 + 3 * t / 2))) halfWeight

lemma integral_lowPointLaw {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : ∫ q, q ∂(lowPointLaw t).law = 1 + t := by
  rw [lowPointLaw, ExpLaw.single, integral_dirac, expProj_eq ⟨by linarith [ht.1], by linarith [ht.2]⟩]

/-- The two laws have the same mean exponent. -/
lemma integral_lowPairLaw {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : ∫ q, q ∂(lowPairLaw t).law = 1 + t := by
  have i : ∀ q : Icc (1 : ℝ) 3, Integrable (fun x : ℝ => x) (ExpLaw.single q).law := fun q => integrable_dirac (by simp)
  rw [lowPairLaw, ExpLaw.mix, integral_add_measure ((i _).smul_measure ENNReal.ofReal_ne_top)
      ((i _).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, ExpLaw.single, ExpLaw.single, integral_dirac, integral_dirac,
    expProj_eq ⟨by linarith [ht.1], by linarith [ht.2]⟩, expProj_eq ⟨by linarith [ht.1], by linarith [ht.2]⟩,
    ENNReal.toReal_ofReal (by norm_num [halfWeight]), ENNReal.toReal_ofReal (by norm_num [halfWeight])]
  simp only [halfWeight, smul_eq_mul]; ring

/-- The factor between the principal terms of the two laws. -/
noncomputable def lowGain (t : ℝ) : ℝ :=
  (Real.exp (1 / (2 * t)) ^ 2 + Real.exp (1 / (2 * t)) + 2) / (2 * (Real.exp (1 / (2 * t)) + 1))

lemma lowTerm_point {t : ℝ} (h0 : 0 < t) (h1 : t ≤ 1 / 2) : lowTerm (lowPointLaw t) (sideRatio (expRatio t)) =
    dMinus (Real.exp (1 / t ^ 2)) * (t ^ 2 * (Real.exp (1 / t) - 1)) := by
  have e := expProj_eq (q := 1 + t) ⟨by linarith, by linarith⟩
  rw [lowPointLaw, lowTerm_single (by rw [e]; linarith), e, sideRatio_expRatio, ← Real.exp_mul, Real.log_exp,
    show 1 / t ^ 2 * (1 + t - 1) = 1 / t by field_simp; ring]
  field_simp

lemma lowTerm_point_pos {t : ℝ} (h0 : 0 < t) (h1 : t ≤ 1 / 2) : 0 < lowTerm (lowPointLaw t) (sideRatio (expRatio t)) := by
  rw [lowTerm_point h0 h1]
  exact mul_pos (dMinus_exp_pos _) (mul_pos (by positivity) (by linarith [Real.one_lt_exp_iff.2 (one_div_pos.2 h0)]))

lemma lowTerm_pair {t : ℝ} (h0 : 0 < t) (h1 : t ≤ 1 / 2) : lowTerm (lowPairLaw t) (sideRatio (expRatio t)) =
    lowTerm (lowPointLaw t) (sideRatio (expRatio t)) * lowGain t := by
  have e := expProj_eq (q := 1 + t / 2) ⟨by linarith, by linarith⟩
  have e' := expProj_eq (q := 1 + 3 * t / 2) ⟨by linarith, by linarith⟩
  rw [lowTerm_point h0 h1, sideRatio_expRatio, lowPairLaw, lowTerm_mix _ _ _ (Real.exp_pos _), lowTerm_single (by rw [e]; linarith),
    lowTerm_single (by rw [e']; linarith), e, e', Real.log_exp, ← Real.exp_mul, ← Real.exp_mul, lowGain,
    show 1 / t ^ 2 * (1 + t / 2 - 1) = 1 / (2 * t) by field_simp; ring,
    show 1 / t ^ 2 * (1 + 3 * t / 2 - 1) = 1 / (2 * t) + (1 / (2 * t) + 1 / (2 * t)) by field_simp; ring,
    show 1 / t = 1 / (2 * t) + 1 / (2 * t) by field_simp; ring, Real.exp_add, Real.exp_add]
  have := Real.exp_pos (1 / (2 * t))
  simp only [halfWeight]
  field_simp
  ring

lemma tendsto_exp_inv_atTop : Tendsto (fun t : ℝ => Real.exp (1 / (2 * t))) (𝓝[>] 0) atTop := by
  refine Real.tendsto_exp_atTop.comp ?_
  have := (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).const_mul_atTop (show (0 : ℝ) < 1 / 2 by norm_num)
  refine this.congr fun t => ?_
  rw [one_div, one_div, mul_inv]

lemma half_le_lowGain (t : ℝ) : 1 / 2 * Real.exp (1 / (2 * t)) ≤ lowGain t := by
  have := Real.exp_pos (1 / (2 * t))
  rw [lowGain, le_div_iff₀ (by positivity)]; nlinarith

/-- **The mean exponent does not determine the best constant up to a bounded factor at the lower end.** The two laws have the same mean
exponent and both concentrate at the exponent one. -/
theorem tendsto_lowPair_div_point_atTop (hBM : ∀ q ∈ Icc (1 : ℝ) 3, LogBrunnMinkowski q) (h4 : VolumeLogBrunnMinkowski 4) :
    Tendsto (fun t : ℝ => bestConst (lowPairLaw t) (expRatio t) / bestConst (lowPointLaw t) (expRatio t)) (𝓝[>] 0) atTop := by
  obtain ⟨a, ha, e₀, he₀, h⟩ := exists_bestConst_ends_order hBM h4
  have aeSingle : ∀ (q : Icc (1 : ℝ) 3) (a : ℝ), (q : ℝ) ≤ a → ∀ᵐ x ∂(ExpLaw.single q).law, x ≤ a := fun q a h =>
    (ae_dirac_iff (p := fun x => x ≤ a) measurableSet_Iic).2 h
  refine tendsto_atTop_mono' _ ?_ (tendsto_exp_inv_atTop.const_mul_atTop (show 0 < a / 4 by positivity))
  filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < min (1 / 2) (e₀ / 2) by positivity)] with t ht
  have t0 : 0 < t := ht.1
  have t1 : t ≤ 1 / 2 := ht.2.trans (min_le_left _ _)
  have t2 : 3 * t / 2 ≤ e₀ := by linarith [ht.2.trans (min_le_right _ _)]
  have k1 : ∀ s : ℝ, 0 ≤ s → s ≤ 3 * t / 2 → ∀ᵐ x ∂(ExpLaw.single (expProj (1 + s))).law, x ≤ 1 + 3 * t / 2 := fun s h0 h1 =>
    aeSingle _ _ (by rw [expProj_eq ⟨by linarith, by linarith⟩]; linarith)
  have a1 : ∀ᵐ x ∂(lowPointLaw t).law, x ≤ 1 + 3 * t / 2 := k1 t t0.le (by linarith)
  have a2 : ∀ᵐ x ∂(lowPairLaw t).law, x ≤ 1 + 3 * t / 2 := ae_add_measure_iff.2
    ⟨Measure.ae_smul_measure (k1 _ (by linarith) (by linarith)) _, Measure.ae_smul_measure (k1 _ (by linarith) le_rfl) _⟩
  have r1 := (h _ (a1.mono fun x hx => Or.inl (by linarith)) _ (expRatio_pos t) (expRatio_lt t0))
  have r2 := (h _ (a2.mono fun x hx => Or.inl (by linarith)) _ (expRatio_pos t) (expRatio_lt t0)).1
  rw [highTerm_eq_zero (a1.mono fun x hx => by linarith), zero_add] at r1
  rw [highTerm_eq_zero (a2.mono fun x hx => by linarith), zero_add, lowTerm_pair t0 t1] at r2
  have p := lowTerm_point_pos t0 t1
  set x := lowTerm (lowPointLaw t) (sideRatio (expRatio t))
  have b0 : 0 < bestConst (lowPointLaw t) (expRatio t) := lt_of_lt_of_le (by positivity) r1.1
  rw [le_div_iff₀ b0]
  calc _ ≤ a / 4 * Real.exp (1 / (2 * t)) * (2 * x) := mul_le_mul_of_nonneg_left r1.2 (by positivity)
    _ = a * (x * (1 / 2 * Real.exp (1 / (2 * t)))) := by ring
    _ ≤ _ := le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (half_le_lowGain t) p.le) ha.le) r2

end InverseConstants
