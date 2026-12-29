/-
Copyright (c) 2026 YK-math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: YK-math
-/
module

public import InverseConstants.BoxLow
public import InverseConstants.BoxUpper

@[expose] public section

/-!
# The upper bound for laws near the two ends

For a law of the exponent that is carried by two short intervals at the ends `1` and `3` the best constant is at most the sum of the
two explicit principal terms, up to a factor that tends to one with the length of the intervals, uniformly in the law and in the ratio.
-/

open Set Filter Topology MeasureTheory

namespace InverseConstants

variable {q x κ : ℝ}

/-- The ratio of the sides of the most elongated rectangle of the class. -/
noncomputable def sideRatio (κ : ℝ) : ℝ := √(κ⁻¹ ^ 2 - 1)

lemma exp_logRatio_eq (hκ : 0 < κ) (h : κ < 1 / √2) : Real.exp (logRatio κ) = sideRatio κ := by
  have h1 := (exp_logRatio hκ h).1
  have h2 : 0 < κ⁻¹ ^ 2 - 1 := h1 ▸ Real.exp_pos _
  rw [logRatio, sideRatio, ← Real.log_sqrt h2.le, Real.exp_log (Real.sqrt_pos.2 h2)]

/-- The principal term of the exponents near `3`, where `H` is the ratio of the sides. -/
noncomputable def highTerm (P : ExpLaw) (H : ℝ) : ℝ := dPlus H * ∫ q in Ici 2, (3 - q) * H ^ (3 - q) ∂P.law

/-- The principal term of the exponents near `1`, where `H` is the ratio of the sides. -/
noncomputable def lowTerm (P : ExpLaw) (H : ℝ) : ℝ := dMinus H * ∫ q in Iio 2, (H ^ (q - 1) - 1) / Real.log H ∂P.law

lemma dMinus_exp_pos (x : ℝ) : 0 < dMinus (Real.exp x) := by
  rw [dMinus_exp]; have := baseInt_pos x; have := Real.pi_pos; positivity

lemma dPlus_exp_nonneg (x : ℝ) : 0 ≤ dPlus (Real.exp x) := by
  have := integral_nonneg (μ := volume) fun u : ℝ => mul_nonneg (one_div_nonneg.2 (sq_nonneg (Real.cosh u))) (profile_two_nonneg (x + u))
  rw [integral_sech_profile] at this
  linarith

lemma exists_boxCurv_high_le {ε : ℝ} (hε : 0 < ε) : ∃ b₀ > 0, ∀ b, 0 ≤ b → b ≤ b₀ → ∀ x ≥ 0,
    boxCurv (2 - 2 * b) x ≤ (1 + ε) * (2 * b * Real.exp (2 * b * x) * dPlus (Real.exp x)) := by
  have t : ∀ᶠ b : ℝ in 𝓝 0, 4 * 2 ^ b / (2 - b) ^ 2 < 1 + ε := by
    have c : ContinuousAt (fun b : ℝ => 4 * (2 : ℝ) ^ b / (2 - b) ^ 2) 0 := by
      have : Continuous fun a : ℝ => (2 : ℝ) ^ a := Real.continuous_const_rpow two_ne_zero
      exact ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
    refine c.eventually_lt continuousAt_const ?_
    norm_num; linarith
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.1 t
  refine ⟨min (r / 2) 1, by positivity, fun b hb hle x hx => ?_⟩
  have hbr : b < r := by linarith [hle.trans (min_le_left _ _)]
  have h1 := h (y := b) (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hb]; exact hbr)
  have := dPlus_exp_nonneg x
  exact (boxCurv_high_le ⟨hb, hle.trans (min_le_right _ _)⟩ hx).trans (mul_le_mul_of_nonneg_right h1.le (by positivity))

/-- The averaged second variation at a rectangle, for a law near the two ends. -/
lemma exists_boxAvg_le {ε : ℝ} (hε : 0 < ε) : ∃ e₀ > 0, ∀ P : ExpLaw, (∀ᵐ q ∂P.law, q ≤ 1 + e₀ ∨ 3 - e₀ ≤ q) → ∀ x > 0,
    boxAvg P x ≤ (1 + ε) * (highTerm P (Real.exp x) + lowTerm P (Real.exp x)) := by
  obtain ⟨b₀, hb0, hb⟩ := exists_boxCurv_high_le hε
  obtain ⟨a₀, ha0, ha⟩ := exists_boxCurv_low_le hε
  refine ⟨min (min a₀ b₀) (1 / 2), by positivity, fun P hP x hx => ?_⟩
  set e₀ := min (min a₀ b₀) (1 / 2) with he
  have k1 : e₀ ≤ a₀ := (min_le_left _ _).trans (min_le_left _ _)
  have k2 : e₀ ≤ b₀ := (min_le_left _ _).trans (min_le_right _ _)
  have k3 : e₀ ≤ 1 / 2 := min_le_right _ _
  have i1 : Integrable (fun q => (3 - q) * Real.exp x ^ (3 - q)) P.law := by
    refine integrable_of_continuousOn P.mem (Continuous.continuousOn ?_)
    have : Continuous fun a : ℝ => Real.exp x ^ a := Real.continuous_const_rpow (Real.exp_pos _).ne'
    fun_prop
  have i2 : Integrable (fun q => (Real.exp x ^ (q - 1) - 1) / Real.log (Real.exp x)) P.law := by
    refine integrable_of_continuousOn P.mem (Continuous.continuousOn ?_)
    have : Continuous fun a : ℝ => Real.exp x ^ a := Real.continuous_const_rpow (Real.exp_pos _).ne'
    exact ((this.comp (by fun_prop)).sub continuous_const).div_const _
  have ib := integrable_boxCurv P x
  have h1 : ∫ q in Ici 2, boxCurv (q - 1) x ∂P.law ≤ (1 + ε) * highTerm P (Real.exp x) := by
    rw [highTerm, ← integral_const_mul, ← integral_const_mul]
    refine setIntegral_mono_on_ae ib.integrableOn ((i1.const_mul _).const_mul _).integrableOn measurableSet_Ici ?_
    filter_upwards [hP, P.mem] with q hq hm hq2
    have hq2' : 2 ≤ q := hq2
    have hq3 : 3 - e₀ ≤ q := hq.resolve_left (by linarith)
    have := hb ((3 - q) / 2) (by linarith [hm.2]) (by linarith) x hx.le
    rw [show 2 - 2 * ((3 - q) / 2) = q - 1 by ring, show 2 * ((3 - q) / 2) = 3 - q by ring] at this
    refine this.trans (le_of_eq ?_)
    rw [← Real.exp_mul, mul_comm x]; ring
  have h2 : ∫ q in Iio 2, boxCurv (q - 1) x ∂P.law ≤ (1 + ε) * lowTerm P (Real.exp x) := by
    rw [lowTerm, ← integral_const_mul, ← integral_const_mul]
    refine setIntegral_mono_on_ae ib.integrableOn ((i2.const_mul _).const_mul _).integrableOn measurableSet_Iio ?_
    filter_upwards [hP, P.mem] with q hq hm hq2
    have hq2' : q < 2 := hq2
    have hq3 : q ≤ 1 + e₀ := hq.resolve_right (by linarith)
    rw [Real.log_exp, ← Real.exp_mul, mul_comm x]
    rcases hm.1.eq_or_lt with rfl | h1
    · have := (le_abs_self _).trans (abs_boxCurv_le (p := 1 - 1) ⟨by norm_num, by norm_num⟩ x)
      simpa using this
    · have := ha ((q - 1) / 2) (by linarith) (by linarith) x hx
      rwa [show 2 * ((q - 1) / 2) = q - 1 by ring] at this
  rw [boxAvg, ← integral_add_compl (s := Ici (2 : ℝ)) measurableSet_Ici ib, compl_Ici]
  linarith

/-- **The upper bound near the two ends.** The factor `1 + ε` does not depend on the law or on the ratio. -/
theorem exists_bestConst_ends_le (hBM : ∀ q ∈ Icc (1 : ℝ) 3, LogBrunnMinkowski q) {ε : ℝ} (hε : 0 < ε) :
    ∃ e₀ > 0, ∀ P : ExpLaw, (∀ᵐ q ∂P.law, q ≤ 1 + e₀ ∨ 3 - e₀ ≤ q) → ∀ κ, 0 < κ → κ < 1 / √2 →
      bestConst P κ ≤ (1 + ε) * (highTerm P (sideRatio κ) + lowTerm P (sideRatio κ)) := by
  obtain ⟨e₀, he, h⟩ := exists_boxAvg_le hε
  refine ⟨e₀, he, fun P hP κ hκ h' => ?_⟩
  rw [← exp_logRatio_eq hκ h']
  exact (bestConst_le_boxAvg hBM P hκ h').trans (h P hP _ (exp_logRatio hκ h').2)

end InverseConstants
