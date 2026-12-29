/-
Copyright (c) 2026 YK-math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: YK-math
-/
module

public import InverseConstants.RayMix

/-!
# The weights of the directions

The integrals of the weight of the directions which appears in the logarithmic chord integral of a thin polygon.
-/

@[expose] public section

open Set Filter Topology MeasureTheory intervalIntegral
open scoped ENNReal

namespace InverseConstants

variable {w e ω ρ r₀ K l : ℝ} {G : ℝ → ℝ}

/-- The weight of the directions. -/
noncomputable def wQ (w e ρ : ℝ) : ℝ := √(ρ ^ 2 + w ^ 2) ^ (-(2 - e))

/-- The integral of the weight for the unit scale. -/
noncomputable def wI (e : ℝ) : ℝ := ∫ t, wQ 1 e t

/-- The logarithmic part of the weight. -/
noncomputable def wA (w e ω : ℝ) : ℝ := ∫ ρ in (0 : ℝ)..ω, ρ * wQ w e ρ

lemma wQ_nonneg : 0 ≤ wQ w e ρ := by unfold wQ; positivity

lemma wQ_arg_pos (hw : 0 < w) (ρ : ℝ) : 0 < ρ ^ 2 + w ^ 2 := by positivity

lemma continuous_wQ (hw : 0 < w) : Continuous (wQ w e) := by
  unfold wQ
  exact Continuous.rpow_const (by fun_prop) fun ρ => Or.inl (Real.sqrt_pos.2 (wQ_arg_pos hw ρ)).ne'

lemma wQ_neg (ρ : ℝ) : wQ w e (-ρ) = wQ w e ρ := by unfold wQ; rw [neg_sq]

lemma wQ_one_le {e' : ℝ} (h : e ≤ e') (ρ : ℝ) : wQ 1 e ρ ≤ wQ 1 e' ρ := by
  unfold wQ
  exact Real.rpow_le_rpow_of_exponent_le (Real.one_le_sqrt.2 (by nlinarith [sq_nonneg ρ])) (by linarith)

lemma wQ_scale (hw : 0 < w) (t : ℝ) : wQ w e (w * t) = w ^ (-(2 - e)) * wQ 1 e t := by
  unfold wQ
  rw [show (w * t) ^ 2 + w ^ 2 = w ^ 2 * (t ^ 2 + 1 ^ 2) by ring, Real.sqrt_mul (sq_nonneg w), Real.sqrt_sq hw.le, Real.mul_rpow hw.le (Real.sqrt_nonneg _)]

lemma integrable_wQ_one (he : e < 1) : Integrable (wQ 1 e) := by
  have h := integrable_rpow_neg_one_add_norm_sq (E := ℝ) (μ := volume) (r := 2 - e) (by simp; linarith)
  refine h.congr (ae_of_all _ fun t => ?_)
  simp only [wQ]
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity), Real.norm_eq_abs, sq_abs]
  congr 1 <;> ring

lemma integrable_wQ (hw : 0 < w) (he : e < 1) : Integrable (wQ w e) := by
  have := ((integrable_wQ_one he).const_mul (w ^ (-(2 - e)))).comp_div hw.ne'
  refine this.congr (ae_of_all _ fun t => ?_)
  simp only
  rw [← wQ_scale hw, mul_div_cancel₀ _ hw.ne']

lemma integral_wQ (hw : 0 < w) : ∫ ρ, wQ w e ρ = w ^ (-(1 - e)) * wI e := by
  have h := Measure.integral_comp_mul_left (wQ w e) w
  simp only [wQ_scale hw] at h
  rw [MeasureTheory.integral_const_mul, abs_of_pos (inv_pos.2 hw), smul_eq_mul] at h
  rw [show -(1 - e) = -(2 - e) + 1 by ring, Real.rpow_add hw, Real.rpow_one, wI, mul_right_comm, h]
  field_simp

lemma wI_mono {e' : ℝ} (h : e ≤ e') (he : e' < 1) : wI e ≤ wI e' :=
  integral_mono (integrable_wQ_one (h.trans_lt he)) (integrable_wQ_one he) fun t => wQ_one_le h t

lemma wI_zero : wI 0 = Real.pi := by
  rw [← integral_univ_inv_one_add_sq]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp only [wQ]
  rw [sub_zero, Real.rpow_neg (Real.sqrt_nonneg _), Real.rpow_two, Real.sq_sqrt (by positivity)]
  congr 1; ring

lemma wI_pos (he : e < 1) : 0 < wI e := by
  refine (integral_pos_iff_support_of_nonneg (fun t => wQ_nonneg) (integrable_wQ_one he)).2 ?_
  rw [show Function.support (wQ 1 e) = univ from eq_univ_of_forall fun t => ne_of_gt (Real.rpow_pos_of_pos (Real.sqrt_pos.2 (by positivity)) _)]
  simp

lemma tendsto_wI : Tendsto wI (𝓝[>] 0) (𝓝 Real.pi) := by
  rw [← wI_zero]
  refine tendsto_integral_filter_of_dominated_convergence (wQ 1 (1 / 2)) (Eventually.of_forall fun e => (continuous_wQ one_pos).aestronglyMeasurable) ?_
    (integrable_wQ_one (by norm_num)) (ae_of_all _ fun t => ?_)
  · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with e he
    exact ae_of_all _ fun t => by rw [Real.norm_of_nonneg wQ_nonneg]; exact wQ_one_le he.2.le t
  · unfold wQ
    have : ContinuousAt (fun e : ℝ => √(t ^ 2 + 1 ^ 2) ^ (-(2 - e))) 0 :=
      ContinuousAt.rpow continuousAt_const (by fun_prop) (Or.inl (Real.sqrt_pos.2 (by positivity)).ne')
    exact this.tendsto.mono_left nhdsWithin_le_nhds

/-! ### The logarithmic part -/

lemma wA_eq (hw : 0 < w) (he : 0 < e) : wA w e ω = (√(ω ^ 2 + w ^ 2) ^ e - w ^ e) / e := by
  have hd : ∀ ρ ∈ uIcc 0 ω, HasDerivAt (fun ρ => √(ρ ^ 2 + w ^ 2) ^ e / e) (ρ * wQ w e ρ) ρ := fun ρ _ => by
    have p := wQ_arg_pos hw ρ
    have s := Real.sqrt_pos.2 p
    have h1 : HasDerivAt (fun ρ : ℝ => ρ ^ 2 + w ^ 2) (2 * ρ) ρ := by simpa using (hasDerivAt_pow 2 ρ).add_const (w ^ 2)
    have h2 := ((h1.sqrt p.ne').rpow_const (p := e) (Or.inl s.ne')).div_const e
    refine h2.congr_deriv ?_
    rw [wQ, show -(2 - e) = e - 1 - 1 by ring, Real.rpow_sub_one s.ne' (e - 1)]
    field_simp
  rw [wA, integral_eq_sub_of_hasDerivAt hd ((continuous_id.mul (continuous_wQ hw)).intervalIntegrable _ _)]
  rw [zero_pow two_ne_zero, zero_add, Real.sqrt_sq hw.le]; ring

lemma wA_ge_sq (hw : 0 < w) (hw1 : w ≤ 1) (he : 0 < e) (he1 : e ≤ 1) (hω : 0 < ω) (hω1 : ω ≤ 1) : ω ^ 2 / 4 ≤ wA w e ω := by
  have h : ∫ ρ in (0 : ℝ)..ω, ρ * (1 / 2) = ω ^ 2 / 4 := by rw [intervalIntegral.integral_mul_const, integral_id]; ring
  rw [← h]
  refine integral_mono_on hω.le ((by fun_prop : Continuous fun ρ : ℝ => ρ * (1 / 2)).intervalIntegrable _ _)
    ((continuous_id.mul (continuous_wQ hw)).intervalIntegrable _ _) fun ρ hρ => ?_
  refine mul_le_mul_of_nonneg_left ?_ hρ.1
  have p := wQ_arg_pos hw ρ
  have h1 : √(ρ ^ 2 + w ^ 2) ≤ √2 := Real.sqrt_le_sqrt (by nlinarith [hρ.1, hρ.2])
  rw [wQ, Real.rpow_neg (Real.sqrt_nonneg _), one_div]
  refine inv_anti₀ (Real.rpow_pos_of_pos (Real.sqrt_pos.2 p) _) ?_
  refine (Real.rpow_le_rpow (Real.sqrt_nonneg _) h1 (by linarith)).trans ?_
  refine (Real.rpow_le_rpow_of_exponent_le (Real.one_le_sqrt.2 one_le_two) (by linarith : 2 - e ≤ 2)).trans_eq ?_
  rw [Real.rpow_two, Real.sq_sqrt zero_le_two]

/-- The lower bound for an integral with the weight, from the sums over the opposite directions. -/
lemma mul_wA_le (hw : 0 < w) (hω : 0 < ω) (G0 : ∀ r, 0 ≤ G r) (hG : Integrable fun r => wQ w e (r - r₀) * G r)
    (H : ∀ ρ, 0 ≤ ρ → ρ ≤ ω → K * ρ ≤ G (r₀ + ρ) + G (r₀ - ρ)) : K * wA w e ω ≤ ∫ r, wQ w e (r - r₀) * G r := by
  have i1 : Integrable fun ρ => wQ w e ρ * G (r₀ + ρ) := by simpa using hG.comp_add_left r₀
  have i2 : Integrable fun ρ => wQ w e ρ * G (r₀ - ρ) := by
    have := i1.comp_neg
    simpa [wQ_neg, ← sub_eq_add_neg] using this
  have e1 : ∫ r, wQ w e (r - r₀) * G r = ∫ ρ, wQ w e ρ * G (r₀ + ρ) := by
    rw [← integral_add_left_eq_self _ r₀]; simp
  have e2 : ∫ ρ in Iic (0 : ℝ), wQ w e ρ * G (r₀ + ρ) = ∫ ρ in Ioi (0 : ℝ), wQ w e ρ * G (r₀ - ρ) := by
    have := integral_comp_neg_Ioi (0 : ℝ) fun ρ => wQ w e ρ * G (r₀ + ρ)
    simp only [wQ_neg, ← sub_eq_add_neg, neg_zero] at this
    exact this.symm
  have e3 : ∫ ρ, wQ w e ρ * G (r₀ + ρ) = ∫ ρ in Ioi (0 : ℝ), (wQ w e ρ * G (r₀ - ρ) + wQ w e ρ * G (r₀ + ρ)) := by
    rw [integral_add i2.integrableOn i1.integrableOn, ← e2]
    have := integral_add_compl (measurableSet_Iic (a := (0 : ℝ))) i1
    rw [compl_Iic] at this
    exact this.symm
  rw [e1, e3, wA, ← intervalIntegral.integral_const_mul, integral_of_le hω.le]
  refine (setIntegral_mono_on ?_ ((i2.add i1).integrableOn (s := Ioc 0 ω)) measurableSet_Ioc fun ρ hρ => ?_).trans
    (setIntegral_mono_set (i2.add i1).integrableOn (ae_of_all _ fun ρ => add_nonneg (mul_nonneg wQ_nonneg (G0 _)) (mul_nonneg wQ_nonneg (G0 _)))
      (ae_of_all _ fun ρ hρ => hρ.1))
  · exact ((continuous_const.mul (continuous_id.mul (continuous_wQ hw))).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  · have := mul_le_mul_of_nonneg_left (H ρ hρ.1.le hρ.2) (wQ_nonneg (w := w) (e := e) (ρ := ρ))
    simp only [Pi.add_apply]
    linarith

/-- The constant of the first moment. -/
noncomputable def momConst (ω : ℝ) : ℝ := 2 + 4 / ω ^ 2 * ((1 + 1 / ω ^ 2) * wI (1 / 2))

lemma momConst_pos (hω : 0 < ω) : 0 < momConst ω := by
  have := wI_pos (e := 1 / 2) (by norm_num)
  unfold momConst; positivity

lemma wQ_le_far (hw : 0 < w) (hω : 0 < ω) (he : 0 < e) (he1 : e ≤ 1 / 2) (hρ : ω ≤ |ρ|) : wQ w e ρ ≤ (1 + 1 / ω ^ 2) * wQ 1 (1 / 2) ρ := by
  have hρ2 : ω ^ 2 ≤ ρ ^ 2 := by rw [← sq_abs ρ]; exact pow_le_pow_left₀ hω.le hρ 2
  have p : 0 < ρ ^ 2 + 1 ^ 2 := by positivity
  set N := 1 + 1 / ω ^ 2 with hN
  have N1 : 1 ≤ N := by rw [hN]; have : 0 < 1 / ω ^ 2 := by positivity
                        linarith
  have h1 : ρ ^ 2 + 1 ^ 2 ≤ N * (ρ ^ 2 + w ^ 2) := by
    have : 1 ≤ 1 / ω ^ 2 * ρ ^ 2 := by rw [one_div, inv_mul_eq_div, one_le_div (by positivity)]; exact hρ2
    have : 0 ≤ 1 / ω ^ 2 * w ^ 2 := by positivity
    rw [hN]; nlinarith [sq_nonneg w]
  have s1 := Real.sqrt_pos.2 p
  have s2 := Real.sqrt_pos.2 (wQ_arg_pos hw ρ)
  have h2 : √(ρ ^ 2 + 1 ^ 2) ≤ √N * √(ρ ^ 2 + w ^ 2) := by rw [← Real.sqrt_mul (by linarith)]; exact Real.sqrt_le_sqrt h1
  have h3 : √(ρ ^ 2 + 1 ^ 2) ^ (2 - e) ≤ N * √(ρ ^ 2 + w ^ 2) ^ (2 - e) := by
    refine (Real.rpow_le_rpow s1.le h2 (by linarith)).trans ?_
    rw [Real.mul_rpow (Real.sqrt_nonneg _) s2.le]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    refine (Real.rpow_le_rpow_of_exponent_le (Real.one_le_sqrt.2 N1) (by linarith : 2 - e ≤ 2)).trans_eq ?_
    rw [Real.rpow_two, Real.sq_sqrt (by linarith)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (wQ_one_le he1 ρ) (by linarith))
  unfold wQ
  rw [Real.rpow_neg s1.le, Real.rpow_neg s2.le, ← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

lemma integral_moment_le (hw : 0 < w) (hw1 : w ≤ 1) (he : 0 < e) (he1 : e ≤ 1 / 2) (hω : 0 < ω) (hω1 : ω ≤ 1) :
    ∫ r, wQ w e (r - r₀) * min 1 |r - r₀| ≤ momConst ω * wA w e ω := by
  have cQ := continuous_wQ (e := e) hw
  have e1 : ∫ r, wQ w e (r - r₀) * min 1 |r - r₀| = ∫ ρ, wQ w e ρ * min 1 |ρ| := integral_sub_right_eq_self (fun ρ => wQ w e ρ * min 1 |ρ|) r₀
  have i0 : Integrable fun ρ => (Icc (-ω) ω).indicator (fun ρ => |ρ| * wQ w e ρ) ρ :=
    ((continuous_abs.mul cQ).integrableOn_Icc).integrable_indicator measurableSet_Icc
  have i1 := (integrable_wQ_one (e := 1 / 2) (by norm_num)).const_mul (1 + 1 / ω ^ 2)
  have i2 : Integrable fun ρ => wQ w e ρ * min 1 |ρ| := (integrable_wQ (e := e) hw (by linarith)).mono' (cQ.mul (by fun_prop)).aestronglyMeasurable
    (ae_of_all _ fun ρ => by
      rw [Real.norm_of_nonneg (mul_nonneg wQ_nonneg (le_min zero_le_one (abs_nonneg _)))]
      exact mul_le_of_le_one_right wQ_nonneg (min_le_left _ _))
  have e2 : ∫ ρ, (Icc (-ω) ω).indicator (fun ρ => |ρ| * wQ w e ρ) ρ = 2 * wA w e ω := by
    rw [MeasureTheory.integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc, ← integral_of_le (show -ω ≤ ω by linarith)]
    have I : ∀ a b, IntervalIntegrable (fun ρ => |ρ| * wQ w e ρ) volume a b := fun a b => (continuous_abs.mul cQ).intervalIntegrable a b
    rw [← integral_add_adjacent_intervals (I (-ω) 0) (I 0 ω)]
    have h1 : ∫ ρ in (0 : ℝ)..ω, |ρ| * wQ w e ρ = wA w e ω := integral_congr fun ρ hρ => by
      rw [uIcc_of_le hω.le] at hρ
      simp only [abs_of_nonneg hρ.1]
    have h2 : ∫ ρ in (-ω)..0, |ρ| * wQ w e ρ = wA w e ω := by
      have := integral_comp_neg (a := 0) (b := ω) fun ρ => |ρ| * wQ w e ρ
      simp only [abs_neg, wQ_neg, neg_zero] at this
      rw [← this, h1]
    rw [h1, h2]; ring
  have A := wA_ge_sq hw hw1 he (by linarith : e ≤ 1) hω hω1
  have I0 := wI_pos (e := 1 / 2) (by norm_num)
  calc _ ≤ ∫ ρ, ((Icc (-ω) ω).indicator (fun ρ => |ρ| * wQ w e ρ) ρ + (1 + 1 / ω ^ 2) * wQ 1 (1 / 2) ρ) := by
        rw [e1]
        refine integral_mono i2 (i0.add i1) fun ρ => ?_
        have q0 : 0 ≤ (1 + 1 / ω ^ 2) * wQ 1 (1 / 2) ρ := mul_nonneg (by positivity) wQ_nonneg
        by_cases h : ρ ∈ Icc (-ω) ω
        · simp only [indicator_of_mem h]
          have := mul_le_mul_of_nonneg_left (min_le_right 1 |ρ|) (wQ_nonneg (w := w) (e := e) (ρ := ρ))
          linarith
        · simp only [indicator_of_notMem h]
          have h' : ω ≤ |ρ| := by
            by_contra hn; push Not at hn; exact h (abs_le.1 hn.le)
          have := wQ_le_far hw hω he he1 h'
          have := mul_le_of_le_one_right (wQ_nonneg (w := w) (e := e) (ρ := ρ)) (min_le_left 1 |ρ|)
          linarith
    _ = 2 * wA w e ω + (1 + 1 / ω ^ 2) * wI (1 / 2) := by rw [integral_add i0 i1, e2, MeasureTheory.integral_const_mul, wI]
    _ ≤ _ := by
        have : (1 + 1 / ω ^ 2) * wI (1 / 2) ≤ 4 / ω ^ 2 * ((1 + 1 / ω ^ 2) * wI (1 / 2)) * wA w e ω := by
          rw [show 4 / ω ^ 2 * ((1 + 1 / ω ^ 2) * wI (1 / 2)) * wA w e ω = (1 + 1 / ω ^ 2) * wI (1 / 2) * (4 / ω ^ 2 * wA w e ω) by ring]
          refine le_mul_of_one_le_right (by positivity) ?_
          rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith
        rw [momConst, add_mul]; linarith

/-- The lower bound when the function is bounded from below near the point. -/
lemma tilt_wQ_le (hw : 0 < w) (hw1 : w ≤ 1) (he : 0 < e) (hω : 0 < ω) (hω1 : ω ≤ 1) (hl : 0 ≤ l) (G0 : ∀ r, 0 ≤ G r)
    (hG : Integrable fun r => wQ w e (r - r₀) * G r) (he2 : e ≤ 1)
    (H : ∀ r, |r - r₀| ≤ ω → l ≤ G r) : l * ω * w ^ (-(1 - e)) ≤ ∫ r, wQ w e (r - r₀) * G r := by
  have s : ∀ r ∈ Icc (r₀ - ω * w) (r₀ + ω * w), l * (w ^ (-(2 - e)) / 2) ≤ wQ w e (r - r₀) * G r := fun r hr => by
    have h1 : |r - r₀| ≤ ω * w := abs_le.2 ⟨by linarith [hr.1], by linarith [hr.2]⟩
    have h2 : ω * w ≤ ω := mul_le_of_le_one_right hω.le hw1
    have h3 : (r - r₀) ^ 2 + w ^ 2 ≤ w ^ 2 * 2 := by
      have : (r - r₀) ^ 2 ≤ w ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h1.trans (mul_le_of_le_one_left hw.le hω1)) 2
      linarith
    have q : w ^ (-(2 - e)) / 2 ≤ wQ w e (r - r₀) := by
      have p := Real.sqrt_pos.2 (wQ_arg_pos hw (r - r₀))
      have : √((r - r₀) ^ 2 + w ^ 2) ^ (2 - e) ≤ w ^ (2 - e) * 2 := by
        refine (Real.rpow_le_rpow p.le (Real.sqrt_le_sqrt h3) (by linarith)).trans ?_
        rw [Real.sqrt_mul (sq_nonneg w), Real.sqrt_sq hw.le, Real.mul_rpow hw.le (Real.sqrt_nonneg _)]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine (Real.rpow_le_rpow_of_exponent_le (Real.one_le_sqrt.2 one_le_two) (by linarith : 2 - e ≤ 2)).trans_eq ?_
        rw [Real.rpow_two, Real.sq_sqrt zero_le_two]
      rw [wQ, Real.rpow_neg p.le, Real.rpow_neg hw.le, ← one_div, ← one_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    rw [mul_comm l]
    exact mul_le_mul q (H r (h1.trans h2)) hl wQ_nonneg
  refine le_trans (le_of_eq ?_) ((setIntegral_mono_on (integrableOn_const (by simp)) hG.integrableOn measurableSet_Icc s).trans
    (setIntegral_le_integral hG (ae_of_all _ fun r => mul_nonneg wQ_nonneg (G0 r))))
  rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Icc, ENNReal.toReal_ofReal (by nlinarith), show -(1 - e) = -(2 - e) + 1 by ring,
    Real.rpow_add hw, Real.rpow_one]
  ring

end InverseConstants
