/-
Copyright (c) 2026 YK-math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: YK-math
-/
module

public import InverseConstants.UpperEnd

@[expose] public section

/-!
# The value of the rectangles for small ratios

The value `dPlus (sideRatio κ)` is asymptotic to `π / 3 * κ` as the ratio `κ` tends to zero.
-/

open Set Filter Topology MeasureTheory

namespace InverseConstants

variable {κ ε : ℝ}

lemma arctan_ge_cube {x : ℝ} (hx : 0 ≤ x) : x - x ^ 3 ≤ Real.arctan x ∧ Real.arctan x ≤ x := by
  have a1 : Real.arctan x ≤ x := Real.arctan_le_self hx
  refine ⟨?_, a1⟩
  have h2 : Monotone fun y : ℝ => Real.arctan y - (y - y ^ 3 / 3) := by
    refine monotone_of_hasDerivAt_nonneg (f' := fun y => 1 / (1 + y ^ 2) - (1 - y ^ 2)) (fun y => ?_) fun y => ?_
    · refine ((Real.hasDerivAt_arctan y).sub ((hasDerivAt_id y).sub (((hasDerivAt_id y).pow 3).div_const 3))).congr_deriv ?_
      simp
    · have : (1 : ℝ) / (1 + y ^ 2) - (1 - y ^ 2) = y ^ 4 / (1 + y ^ 2) := by field_simp; ring
      simp only [Pi.zero_apply, this]; positivity
  have := h2 hx
  simp only [Real.arctan_zero] at this
  nlinarith [pow_nonneg hx 3]

lemma coefL_near {x : ℝ} (hx : 1 ≤ x) : |coefL x - 1 / 2| ≤ x⁻¹ ^ 2 := by
  have x0 : 0 < x := by linarith
  have y0 : 0 < x⁻¹ := inv_pos.2 x0
  obtain ⟨h1, h2⟩ := arctan_ge_cube y0.le
  have e : x * x⁻¹ = 1 := mul_inv_cancel₀ x0.ne'
  set y := x⁻¹ with hy
  have a1 := mul_le_mul_of_nonneg_left h1 x0.le
  have a2 := mul_le_mul_of_nonneg_left h2 x0.le
  have e1 : x * (y - y ^ 3) = 1 - y ^ 2 := by
    calc _ = (x * y) - (x * y) * y ^ 2 := by ring
      _ = _ := by rw [e, one_mul]
  have l1 := Real.log_le_sub_one_of_pos (show 0 < 1 + y ^ 2 by positivity)
  have l2 := Real.one_sub_inv_le_log_of_pos (show 0 < 1 + y ^ 2 by positivity)
  have l3 : y ^ 2 - y ^ 4 ≤ 1 - (1 + y ^ 2)⁻¹ := by
    have : 1 - (1 + y ^ 2)⁻¹ - (y ^ 2 - y ^ 4) = y ^ 6 / (1 + y ^ 2) := by field_simp; ring
    have : 0 ≤ y ^ 6 / (1 + y ^ 2) := by positivity
    linarith
  have b1 := mul_le_mul_of_nonneg_left l1 (by positivity : 0 ≤ x ^ 2 / 2)
  have b2 := mul_le_mul_of_nonneg_left (l3.trans l2) (by positivity : 0 ≤ x ^ 2 / 2)
  have e2 : x ^ 2 / 2 * (1 + y ^ 2 - 1) = 1 / 2 := by
    calc _ = (x * y) ^ 2 / 2 := by ring
      _ = _ := by rw [e]; norm_num
  have e3 : x ^ 2 / 2 * (y ^ 2 - y ^ 4) = 1 / 2 - y ^ 2 / 2 := by
    calc _ = (x * y) ^ 2 / 2 - (x * y) ^ 2 * y ^ 2 / 2 := by ring
      _ = _ := by rw [e]; ring
  rw [e1] at a1
  rw [e] at a2
  rw [e2] at b1
  rw [e3] at b2
  rw [coefL, ← hy, abs_le]
  constructor <;> nlinarith [sq_nonneg y]

lemma tendsto_dPlus_mul : Tendsto (fun x => dPlus x * x) atTop (𝓝 (Real.pi / 3)) := by
  have t1 : Tendsto (fun x : ℝ => (coefL x - 1 / 2) * x) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_inv_atTop_zero (𝕜 := ℝ))
    filter_upwards [eventually_ge_atTop 1] with x hx
    have x0 : 0 < x := by linarith
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos x0]
    refine (mul_le_mul_of_nonneg_right (coefL_near hx) x0.le).trans (le_of_eq ?_)
    field_simp
  have t2 : Tendsto (fun x : ℝ => Real.log (1 + x ^ 2) / x) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => 2 * (Real.log (1 + x) / x) ) atTop (𝓝 (2 * 0)) := by
      refine Tendsto.const_mul 2 ?_
      have h2 := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp (tendsto_atTop_add_const_left atTop (1 : ℝ) tendsto_id)
      have h3 : Tendsto (fun x : ℝ => (1 + x) / x) atTop (𝓝 1) := by
        have : Tendsto (fun x : ℝ => x⁻¹ + 1) atTop (𝓝 (0 + 1)) := tendsto_inv_atTop_zero.add_const 1
        rw [zero_add] at this
        refine this.congr' ?_
        filter_upwards [eventually_gt_atTop 0] with x hx
        field_simp
      have h4 := h2.mul h3
      rw [zero_mul] at h4
      refine h4.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with x hx
      have : (1 + x) ≠ 0 := by positivity
      simp only [Function.comp_apply, id]
      field_simp
    rw [mul_zero] at h1
    refine squeeze_zero' ?_ ?_ h1
    · filter_upwards [eventually_gt_atTop 0] with x hx
      exact div_nonneg (Real.log_nonneg (by nlinarith)) hx.le
    · filter_upwards [eventually_gt_atTop 0] with x hx
      rw [← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ hx.le
      have : 2 * Real.log (1 + x) = Real.log ((1 + x) ^ 2) := by rw [Real.log_pow]; norm_num
      rw [this]; exact Real.log_le_log (by positivity) (by nlinarith)
  have t3 : Tendsto (fun x : ℝ => coefL x⁻¹ * x) atTop (𝓝 (Real.pi / 2)) := by
    have h := (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).sub (t2.const_mul (1 / 2))
    rw [mul_zero, sub_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [coefL, inv_inv]; field_simp
  have h := (t3.add t1).const_mul (2 / 3)
  rw [add_zero, show 2 / 3 * (Real.pi / 2) = Real.pi / 3 by ring] at h
  refine h.congr fun x => ?_
  rw [dPlus]; ring

/-- **The value of the rectangles for small ratios.** -/
theorem exists_dPlus_near (hε : 0 < ε) : ∃ κ₁ > (0 : ℝ), ∀ κ, 0 < κ → κ ≤ κ₁ → |dPlus (sideRatio κ) - Real.pi / 3 * κ| ≤ ε * κ := by
  have t1 : Tendsto (fun κ : ℝ => κ⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
  have c0 : ContinuousAt (fun κ : ℝ => √(1 - κ ^ 2)) 0 := by fun_prop
  have t0 : Tendsto (fun κ : ℝ => √(1 - κ ^ 2)) (𝓝[>] 0) (𝓝 1) := by
    have := c0.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0)); simpa using this
  have e : ∀ᶠ κ : ℝ in 𝓝[>] 0, sideRatio κ = κ⁻¹ * √(1 - κ ^ 2) := by
    filter_upwards [self_mem_nhdsWithin] with κ hκ
    have hκ : 0 < κ := hκ
    rw [sideRatio, show κ⁻¹ ^ 2 - 1 = κ⁻¹ ^ 2 * (1 - κ ^ 2) by field_simp, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have t2 : Tendsto sideRatio (𝓝[>] 0) atTop :=
    (t1.atTop_mul_pos one_pos t0).congr' (e.mono fun κ h => h.symm)
  have t3 := (tendsto_dPlus_mul.comp t2).div t0 one_ne_zero
  rw [div_one] at t3
  have t4 : Tendsto (fun κ : ℝ => dPlus (sideRatio κ) / κ) (𝓝[>] 0) (𝓝 (Real.pi / 3)) := by
    refine t3.congr' ?_
    have h0 : ∀ᶠ κ : ℝ in 𝓝[>] 0, 0 < √(1 - κ ^ 2) := t0.eventually (lt_mem_nhds one_pos)
    filter_upwards [e, h0] with κ he h
    simp only [Pi.div_apply, Function.comp_apply]
    nth_rw 2 [he]
    field_simp
  have := t4.eventually (Metric.ball_mem_nhds _ hε)
  obtain ⟨d, hd, h⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 this
  refine ⟨d, hd, fun κ h0 h1 => ?_⟩
  have h2 : |dPlus (sideRatio κ) / κ - Real.pi / 3| < ε := h ⟨h0, h1⟩
  have h3 : dPlus (sideRatio κ) - Real.pi / 3 * κ = (dPlus (sideRatio κ) / κ - Real.pi / 3) * κ := by field_simp
  rw [h3, abs_mul, abs_of_pos h0]
  exact mul_le_mul_of_nonneg_right h2.le h0.le

end InverseConstants
