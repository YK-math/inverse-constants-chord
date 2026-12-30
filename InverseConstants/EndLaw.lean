/-
Copyright (c) 2026 YK-math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: YK-math
-/
module


public import InverseConstants.Stability
public import InverseConstants.UnknownLaw

@[expose] public section

/-!
# Laws concentrated at the two end exponents

For a law concentrated at the exponents `1` and `3` the observation is the normalized cone measure of the area. Below the
critical ratio two rectangles of different shapes then have the same observation, so the shape cannot be recovered, and a shift
in the cubic term of the stability estimate is necessary.
-/

open Set Filter Topology MeasureTheory

namespace InverseConstants

variable {K L : Set Plane} {κ : ℝ}

/-- The averaged defect vanishes exactly for the laws concentrated at the two end exponents. -/
lemma endDefect_eq_zero_iff (P : ExpLaw) : endDefect P = 0 ↔ ∀ᵐ q ∂P.law, q = 1 ∨ q = 3 := by
  rw [endDefect, integral_eq_zero_iff_of_nonneg_ae (P.mem.mono fun q hq => mul_nonneg (by linarith [hq.1]) (by linarith [hq.2]))
    (integrable_endDefect P)]
  refine eventually_congr (Eventually.of_forall fun q => ?_)
  simp only [Pi.zero_apply, mul_eq_zero, sub_eq_zero]
  exact or_congr_right eq_comm

lemma isProbabilityMeasure_cone (P : ExpLaw) (hK : IsBody K) : IsProbabilityMeasure (P.cone K) := by
  rw [P.cone_eq hK]; exact hK.isProbabilityMeasure_coneChord P.mem

/-- For a law at the two end exponents the observation is the one of the area. -/
lemma cone_eq_area (P : ExpLaw) (h : ∀ᵐ q ∂P.law, q = 1 ∨ q = 3) (hK : IsBody K) : P.cone K = (ExpLaw.single expOne).cone K := by
  have := isProbabilityMeasure_cone P hK
  have := isProbabilityMeasure_cone (ExpLaw.single expOne) hK
  obtain ⟨C, hC⟩ := logChord_endpoint P h
  refine (isFirstVariation_cone P hK).eq (ν := P.law) fun v hv => ?_
  have e : (fun t : ℝ => logChord P.law (wulff id fun θ => logSupp K θ + t * v θ)) = fun t : ℝ =>
      areaFun (wulff id fun θ => logSupp K θ + t * v θ) + (C - Real.log Real.pi / 2) := by
    funext t
    have hB : IsBody (wulff id fun θ => logSupp K θ + t * v θ) := isBody_wulff_id (hK.continuous_logSupp.add (hv.const_mul t))
    rw [hC _ hB, areaFun_eq hB, Real.log_mul Real.pi_pos.ne' hB.area_pos.ne']; ring
  rw [e]
  exact (isFirstVariation_cone (ExpLaw.single expOne) hK v hv).add_const _

lemma boxSlope_area (x : ℝ) : boxSlope (ExpLaw.single expOne) x = 0 := by
  have h : boxSlope (ExpLaw.single expOne) x = boxFun₁ ((expOne : ℝ) - 1) x / boxFun ((expOne : ℝ) - 1) x / ((expOne : ℝ) - 1 + 2) :=
    integral_dirac _ _
  have h0 : (expOne : ℝ) - 1 = 0 := sub_self (1 : ℝ)
  have h1 := abs_boxFun₁_le (p := 0) (by constructor <;> norm_num) x
  rw [zero_mul] at h1
  rw [h, h0, abs_nonpos_iff.1 h1]; simp

/-- **Below the critical ratio a law at the two end exponents does not determine the shape.** The two bodies are rectangles with
the same directions of the sides. -/
theorem exists_same_observation (P : ExpLaw) (h : endDefect P = 0) (hκ : 0 < κ) (hκ1 : κ < 1 / √2) :
    ∃ K L : Set Plane, Admissible κ K L ∧ P.cone K = P.cone L ∧ logRatio κ ≤ logDist K L ∧ (1 / √2 - κ) / √2 ≤ logRatio κ := by
  have h' := (endDefect_eq_zero_iff P).1 h
  obtain ⟨e, x0⟩ := exp_logRatio hκ hκ1
  set x := logRatio κ with hx
  have d := le_logDist_box (-(x / 2)) (x / 2)
  rw [show x / 2 - -(x / 2) = x by ring, abs_of_pos x0] at d
  refine ⟨box (-(x / 2)), box (x / 2), ⟨isBody_box _, isBody_box _, round_box_of_le hκ hκ1 ?_, round_box_of_le hκ hκ1 ?_, x0.trans_le d⟩, ?_, d, ?_⟩
  · rw [abs_neg, abs_of_pos (by linarith)]; linarith
  · rw [abs_of_pos (by linarith)]; linarith
  · rw [cone_eq_area P h' (isBody_box _), cone_eq_area P h' (isBody_box _)]
    exact cone_box_eq (by rw [boxSlope_area, boxSlope_area])
  · have r2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have r1 : 0 < √2 := by positivity
    have k2 : κ ^ 2 < 1 / 2 := by
      have := pow_lt_pow_left₀ hκ1 hκ.le two_ne_zero
      rwa [div_pow, one_pow, r2] at this
    have k3 : 0 < κ ^ 2 := by positivity
    have h1 := Real.one_sub_inv_le_log_of_pos (x := κ⁻¹ ^ 2 - 1) (by rw [← e]; exact Real.exp_pos _)
    have h2 : (κ⁻¹ ^ 2 - 1)⁻¹ ≤ 2 * κ ^ 2 := by
      have : κ⁻¹ ^ 2 - 1 = (1 - κ ^ 2) / κ ^ 2 := by field_simp
      rw [this, inv_div, div_le_iff₀ (by linarith)]; nlinarith
    have h3 : (1 / √2 - κ) / √2 ≤ (1 - 2 * κ ^ 2) / 2 := by
      have e1 : (1 - 2 * κ ^ 2) / 2 = (1 / √2 - κ) * (1 / √2 + κ) := by
        have : (1 / √2) ^ 2 = 1 / 2 := by rw [div_pow, one_pow, r2]
        linear_combination -this
      rw [e1, div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    rw [hx, logRatio]; linarith

end InverseConstants
