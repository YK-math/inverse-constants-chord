/-
Copyright (c) 2026 YK-math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: YK-math
-/
module

public import InverseConstants.SliceLoss
public import InverseConstants.Functional

/-!
# Intersections of a body with a translate

The centred intersections `sliceBody K d = (K - d/2) ∩ (K + d/2)` are origin-symmetric convex bodies whose area is `covR K d`. The
logarithmic Brunn–Minkowski inequality for the area is applied to a pair of them.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal Pointwise

namespace InverseConstants

variable {K L S : Set Plane} {r : ℝ}

/-- The centred intersection of two translates of `K`. -/
def sliceBody (K : Set Plane) (d : Plane) : Set Plane := {x | x + (1 / 2 : ℝ) • d ∈ K ∧ x - (1 / 2 : ℝ) • d ∈ K}

lemma IsBody.isBody_sliceBody (hK : IsBody K) (hr : 0 < r) (hb : Metric.closedBall 0 r ⊆ K) {d : Plane} (hd : ‖d‖ ≤ r) :
    IsBody (sliceBody K d) where
  convex := by
    intro x hx y hy a b ha hb hab
    constructor
    · have := hK.convex hx.1 hy.1 ha hb hab
      convert this using 1
      rw [show b = 1 - a by linarith]; module
    · have := hK.convex hx.2 hy.2 ha hb hab
      convert this using 1
      rw [show b = 1 - a by linarith]; module
  compact := by
    refine (((hK.compact.isBounded).vadd (-((1 / 2 : ℝ) • d))).subset ?_ |>.isCompact_closure).of_isClosed_subset ?_ subset_closure
    · intro x hx
      exact ⟨_, hx.1, by simp⟩
    · exact (hK.compact.isClosed.preimage (by fun_prop : Continuous fun x : Plane => x + (1 / 2 : ℝ) • d)).inter
        (hK.compact.isClosed.preimage (by fun_prop : Continuous fun x : Plane => x - (1 / 2 : ℝ) • d))
  symm := fun x hx => by
    refine ⟨?_, ?_⟩
    · have := hK.symm _ hx.2; convert this using 1; module
    · have := hK.symm _ hx.1; convert this using 1; module
  interior_nonempty := by
    refine ⟨0, mem_interior.2 ⟨Metric.ball 0 (r / 2), ?_, Metric.isOpen_ball, Metric.mem_ball_self (by linarith)⟩⟩
    intro x hx
    rw [mem_ball_zero_iff] at hx
    have h2 : ‖(1 / 2 : ℝ) • d‖ ≤ r / 2 := by rw [norm_smul]; norm_num; linarith
    refine ⟨hb ?_, hb ?_⟩
    · rw [mem_closedBall_zero_iff]; exact (norm_add_le _ _).trans (by linarith)
    · rw [mem_closedBall_zero_iff]; exact (norm_sub_le _ _).trans (by linarith)

lemma measurableSet_sliceBody (hK : MeasurableSet K) (d : Plane) : MeasurableSet (sliceBody K d) :=
  (measurable_add_const _ hK).inter ((measurable_id.sub_const _) hK)

lemma IsBody.volume_sliceBody (hK : IsBody K) (d : Plane) : (volume (sliceBody K d)).toReal = covR K d := by
  have hm : MeasurableSet {x | x ∈ K ∧ x + d ∈ K} := hK.measurableSet.inter (measurable_add_const d hK.measurableSet)
  have e : sliceBody K d = (fun x => x + -((1 / 2 : ℝ) • d)) ⁻¹' {x | x ∈ K ∧ x + d ∈ K} := by
    ext x
    have h1 : x + -((1 / 2 : ℝ) • d) = x - (1 / 2 : ℝ) • d := by module
    have h2 : x + -((1 / 2 : ℝ) • d) + d = x + (1 / 2 : ℝ) • d := by module
    show _ ↔ x + -((1 / 2 : ℝ) • d) ∈ K ∧ x + -((1 / 2 : ℝ) • d) + d ∈ K
    rw [h2, h1]; exact and_comm
  rw [e, measure_preimage_add_right, ← lintegral_indicator_one hm, covR, cov]
  congr 1
  refine lintegral_congr fun x => ?_
  by_cases h1 : x ∈ K <;> by_cases h2 : x + d ∈ K <;> simp [indicator, h1, h2]

lemma proj_add_half_le {θ : Dir} {x d : Plane} {s : ℝ} (h1 : proj θ (x + (1 / 2 : ℝ) • d) ≤ s)
    (h2 : proj θ (x - (1 / 2 : ℝ) • d) ≤ s) : proj θ x + proj θ d / 2 ≤ s := by
  induction θ using QuotientAddGroup.induction_on with
  | H t =>
  have e : ∀ y : Plane, proj ((t : ℝ) : Dir) y = |y 0 * Real.cos t + y 1 * Real.sin t| := fun y => rfl
  change proj ((t : ℝ) : Dir) _ ≤ _ at h1 h2
  change proj ((t : ℝ) : Dir) _ + proj ((t : ℝ) : Dir) _ / 2 ≤ _
  rw [e] at h1 h2 ⊢
  rw [e]
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at h1 h2
  rw [abs_le] at h1 h2
  rcases abs_cases (x 0 * Real.cos t + x 1 * Real.sin t) with ⟨h3, -⟩ | ⟨h3, -⟩ <;>
    rcases abs_cases (d 0 * Real.cos t + d 1 * Real.sin t) with ⟨h4, -⟩ | ⟨h4, -⟩ <;> rw [h3, h4] <;> linarith [h1.1, h1.2, h2.1, h2.2]

lemma IsBody.supp_sliceBody_le (hK : IsBody K) (hr : 0 < r) (hb : Metric.closedBall 0 r ⊆ K) {d : Plane} (hd : ‖d‖ ≤ r)
    (θ : Dir) : supp (sliceBody K d) θ ≤ supp K θ - proj θ d / 2 := by
  refine (hK.isBody_sliceBody hr hb hd).supp_le fun x hx => ?_
  have := proj_add_half_le (hK.proj_le_supp hx.1 θ) (hK.proj_le_supp hx.2 θ)
  linarith

/-- The logarithmic Brunn–Minkowski inequality for the area at the midpoint. -/
lemma volume_mul_le_interp (hBM : LogBrunnMinkowski 1) (hK : IsBody K) (hL : IsBody L) :
    (volume K).toReal * (volume L).toReal ≤ (volume (wulff id (interp (logSupp K) (logSupp L) (1 / 2)))).toReal ^ 2 := by
  have hW : IsBody (wulff id (interp (logSupp K) (logSupp L) (1 / 2))) :=
    isBody_wulff_id (continuous_interp hK.continuous_logSupp hL.continuous_logSupp _)
  have h := hBM K L hK hL (1 / 2) (by constructor <;> norm_num)
  have k0 : 0 ≤ (volume K).toReal := ENNReal.toReal_nonneg
  have l0 : 0 ≤ (volume L).toReal := ENNReal.toReal_nonneg
  have w0 : 0 ≤ (volume (wulff id (interp (logSupp K) (logSupp L) (1 / 2)))).toReal := ENNReal.toReal_nonneg
  rw [hK.chordInt_one, hL.chordInt_one, hW.chordInt_one, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
    ← Real.sqrt_eq_rpow, ← Real.sqrt_mul (by positivity)] at h
  have h2 := Real.sqrt_le_left (by positivity) |>.1 h
  have hp : 0 < Real.pi ^ 2 := by positivity
  refine le_of_mul_le_mul_left ?_ hp
  nlinarith

lemma sq_proj_le_of_mem_interp (hK : IsBody K) (hL : IsBody L) {x : Plane}
    (hx : x ∈ wulff id (interp (logSupp K) (logSupp L) (1 / 2))) (θ : Dir) : proj θ x ^ 2 ≤ supp K θ * supp L θ := by
  have h := hx θ
  have h0 := proj_nonneg θ x
  refine (pow_le_pow_left₀ h0 h 2).trans (le_of_eq ?_)
  rw [← Real.exp_natCast_mul, ← hK.exp_logSupp, ← hL.exp_logSupp, ← Real.exp_add]
  congr 1; simp only [interp]; push_cast; ring

/-- The product of the areas of two intersections is bounded by the square of the area of a set which contains the
interpolated body. -/
theorem covR_mul_le (hBM : LogBrunnMinkowski 1) (hK : IsBody K) (hL : IsBody L) (hr : 0 < r)
    (hb : Metric.closedBall 0 r ⊆ K) (hb' : Metric.closedBall 0 r ⊆ L) {d d' : Plane} (hd : ‖d‖ ≤ r) (hd' : ‖d'‖ ≤ r)
    (hS : volume S ≠ ∞)
    (H : ∀ x, (∀ θ, proj θ x ^ 2 ≤ (supp K θ - proj θ d / 2) * (supp L θ - proj θ d' / 2)) → x ∈ S) :
    covR K d * covR L d' ≤ (volume S).toReal ^ 2 := by
  have h1 := hK.isBody_sliceBody hr hb hd
  have h2 := hL.isBody_sliceBody hr hb' hd'
  rw [← hK.volume_sliceBody, ← hL.volume_sliceBody]
  refine (volume_mul_le_interp hBM h1 h2).trans (pow_le_pow_left₀ ENNReal.toReal_nonneg (ENNReal.toReal_mono hS (measure_mono ?_)) 2)
  refine fun x hx => H x fun θ => (sq_proj_le_of_mem_interp h1 h2 hx θ).trans ?_
  exact mul_le_mul (hK.supp_sliceBody_le hr hb hd θ) (hL.supp_sliceBody_le hr hb' hd' θ) (h2.supp_pos θ).le
    ((h1.supp_pos θ).le.trans (hK.supp_sliceBody_le hr hb hd θ))

end InverseConstants
