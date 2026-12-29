/-
Copyright (c) 2026 YK-math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: YK-math
-/
module

public import InverseConstants.FormMap
public import InverseConstants.LargeScaleCurv
public import InverseConstants.DegreeLower

@[expose] public section

/-!
# Linear images of polygons

An invertible linear map carries a polygon to a polygon with the same velocities of the logarithmic support numbers. The
chord integral of the image is a double integral of the pulled back kernel over the polygon.
-/

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace InverseConstants

variable {ι : Type} {u : ι → Dir} {c z : ι → ℝ} {A : Set Plane} {β t : ℝ} {S : Plane ≃L[ℝ] Plane}

/-- The direction and the length factor of the image of a normal. -/
lemma exists_proj_image (S : Plane ≃L[ℝ] Plane) (θ : Dir) : ∃ (φ : Dir) (e : ℝ), ∀ x, proj φ (S x) = Real.exp e * proj θ x := by
  obtain ⟨a, ha, h⟩ := exists_proj_eq θ
  set w := ContinuousLinearMap.adjoint (S.symm : Plane →L[ℝ] Plane) a with hw
  have hi : ∀ x, inner ℝ w (S x) = inner ℝ a x := fun x => by
    rw [hw, ContinuousLinearMap.adjoint_inner_left]; simp
  obtain ⟨s, b, hs⟩ := exists_smul_unitVec w
  have hs0 : s ≠ 0 := fun h0 => by
    have := hi a
    rw [hs, h0, zero_smul, inner_zero_left, real_inner_self_eq_norm_sq, ha] at this
    norm_num at this
  refine ⟨(b : Dir), -Real.log |s|, fun x => ?_⟩
  have h1 : inner ℝ a x = s * inner ℝ (unitVec b) (S x) := by rw [← hi, hs, real_inner_smul_left]
  rw [proj_coe_eq, h, h1, abs_mul, Real.exp_neg, Real.exp_log (abs_pos.2 hs0), inv_mul_cancel_left₀ (abs_pos.2 hs0).ne']

/-- The constraints of the image of a polygon. -/
structure IsImage (S : Plane ≃L[ℝ] Plane) (u v : ι → Dir) (e : ι → ℝ) : Prop where
  proj_eq : ∀ i x, proj (v i) (S x) = Real.exp (e i) * proj (u i) x

lemma exists_isImage (S : Plane ≃L[ℝ] Plane) (u : ι → Dir) : ∃ v e, IsImage S u v e := by
  choose v e h using fun i => exists_proj_image S (u i)
  exact ⟨v, e, ⟨h⟩⟩

namespace IsImage

variable {v : ι → Dir} {e : ι → ℝ} (H : IsImage S u v e)
include H

lemma image_eq (c : ι → ℝ) : wulff v (fun i => c i + e i) = S '' wulff u c := by
  ext y
  obtain ⟨x, rfl⟩ := S.surjective y
  rw [S.injective.mem_set_image]
  refine forall_congr' fun i => ?_
  rw [H.proj_eq, Real.exp_add, mul_comm (Real.exp (c i)), mul_le_mul_iff_right₀ (Real.exp_pos _)]

lemma image_line (c z : ι → ℝ) (t : ℝ) : wulff v (fun i => c i + e i + t * z i) = S '' wulff u fun i => c i + t * z i := by
  rw [← H.image_eq]; congr 1; funext i; ring

lemma isPolygon (hP : IsPolygon u c) : IsPolygon v fun i => c i + e i where
  bounded := by
    rw [H.image_eq]
    exact (S : Plane →L[ℝ] Plane).lipschitzWith.isBounded_image hP.bounded
  edge i := by
    obtain ⟨x, h1, h2⟩ := hP.edge i
    refine ⟨S x, fun j hj => ?_, ?_⟩ <;> rw [H.proj_eq, Real.exp_add, mul_comm (Real.exp (c _))]
    · exact mul_le_mul_of_nonneg_left (h1 j hj) (Real.exp_pos _).le
    · exact mul_lt_mul_of_pos_left h2 (Real.exp_pos _)

end IsImage

/-- The double integral of the pulled back kernel. -/
noncomputable def linEn (β : ℝ) (S : Plane ≃L[ℝ] Plane) (A : Set Plane) : ℝ≥0∞ :=
  ∫⁻ x in A, ∫⁻ y in A, ENNReal.ofReal (‖S (x - y)‖ ^ (-β))

/-- The factor between the chord integral and the double integral. -/
noncomputable def linFac (β : ℝ) (S : Plane ≃L[ℝ] Plane) : ℝ := (3 - β) * (2 - β) / 2 * |(S : Plane →L[ℝ] Plane).det| ^ 2

lemma linFac_pos (hβ1 : β < 2) : 0 < linFac β S := by
  have h : (S : Plane →L[ℝ] Plane).det ≠ 0 := by
    have h1 := (S.toLinearEquiv.isUnit_det').ne_zero
    exact h1
  have p1 : 0 < 2 - β := by linarith
  have p2 : 0 < 3 - β := by linarith
  unfold linFac; positivity

lemma setLIntegral_image (hA : MeasurableSet A) (f : Plane → ℝ≥0∞) :
    ∫⁻ x in S '' A, f x = ENNReal.ofReal |(S : Plane →L[ℝ] Plane).det| * ∫⁻ x in A, f (S x) := by
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hA (f' := fun _ => (S : Plane →L[ℝ] Plane))
    (fun x _ => S.hasFDerivAt.hasFDerivWithinAt) S.injective.injOn, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

lemma chordInt_image (hβ1 : β < 2) (hA : MeasurableSet A) (hK : IsBody (S '' A)) :
    ENNReal.ofReal (chordInt (3 - β) (S '' A)) = ENNReal.ofReal (linFac β S) * linEn β S A := by
  have p1 : 0 < 2 - β := by linarith
  have p2 : 0 < 3 - β := by linarith
  have hJ : 0 ≤ |(S : Plane →L[ℝ] Plane).det| := abs_nonneg _
  rw [hK.ofReal_chordInt_eq (q := 3 - β) (by linarith), lintegral_cov_pair hK.measurableSet
    (φ := fun v => ENNReal.ofReal (‖v‖ ^ (3 - β - 3))) (by fun_prop) (fun v => by rw [norm_neg]), setLIntegral_image hA]
  simp only [setLIntegral_image hA]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul' hJ, ← ENNReal.ofReal_mul' hJ, linEn, linFac]
  congr 1
  · congr 1; ring
  · simp only [map_sub]
    refine lintegral_congr fun x => lintegral_congr fun y => ?_
    congr 2; ring

section Curv

variable [Fintype ι] {Φ : Set Plane → ℝ} {η : Set Plane → Measure Dir}

/-- Logarithmic concavity in the logarithmic support numbers. -/
lemma LogFunctional.add_le_two_mul (H : LogFunctional Φ η) (hP : IsPolygon u c) (z : ι → ℝ) (t : ℝ) :
    Φ (wulff u fun i => c i - t * z i) + Φ (wulff u fun i => c i + t * z i) ≤ 2 * Φ (wulff u c) := by
  have h1 := isBody_all hP.bounded fun i => c i - t * z i
  have h2 := isBody_all hP.bounded fun i => c i + t * z i
  have hc := H.concave h1 h2 (t := 1 / 2) (by norm_num) (by norm_num)
  have hs := wulff_interp_subset h1 h2 (t := 1 / 2) (by norm_num) (by norm_num)
  have hm := H.mono (isBody_wulff_id (continuous_interp h1.continuous_logSupp h2.continuous_logSupp _)) hP.isBody
    (hs.trans (wulff_mono fun i => le_of_eq (by simp; ring)))
  linarith

variable (hBM : ∀ q ∈ Icc (1 : ℝ) 3, LogBrunnMinkowski q)

/-- The double integral over a polygon with moved edges is positive and finite, and its logarithm is the chord functional of the
image up to a constant. -/
lemma linEn_spec (hβ1 : β < 2) (q : Icc (1 : ℝ) 3) (hq : (q : ℝ) = 3 - β) {K : Set Plane} (hA : MeasurableSet K)
    (hK : IsBody (S '' K)) : 0 < linEn β S K ∧ linEn β S K < ∞ ∧
      Real.log (linEn β S K).toReal = (4 - β) * logChord (ExpLaw.single q).law (S '' K) - Real.log (linFac β S) := by
  have hF := linFac_pos (S := S) hβ1
  have h := chordInt_image hβ1 hA hK
  have h0 : 0 < chordInt (3 - β) (S '' K) := by rw [← hq]; exact hK.chordInt_pos q.2
  have p : 0 < linEn β S K := by
    refine pos_iff_ne_zero.2 fun h1 => ?_
    rw [h1, mul_zero, ENNReal.ofReal_eq_zero] at h; linarith
  have f : linEn β S K < ∞ := by
    refine lt_top_iff_ne_top.2 fun h1 => ?_
    rw [h1, ENNReal.mul_top (by simpa using hF)] at h
    exact ENNReal.ofReal_ne_top h
  refine ⟨p, f, ?_⟩
  have h2 := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_ofReal h0.le, ENNReal.toReal_mul, ENNReal.toReal_ofReal hF.le] at h2
  rw [logChord_single, hq, h2, Real.log_mul hF.ne' (ENNReal.toReal_pos p.ne' f.ne).ne']
  have : 3 - β + 1 ≠ 0 := by linarith
  field_simp; ring

include hBM

/-- The second variation of the chord functional at the image as the limit of the second differences of the double integral. -/
theorem tendsto_linEn (hβ1 : β < 2) (q : Icc (1 : ℝ) 3) (hq : (q : ℝ) = 3 - β) (hP : IsPolygon u c) {v : ι → Dir} {e : ι → ℝ}
    (H : IsImage S u v e) (z : ι → ℝ) :
    Tendsto (fun t : ℝ => (2 * Real.log (linEn β S (wulff u c)).toReal - Real.log (linEn β S (wulff u fun i => c i - t * z i)).toReal -
      Real.log (linEn β S (wulff u fun i => c i + t * z i)).toReal) / t ^ 2) (𝓝[>] 0)
      (𝓝 ((4 - β) * curv (logChord (ExpLaw.single q).law) v (fun i => c i + e i) z)) := by
  have L := logFunctional_logChord (ExpLaw.single q) hBM
  have hQ := H.isPolygon hP
  refine ((L.tendsto_curv_symm hQ z).const_mul (4 - β)).congr fun t => ?_
  have e0 := H.image_eq c
  have e1 := H.image_line c z t
  have e2 : wulff v (fun i => c i + e i - t * z i) = S '' wulff u fun i => c i - t * z i := by
    have := H.image_line c z (-t)
    simpa only [neg_mul, ← sub_eq_add_neg] using this
  have b0 := hQ.isBody
  have b1 := isBody_all hQ.bounded fun i => c i + e i + t * z i
  have b2 := isBody_all hQ.bounded fun i => c i + e i - t * z i
  rw [e0] at b0 ⊢
  rw [e1] at b1 ⊢
  rw [e2] at b2 ⊢
  have m := fun c' => (isBody_all hP.bounded c').measurableSet
  rw [(linEn_spec hβ1 q hq (m c) b0).2.2, (linEn_spec hβ1 q hq (m _) b1).2.2, (linEn_spec hβ1 q hq (m _) b2).2.2]
  ring

/-- The double integral is logarithmically concave in the logarithmic support numbers. -/
theorem linEn_mul_le (hβ : 0 ≤ β) (hβ1 : β ≤ 1) (hP : IsPolygon u c) (z : ι → ℝ) (t : ℝ) :
    linEn β S (wulff u fun i => c i - t * z i) * linEn β S (wulff u fun i => c i + t * z i) ≤ linEn β S (wulff u c) ^ 2 := by
  obtain ⟨v, e, H⟩ := exists_isImage S u
  set q : Icc (1 : ℝ) 3 := ⟨3 - β, by linarith, by linarith⟩ with hq
  have L := logFunctional_logChord (ExpLaw.single q) hBM
  have hQ := H.isPolygon hP
  have h := L.add_le_two_mul hQ z t
  have e0 := H.image_eq c
  have e1 := H.image_line c z t
  have e2 : wulff v (fun i => c i + e i - t * z i) = S '' wulff u fun i => c i - t * z i := by
    have := H.image_line c z (-t)
    simpa only [neg_mul, ← sub_eq_add_neg] using this
  have b0 := hQ.isBody
  have b1 := isBody_all hQ.bounded fun i => c i + e i + t * z i
  have b2 := isBody_all hQ.bounded fun i => c i + e i - t * z i
  rw [e0] at b0 h
  rw [e1] at b1 h
  rw [e2] at b2 h
  have m := fun c' => (isBody_all hP.bounded c').measurableSet
  obtain ⟨p0, f0, l0⟩ := linEn_spec (by linarith) q rfl (m c) b0
  obtain ⟨p1, f1, l1⟩ := linEn_spec (by linarith) q rfl (m _) b1
  obtain ⟨p2, f2, l2⟩ := linEn_spec (by linarith) q rfl (m _) b2
  have r0 := ENNReal.toReal_pos p0.ne' f0.ne
  have r1 := ENNReal.toReal_pos p1.ne' f1.ne
  have r2 := ENNReal.toReal_pos p2.ne' f2.ne
  rw [← ENNReal.toReal_le_toReal (ENNReal.mul_ne_top f2.ne f1.ne) (ENNReal.pow_ne_top f0.ne), ENNReal.toReal_mul, ENNReal.toReal_pow,
    ← Real.log_le_log_iff (by positivity) (by positivity), Real.log_mul r2.ne' r1.ne', Real.log_pow, l0, l1, l2]
  have := mul_le_mul_of_nonneg_left h (show 0 ≤ 4 - β by linarith)
  push_cast; linarith

end Curv

end InverseConstants
