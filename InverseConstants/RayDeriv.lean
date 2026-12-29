/-
Copyright (c) 2026 YK-math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: YK-math
-/
module

public import InverseConstants.NetCont
public import InverseConstants.RayInt

/-!
# The derivative of the integral along a ray
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal Pointwise

namespace InverseConstants

variable {ι : Type} [Fintype ι] {u : ι → Dir} {α c z : ι → ℝ} {i : ι} {d w : Plane} {s t e R : ℝ}

open Classical in
/-- The derivative of the area of the intersection with a translate. -/
noncomputable def covD (α : ι → ℝ) (u : ι → Dir) (c z : ι → ℝ) (d : Plane) : ℝ :=
  if CutOpen u c d then 2 * ∑ i, edgeLen α u (cutC u c d) i * (Real.exp (c i) * z i) else 0

/-- The derivative of the integral along the ray of `w`. -/
noncomputable def rayD (e : ℝ) (α : ι → ℝ) (u : ι → Dir) (c z : ι → ℝ) (w : Plane) : ℝ := ∫ x, Real.exp (e * x) * covD α u c z (Real.exp x • w)

lemma isOpen_cutOpen : IsOpen {d | CutOpen u c d} := by
  have : {d | CutOpen u c d} = ⋂ i, {d | proj (u i) d / 2 < Real.exp (c i)} := by ext; simp [CutOpen]
  rw [this]
  exact isOpen_iInter_of_finite fun i => isOpen_lt ((continuous_proj_right _).div_const _) continuous_const

lemma IsNet.measurable_covD (H : IsNet α u c) (z : ι → ℝ) : Measurable (covD α u c z) := by
  classical
  have e : covD α u c z = {d | CutOpen u c d}.piecewise (fun d => 2 * ∑ i, edgeLen α u (cutC u c d) i * (Real.exp (c i) * z i)) fun _ => 0 := by
    funext d
    by_cases h : CutOpen u c d
    · rw [piecewise_eq_of_mem _ _ _ h, covD, ite_eq_left h]
    · rw [piecewise_eq_of_notMem _ _ _ h, covD, ite_eq_right h]
  rw [e]
  refine ContinuousOn.measurable_piecewise ?_ continuousOn_const isOpen_cutOpen.measurableSet
  intro d hd
  refine ContinuousAt.continuousWithinAt ?_
  have h1 : ContinuousAt (fun d => cutC u c d) d := continuousAt_pi.2 fun i => by
    unfold cutC
    exact ContinuousAt.log (continuousAt_const.sub ((continuous_proj_right _).continuousAt.div_const _)) (sub_pos.2 (hd i)).ne'
  refine continuousAt_const.mul (tendsto_finsetSum _ fun i _ => Tendsto.mul_const _ ?_)
  exact ((H.congr (cutC u c d)).continuousAt_edgeLen i).tendsto.comp h1

lemma IsNet.hasDerivAt_covR (H : IsNet α u c) (z : ι → ℝ) (hd : ∀ i, proj (u i) d / 2 ≠ Real.exp (c i)) :
    HasDerivAt (fun t => covR (wulff u (lineC c z t)) d) (covD α u c z d) 0 := by
  have c0 : lineC c z 0 = c := by funext i; simp [lineC]
  have cl : ∀ i, HasDerivAt (fun t : ℝ => Real.exp (lineC c z t i)) (Real.exp (c i) * z i) 0 := fun i => by
    have := (((hasDerivAt_id' (0 : ℝ)).mul_const (z i)).const_add (c i)).exp
    simpa [lineC] using this
  by_cases h : CutOpen u c d
  · have near : ∀ᶠ t in 𝓝 (0 : ℝ), CutOpen u (lineC c z t) d := eventually_all.2 fun i =>
      (cl i).continuousAt.tendsto.eventually (lt_mem_nhds (by simpa [lineC] using h i))
    have hv : ∀ i, HasDerivAt (fun t => Real.exp (cutC u (lineC c z t) d i)) (Real.exp (c i) * z i) 0 := fun i => by
      refine ((cl i).sub_const (proj (u i) d / 2)).congr_of_eventuallyEq ?_
      filter_upwards [near] with t ht using ht.exp_cutC i
    have hγ : ContinuousAt (fun t => cutC u (lineC c z t) d) 0 := continuousAt_pi.2 fun i => by
      unfold cutC
      exact ContinuousAt.log ((cl i).continuousAt.sub_const _) (by simpa [lineC] using (sub_pos.2 (h i)).ne')
    have := (H.congr (cutC u c d)).hasDerivAt_volume (γ := fun t => cutC u (lineC c z t) d) (a := 0) (by simp only [c0]) hγ hv
    rw [covD, ite_eq_left h]
    refine this.congr_of_eventuallyEq ?_
    filter_upwards [near] with t ht using (H.congr _).covR_eq ht
  · rw [covD, ite_eq_right h]
    have h' := h
    simp only [CutOpen, not_forall, not_lt] at h'
    obtain ⟨i, hi⟩ := h'
    have hi : Real.exp (lineC c z 0 i) < proj (u i) d / 2 := by rw [c0]; exact lt_of_le_of_ne hi (hd i).symm
    refine (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [(cl i).continuousAt.tendsto.eventually (gt_mem_nhds hi)] with t ht
    exact (H.congr _).covR_eq_zero fun h => absurd (h i) (not_lt.2 ht.le)

lemma ae_ne_exp (H : IsNet α u c) (w : Plane) : ∀ᵐ x : ℝ, ∀ i, proj (u i) (Real.exp x • w) / 2 ≠ Real.exp (c i) := by
  rw [ae_all_iff]; intro i
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton (Real.log (2 * Real.exp (c i) / proj (u i) w)))] with x hx h
  refine hx ?_
  rw [proj_smul, abs_of_pos (Real.exp_pos x)] at h
  have hp : proj (u i) w ≠ 0 := fun h0 => by rw [h0] at h; have := Real.exp_pos (c i); norm_num at h; linarith
  rw [mem_singleton_iff, ← h, show 2 * (Real.exp x * proj (u i) w / 2) / proj (u i) w = Real.exp x by field_simp, Real.log_exp]

lemma IsNet.line_subset (H : IsNet α u c) (hz : ∀ i, |z i| ≤ 2) (s t : ℝ) :
    wulff u (lineC c z t) ⊆ Real.exp (2 * |t - s|) • wulff u (lineC c z s) := by
  rw [smul_wulff]
  refine wulff_mono fun i => ?_
  have : (t - s) * z i ≤ |t - s| * 2 := (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hz i) (abs_nonneg _))
  simp only [lineC]; linarith

lemma IsNet.volume_line_le (H : IsNet α u c) (hz : ∀ i, |z i| ≤ 2) (ht : |t| ≤ 1 / 8) :
    (volume (wulff u (lineC c z t))).toReal ≤ 2 * (volume (wulff u c)).toReal := by
  have c0 : lineC c z 0 = c := by funext i; simp [lineC]
  have h := H.line_subset hz 0 t
  rw [c0, sub_zero] at h
  refine (H.isBody.volume_le_of_subset h).trans (mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg)
  have h1 := Real.exp_bound_div_one_sub_of_interval' (x := 2 * (2 * |t|))
  have : Real.exp (2 * (2 * |t|)) ≤ Real.exp (1 / 2) := Real.exp_le_exp.2 (by linarith)
  have h2 : Real.exp (1 / 2) ^ 2 ≤ 2 ^ 2 := by rw [← Real.exp_natCast_mul]; norm_num; linarith [Real.exp_one_lt_d9]
  exact this.trans (le_of_sq_le_sq h2 (by norm_num))

lemma IsNet.covR_line_sub_le (H : IsNet α u c) (hz : ∀ i, |z i| ≤ 2) (hs : |s| ≤ 1 / 8) (ht : |t| ≤ 1 / 8) (d : Plane) :
    |covR (wulff u (lineC c z t)) d - covR (wulff u (lineC c z s)) d| ≤ 16 * (volume (wulff u c)).toReal * |t - s| := by
  have V0 : 0 ≤ (volume (wulff u c)).toReal := ENNReal.toReal_nonneg
  have key : ∀ {s t : ℝ}, |s| ≤ 1 / 8 → |t| ≤ 1 / 8 → covR (wulff u (lineC c z t)) d - covR (wulff u (lineC c z s)) d ≤
      16 * (volume (wulff u c)).toReal * |t - s| := fun {s t} hs ht => by
    have Bs := (H.congr (lineC c z s)).isBody
    have h1 := H.line_subset hz s t
    have h0 : wulff u (lineC c z s) ⊆ Real.exp (2 * |t - s|) • wulff u (lineC c z s) := by
      rw [smul_wulff]; exact wulff_mono fun i => by linarith [abs_nonneg (t - s)]
    have B := Bs.exp_smul (2 * |t - s|)
    have a1 := B.covR_mono h1 d
    have a2 := Bs.loss_mono B h0 d
    simp only [loss] at a2
    rw [toReal_volume_smul, ← Real.exp_natCast_mul] at a2
    have a3 := H.volume_line_le hz hs
    have a4 : |t - s| ≤ 1 / 4 := (abs_sub _ _).trans (by linarith)
    have a5 : Real.exp ((2 : ℕ) * (2 * |t - s|)) - 1 ≤ 8 * |t - s| := by
      have := Real.abs_exp_sub_one_le (x := (2 : ℕ) * (2 * |t - s|)) (by rw [abs_of_nonneg (by positivity)]; push_cast; linarith)
      rw [abs_of_nonneg (a := ((2 : ℕ) : ℝ) * (2 * |t - s|)) (by positivity)] at this
      have := (le_abs_self _).trans this
      push_cast at this ⊢; linarith
    have a6 : (Real.exp ((2 : ℕ) * (2 * |t - s|)) - 1) * (volume (wulff u (lineC c z s))).toReal ≤
        8 * |t - s| * (2 * (volume (wulff u c)).toReal) := mul_le_mul a5 a3 ENNReal.toReal_nonneg (by positivity)
    linarith
  refine abs_le.2 ⟨?_, key hs ht⟩
  have := key ht hs
  rw [abs_sub_comm] at this; linarith

/-- **The derivative of the integral along a ray.** -/
theorem IsNet.hasDerivAt_rayInt (H : IsNet α u c) (hz : ∀ i, |z i| ≤ 2) (he : 0 < e) (hw : w ≠ 0) :
    Integrable (fun x => Real.exp (e * x) * covD α u c z (Real.exp x • w)) ∧
      HasDerivAt (fun t => rayInt e (wulff u (lineC c z t)) w) (rayD e α u c z w) 0 := by
  have c0 : lineC c z 0 = c := by funext i; simp [lineC]
  have hw' : 0 < ‖w‖ := norm_pos_iff.2 hw
  obtain ⟨R, hR0, hR⟩ := H.isBody.exists_norm_le
  have hs : Icc (-(1 / 8) : ℝ) (1 / 8) ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (by norm_num) (by norm_num)
  have V0 : 0 ≤ (volume (wulff u c)).toReal := ENNReal.toReal_nonneg
  have hR' : ∀ t : ℝ, |t| ≤ 1 / 8 → ∀ x ∈ wulff u (lineC c z t), ‖x‖ ≤ 2 * R := fun t ht x hx => by
    have h := H.line_subset hz 0 t hx
    rw [c0, sub_zero] at h
    obtain ⟨y, hy, rfl⟩ := h
    have h2 := Real.abs_exp_sub_one_le (x := 2 * |t|) (by rw [abs_of_nonneg (by positivity)]; linarith)
    rw [abs_of_nonneg (a := 2 * |t|) (by positivity)] at h2
    have h3 : Real.exp (2 * |t|) ≤ 2 := by linarith [le_abs_self (Real.exp (2 * |t|) - 1)]
    change ‖Real.exp (2 * |t|) • y‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul h3 (hR y hy) (norm_nonneg _) (by norm_num)
  refine hasDerivAt_integral_of_dominated_loc_of_lip (F := fun t x => rayDens e (wulff u (lineC c z t)) w x)
    (bound := (Iic (Real.log (2 * (2 * R) / ‖w‖))).indicator fun x => Real.exp (e * x) * (16 * (volume (wulff u c)).toReal)) hs
    (Eventually.of_forall fun t => ((H.congr _).isBody.measurable_rayDens e w).aestronglyMeasurable)
    ((H.congr _).isBody.integrable_rayDens he hw)
    (Measurable.aestronglyMeasurable (Measurable.mul (by fun_prop) ((H.measurable_covD z).comp (by fun_prop))))
    (ae_of_all _ fun x => ?_) (integrable_exp_indicator he _ _) ?_
  · refine LipschitzOnWith.of_dist_le_mul fun t ht s hs => ?_
    have ht : |t| ≤ 1 / 8 := abs_le.2 ht
    have hs : |s| ≤ 1 / 8 := abs_le.2 hs
    rw [Real.dist_eq, Real.dist_eq, Real.coe_nnabs, rayDens, rayDens, ← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _)]
    by_cases h : x ∈ Iic (Real.log (2 * (2 * R) / ‖w‖))
    · rw [indicator_of_mem h, abs_of_nonneg (a := Real.exp (e * x) * (16 * (volume (wulff u c)).toReal)) (by positivity), mul_assoc]
      exact mul_le_mul_of_nonneg_left (H.covR_line_sub_le hz hs ht _) (Real.exp_pos _).le
    · rw [indicator_of_notMem h]
      rw [mem_Iic, not_le, Real.log_lt_iff_lt_exp (by positivity), div_lt_iff₀ hw'] at h
      have hn : 2 * (2 * R) < ‖Real.exp x • w‖ := by rwa [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      rw [(H.congr _).isBody.covR_eq_zero (hR' t ht) hn, (H.congr _).isBody.covR_eq_zero (hR' s hs) hn]; simp
  · filter_upwards [ae_ne_exp H w] with x hx
    exact (H.hasDerivAt_covR z hx).const_mul _

end InverseConstants
