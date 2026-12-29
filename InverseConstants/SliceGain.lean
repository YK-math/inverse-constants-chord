/-
Copyright (c) 2026 YK-math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: YK-math
-/
module

public import InverseConstants.SliceGap

/-!
# The integral of the interpolated slices

For the pair of polygons with logarithmic support numbers `c ∓ ε z` the integral of the geometric means of the slices is smaller than
the pair volume of the polygon `c` by a multiple of the variance of `z`.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal Pointwise

namespace InverseConstants

variable {ι : Type} [Fintype ι] {u : ι → Dir} {c z : ι → ℝ} {a r R t ε τ : ℝ}

/-- The relative width of the outer part of a cell. -/
noncomputable def width (z : ι → ℝ) (r R t ε τ : ℝ) (i : ι) : ℝ := τ * r / (8 * R) * (t - ε * z i) ^ 2

/-- A polygon between two disks together with a pair of nearby polygons and a small scale. -/
structure SliceData (u : ι → Dir) (c z : ι → ℝ) (r R t ε τ : ℝ) : Prop where
  poly : IsPolygon u c
  minus : IsBody (wulff u fun i => c i - ε * z i)
  plus : IsBody (wulff u fun i => c i + ε * z i)
  r_pos : 0 < r
  r_le : r ≤ R
  ball : Metric.closedBall 0 r ⊆ wulff u c
  le : ∀ x ∈ wulff u c, ‖x‖ ≤ R
  ball_minus : Metric.closedBall 0 (r / 2) ⊆ wulff u fun i => c i - ε * z i
  ball_plus : Metric.closedBall 0 (r / 2) ⊆ wulff u fun i => c i + ε * z i
  τ_pos : 0 < τ
  τ_le : Real.exp |t| * (2 * R * τ) ≤ r / 2
  sq_le : ∀ i, τ * (t - ε * z i) ^ 2 ≤ 2

namespace SliceData

variable (H : SliceData u c z r R t ε τ)

include H

omit [Fintype ι] in
lemma R_pos : 0 < R := H.r_pos.trans_le H.r_le

omit [Fintype ι] in
lemma two_mul_le : 2 * R * τ ≤ r / 2 := by
  have h1 : 1 ≤ Real.exp |t| := Real.one_le_exp (abs_nonneg t)
  have h2 : 0 < 2 * R * τ := by have := H.R_pos; have := H.τ_pos; positivity
  nlinarith [H.τ_le]

lemma le_exp (i : ι) : r ≤ Real.exp (c i) := by
  have h := H.poly.isBody.le_supp H.r_pos.le H.ball (u i)
  rwa [← H.poly.isBody.exp_logSupp, H.poly.logSupp_eq] at h

lemma exp_le (i : ι) : Real.exp (c i) ≤ R := by
  rw [← H.poly.logSupp_eq i, H.poly.isBody.exp_logSupp]
  exact H.poly.isBody.supp_le fun x hx => (proj_le_norm _ _).trans (H.le x hx)

omit [Fintype ι] in
lemma width_nonneg (i : ι) : 0 ≤ width z r R t ε τ i := by
  have := H.R_pos; have := H.τ_pos; have := H.r_pos
  unfold width; positivity

lemma mul_width_le (i : ι) : Real.exp (c i) * width z r R t ε τ i ≤ τ * r / 8 * (t - ε * z i) ^ 2 := by
  refine (mul_le_mul_of_nonneg_right (H.exp_le i) (H.width_nonneg i)).trans (le_of_eq ?_)
  have := H.R_pos.ne'
  rw [width]; field_simp

lemma mul_width_le' (i : ι) : Real.exp (c i) * width z r R t ε τ i ≤ r / 4 := by
  refine (H.mul_width_le i).trans ?_
  nlinarith [mul_le_mul_of_nonneg_left (H.sq_le i) H.r_pos.le]

lemma width_mem (i : ι) : width z r R t ε τ i ∈ Icc (0 : ℝ) 1 := by
  refine ⟨H.width_nonneg i, ?_⟩
  have h1 := H.mul_width_le' i
  have h2 := H.le_exp i
  have h3 := H.width_nonneg i
  have h4 := H.r_pos
  by_contra hc
  push Not at hc
  nlinarith

lemma norm_le {p : Plane × Plane} (hp : p ∈ gapSet (outer u c (width z r R t ε τ)) τ (τ * r / 4)) : ‖p.1‖ ≤ 2 * R * τ := by
  obtain ⟨h1, h2⟩ := hp
  obtain ⟨i, hi⟩ := mem_iUnion.1 h1
  have h3 := H.le _ hi.1.1
  have e : p.1 = (p.1 + τ • p.2) - τ • p.2 := by module
  have h4 : ‖p.1‖ ≤ ‖p.1 + τ • p.2‖ + ‖τ • p.2‖ := by
    conv_lhs => rw [e]
    exact norm_sub_le _ _
  rw [norm_smul, Real.norm_of_nonneg H.τ_pos.le] at h4
  nlinarith [mul_le_mul_of_nonneg_left h3 H.τ_pos.le, mul_le_mul_of_nonneg_left H.r_le H.τ_pos.le, H.τ_pos, H.r_pos]

lemma covR_mul_le_sub (hBM : LogBrunnMinkowski 1) {d : Plane} (hd : ‖d‖ ≤ 2 * R * τ) :
    √(covR (wulff u fun i => c i - ε * z i) (Real.exp (-t) • d) * covR (wulff u fun i => c i + ε * z i) (Real.exp t • d)) +
      (volume (Prod.mk d ⁻¹' gapSet (outer u c (width z r R t ε τ)) τ (τ * r / 4))).toReal ≤ covR (wulff u c) d := by
  have hB := H.poly.isBody
  have hr := H.r_pos
  have hτ := H.τ_pos
  have hsm : ∀ s, s ≤ |t| → ‖Real.exp s • d‖ ≤ r / 2 := fun s hs => by
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact (mul_le_mul (Real.exp_le_exp.2 hs) hd (norm_nonneg _) (Real.exp_pos _).le).trans H.τ_le
  have d1 := hsm (-t) (neg_le_abs t)
  have d2 := hsm t (le_abs_self t)
  set T := outer u c (width z r R t ε τ) with hT
  set A : Set Plane := Prod.mk d ⁻¹' gapSet T τ (τ * r / 4) with hA
  have mA : MeasurableSet A := measurable_prodMk_left (measurableSet_gapSet (measurableSet_outer _) _ _)
  set A' : Set Plane := (fun x => x + -((1 / 2 : ℝ) • d)) ⁻¹' A with hA'
  have mA' : MeasurableSet A' := (measurable_add_const _) mA
  have vA' : volume A' = volume A := measure_preimage_add_right _ _ _
  have hpd : ∀ i, proj (u i) d / 2 ≤ r / 4 := fun i => by linarith [proj_le_norm (u i) d, H.two_mul_le]
  have sub : A' ⊆ sliceBody (wulff u c) d := by
    intro x hx
    obtain ⟨h1, h2⟩ : x + -((1 / 2 : ℝ) • d) ∈ T ∧ ‖d + τ • (x + -((1 / 2 : ℝ) • d))‖ ≤ τ * r / 4 := hx
    obtain ⟨i, hi⟩ := mem_iUnion.1 h1
    set y := x + -((1 / 2 : ℝ) • d) with hy
    have hyP : y ∈ wulff u c := hi.1.1
    have τ1 : τ ≤ 1 := by
      have := H.two_mul_le; have := H.r_le
      by_contra hc; push Not at hc
      nlinarith
    have hb : τ⁻¹ • (d + τ • y) ∈ wulff u c := H.ball (by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ hτ]; nlinarith)
    have h3 := hB.convex hyP hb (sub_nonneg.2 τ1) hτ.le (by ring)
    rw [smul_smul, mul_inv_cancel₀ hτ.ne', one_smul] at h3
    refine ⟨?_, ?_⟩
    · convert h3 using 1; rw [hy]; module
    · convert hyP using 1; rw [hy]; module
  have hS : volume (sliceBody (wulff u c) d \ A') ≠ ∞ :=
    measure_ne_top_of_subset (sdiff_subset.trans fun x hx => hx) (by
      have := (hB.isBody_sliceBody hr H.ball (d := d) (by linarith [H.two_mul_le])).volume_ne_top; exact this)
  have hSf : volume (sliceBody (wulff u c) d) ≠ ∞ :=
    (hB.isBody_sliceBody hr H.ball (d := d) (by linarith [H.two_mul_le])).volume_ne_top
  have key := covR_mul_le (S := sliceBody (wulff u c) d \ A') hBM H.minus H.plus (by linarith : 0 < r / 2) H.ball_minus
    H.ball_plus d1 d2 hS (fun x hx => by
      have hE : ∀ i, proj (u i) (Real.exp (-t) • d) / 2 ≤ supp (wulff u fun i => c i - ε * z i) (u i) := fun i => by
        linarith [proj_le_norm (u i) (Real.exp (-t) • d), H.minus.le_supp (by linarith) H.ball_minus (u i)]
      have hE' : ∀ i, proj (u i) (Real.exp t • d) / 2 ≤ supp (wulff u fun i => c i + ε * z i) (u i) := fun i => by
        linarith [proj_le_norm (u i) (Real.exp t • d), H.plus.le_supp (by linarith) H.ball_plus (u i)]
      refine ⟨?_, ?_⟩
      · have h0 : ∀ i, proj (u i) x ≤ Real.exp (c i) - proj (u i) d / 2 := fun i => by
          have := proj_le_of_slices H.minus H.plus (hx (u i)) (hE i) (hE' i) le_rfl
            (by rw [mul_zero]; exact mul_nonneg (proj_nonneg _ _) (sq_nonneg _)) (by linarith [hpd i, H.le_exp i])
          linarith
        have h1 : ∀ i, proj (u i) ((1 / 2 : ℝ) • d) = proj (u i) d / 2 := fun i => by
          rw [proj_smul]; norm_num; ring
        refine ⟨fun i => ?_, fun i => ?_⟩
        · have := proj_add_le (u i) x ((1 / 2 : ℝ) • d); rw [h1] at this; linarith [h0 i]
        · have := proj_add_le (u i) x (-((1 / 2 : ℝ) • d)); rw [proj_neg, h1, ← sub_eq_add_neg] at this; linarith [h0 i]
      · intro hxA
        obtain ⟨h1, h2⟩ : x + -((1 / 2 : ℝ) • d) ∈ T ∧ ‖d + τ • (x + -((1 / 2 : ℝ) • d))‖ ≤ τ * r / 4 := hxA
        obtain ⟨i, hi⟩ := mem_iUnion.1 h1
        set y := x + -((1 / 2 : ℝ) • d) with hy
        set D := Real.exp (c i) * width z r R t ε τ i with hD
        have hyi : Real.exp (c i) - D < proj (u i) y := by
          have h3 : 1 - width z r R t ε τ i < relProj u c i y := hi.2
          rw [← not_le, relProj_le_iff, not_le] at h3
          rw [hD]; linarith
        have hD4 := H.mul_width_le' i
        have hc := H.le_exp i
        have hp : τ * r / 2 ≤ proj (u i) d := by
          have h4 := proj_add_le (u i) (d + τ • y) (-d)
          rw [proj_neg, show d + τ • y + -d = τ • y by module, proj_smul, abs_of_pos hτ] at h4
          have h5 := (proj_le_norm (u i) (d + τ • y)).trans h2
          have h6 : 3 / 4 * r ≤ proj (u i) y := by linarith
          nlinarith [mul_le_mul_of_nonneg_left h6 hτ.le]
        have h7 := proj_le_of_slices (D := D) H.minus H.plus (hx (u i)) (hE i) (hE' i)
          (mul_nonneg (Real.exp_pos _).le (H.width_nonneg i))
          (by
            have h8 := H.mul_width_le i
            have h9 := mul_le_mul_of_nonneg_right hp (sq_nonneg (t - ε * z i))
            linarith) (by linarith [hpd i])
        have h8 := proj_add_le (u i) x (-((1 / 2 : ℝ) • d))
        rw [proj_neg, proj_smul, ← hy, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h8
        linarith)
  rw [measure_sdiff sub mA'.nullMeasurableSet (measure_ne_top_of_subset sub hSf),
    ENNReal.toReal_sub_of_le (measure_mono sub) hSf, hB.volume_sliceBody, vA'] at key
  have h0 : 0 ≤ covR (wulff u c) d - (volume A).toReal := by
    rw [← hB.volume_sliceBody, ← vA', sub_nonneg]; exact ENNReal.toReal_mono hSf (measure_mono sub)
  have := Real.sqrt_le_sqrt key
  rw [Real.sqrt_sq h0] at this
  linarith

/-- **The integral of the interpolated slices.** -/
theorem integral_le [DecidableEq ι] (hBM : ∀ q ∈ Icc (1 : ℝ) 3, LogBrunnMinkowski q) :
    (∫ d in Metric.closedBall 0 (2 * R * τ), √(covR (wulff u fun i => c i - ε * z i) (Real.exp (-t) • d) *
      covR (wulff u fun i => c i + ε * z i) (Real.exp t • d))) +
      Real.pi * τ ^ 3 * r ^ 3 / (128 * R) * (∑ i, weight areaFun u c i * (t - ε * z i) ^ 2) * (volume (wulff u c)).toReal ≤
      pairVol (wulff u c) (2 * R * τ) := by
  have hB := H.poly.isBody
  have hr := H.r_pos
  have hτ := H.τ_pos
  have hR := H.R_pos
  set T := outer u c (width z r R t ε τ) with hT
  set f : Plane → ℝ := fun d => √(covR (wulff u fun i => c i - ε * z i) (Real.exp (-t) • d) *
      covR (wulff u fun i => c i + ε * z i) (Real.exp t • d)) with hf
  have mf : Measurable f := by
    have m1 : Measurable fun d => covR (wulff u fun i => c i - ε * z i) (Real.exp (-t) • d) :=
      H.minus.measurable_covR.comp (measurable_const_smul _)
    have m2 : Measurable fun d => covR (wulff u fun i => c i + ε * z i) (Real.exp t • d) :=
      H.plus.measurable_covR.comp (measurable_const_smul _)
    exact (m1.mul m2).sqrt
  have hTP : T ⊆ wulff u c := iUnion_subset fun i => inter_subset_left.trans inter_subset_left
  have hTf : volume T ≠ ∞ := measure_ne_top_of_subset hTP hB.volume_ne_top
  have h1 : (∫⁻ d in Metric.closedBall 0 (2 * R * τ), ENNReal.ofReal (f d)) +
      volume (Metric.closedBall (0 : Plane) (τ * r / 4)) * volume T ≤ ENNReal.ofReal (pairVol (wulff u c) (2 * R * τ)) := by
    rw [← lintegral_gapSet (measurableSet_outer _) τ (fun p hp => H.norm_le hp), hB.ofReal_pairVol,
      ← lintegral_add_left mf.ennreal_ofReal]
    refine setLIntegral_mono' Metric.isClosed_closedBall.measurableSet fun d hd => ?_
    have h2 := H.covR_mul_le_sub (hBM 1 (by norm_num)) (mem_closedBall_zero_iff.1 hd)
    have h3 : volume (Prod.mk d ⁻¹' gapSet (outer u c (width z r R t ε τ)) τ (τ * r / 4)) ≠ ∞ :=
      measure_ne_top_of_subset (fun y hy => hy.1) hTf
    rw [← ENNReal.ofReal_toReal h3, ← ENNReal.ofReal_add (Real.sqrt_nonneg _) ENNReal.toReal_nonneg]
    exact (ENNReal.ofReal_le_ofReal h2).trans (hB.ofReal_covR d).le
  have fin : ∫⁻ d in Metric.closedBall 0 (2 * R * τ), ENNReal.ofReal (f d) ≠ ∞ :=
    ((le_self_add.trans h1).trans_lt ENNReal.ofReal_lt_top).ne
  have fin2 : volume (Metric.closedBall (0 : Plane) (τ * r / 4)) * volume T ≠ ∞ := ENNReal.mul_ne_top measure_closedBall_lt_top.ne hTf
  have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
  rw [ENNReal.toReal_add fin fin2, ENNReal.toReal_mul, volume_closedBall_toReal (by positivity),
    ENNReal.toReal_ofReal (pairVol_nonneg _ _), ← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun d => Real.sqrt_nonneg _)
      mf.aestronglyMeasurable] at h2
  have h3 := le_volume_outer hBM H.poly H.width_mem
  have e : ∑ i, weight areaFun u c i * width z r R t ε τ i = τ * r / (8 * R) * ∑ i, weight areaFun u c i * (t - ε * z i) ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_; rw [width]; ring
  rw [e] at h3
  have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ Real.pi * (τ * r / 4) ^ 2 by positivity)
  refine le_trans (add_le_add_right (le_trans (le_of_eq ?_) h4) _) h2
  field_simp; ring

end SliceData

end InverseConstants
