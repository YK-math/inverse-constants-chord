/-
Copyright (c) 2026 YK-math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: YK-math
-/
module

public import Mathlib

/-!
# The profile of the lower end

For the exponent `e - 2` the integral over one direction of the square is a function of the logarithm of the ratio of the two
coefficients.  This file has this function and the upper bound of its second differences.
-/

@[expose] public section

open Set Filter Topology

namespace InverseConstants

/-- The derivative of a function of the absolute value. -/
lemma hasDerivAt_abs_comp {F F1 : ℝ → ℝ} (h1 : ∀ u, HasDerivAt F (F1 u) u) (h0 : F1 0 = 0) (v : ℝ) :
    HasDerivAt (fun v => F |v|) (if 0 ≤ v then F1 v else -F1 (-v)) v := by
  rcases lt_trichotomy v 0 with hv | rfl | hv
  · rw [ite_eq_right (not_le.2 hv)]
    have h := (h1 (-v)).comp v (hasDerivAt_neg v)
    refine (h.congr_deriv (by ring)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hv] with y hy
    rw [abs_of_neg hy]; rfl
  · rw [ite_eq_left le_rfl, h0]
    have h := h1 0
    rw [h0, hasDerivAt_iff_isLittleO] at h
    rw [hasDerivAt_iff_isLittleO]
    have c : Tendsto (fun x : ℝ => |x|) (𝓝 0) (𝓝 0) := by simpa using (continuous_abs.tendsto (0 : ℝ))
    have := h.comp_tendsto c
    simp only [Function.comp_def, smul_zero, sub_zero, abs_zero] at this ⊢
    exact this.of_abs_right
  · rw [ite_eq_left hv.le]
    refine (h1 v).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hv] with y hy
    rw [abs_of_pos hy]

/-- The second difference of a function of the absolute value. -/
lemma second_diff_abs {F F1 F2 : ℝ → ℝ} (h1 : ∀ u, HasDerivAt F (F1 u) u) (h2 : ∀ u, HasDerivAt F1 (F2 u) u) (h0 : F1 0 = 0)
    {v δ M : ℝ} (hδ : 0 ≤ δ) (hM : ∀ u, 0 ≤ u → |v| - δ ≤ u → u ≤ |v| + δ → F2 u ≤ M) :
    F |v + δ| + F |v - δ| - 2 * F |v| ≤ M * δ ^ 2 := by
  set G1 : ℝ → ℝ := fun v => if 0 ≤ v then F1 v else -F1 (-v) with hG1
  have hG : ∀ v, HasDerivAt (fun v => F |v|) (G1 v) v := fun v => hasDerivAt_abs_comp h1 h0 v
  have base : ∀ x y, 0 ≤ x → x ≤ y → |v| - δ ≤ x → y ≤ |v| + δ → F1 y - F1 x ≤ M * (y - x) := fun x y hx hxy hx' hy' => by
    refine (convex_Icc x y).image_sub_le_mul_sub_of_deriv_le (fun z _ => (h2 z).continuousAt.continuousWithinAt)
      (fun z _ => (h2 z).differentiableAt.differentiableWithinAt) (fun z hz => ?_) x ⟨le_rfl, hxy⟩ y ⟨hxy, le_rfl⟩ hxy
    rw [interior_Icc] at hz
    rw [(h2 z).deriv]
    exact hM z (hx.trans hz.1.le) (hx'.trans hz.1.le) (hz.2.le.trans hy')
  have v1 := neg_abs_le v
  have v2 := le_abs_self v
  have mono : ∀ x y, x ≤ y → v - δ ≤ x → y ≤ v + δ → G1 y - G1 x ≤ M * (y - x) := fun x y hxy hx hy => by
    have b3 : 0 ≤ v → |v| = v := abs_of_nonneg
    have b4 : v ≤ 0 → |v| = -v := abs_of_nonpos
    have b5 := le_total 0 v
    rcases le_or_gt 0 x with h | h
    · simp only [hG1, ite_eq_left h, ite_eq_left (h.trans hxy)]
      refine base x y h hxy ?_ (by linarith)
      rcases b5 with b | b
      · rw [b3 b]; exact hx
      · rw [b4 b]; linarith
    · rcases le_or_gt 0 y with h' | h'
      · simp only [hG1, ite_eq_left h', ite_eq_right (not_le.2 h)]
        have k : |v| - δ ≤ 0 := by
          rcases b5 with b | b
          · rw [b3 b]; linarith
          · rw [b4 b]; linarith
        have k1 := base 0 y le_rfl h' k (by linarith)
        have k2 := base 0 (-x) le_rfl (by linarith) k (by linarith)
        rw [h0] at k1 k2
        linarith
      · simp only [hG1, ite_eq_right (not_le.2 h), ite_eq_right (not_le.2 h')]
        have := base (-y) (-x) (by linarith) (by linarith) (by
          rcases b5 with b | b
          · rw [b3 b]; linarith
          · rw [b4 b]; linarith) (by linarith)
        linarith
  set φ : ℝ → ℝ := fun s => F |v + s| + F |v - s| - M * s ^ 2 with hφ
  have hd : ∀ s, HasDerivAt φ (G1 (v + s) - G1 (v - s) - M * (2 * s)) s := fun s => by
    have a1 := (hG (v + s)).comp s ((hasDerivAt_id' s).const_add v)
    have a2 := (hG (v - s)).comp s ((hasDerivAt_id' s).const_sub v)
    have a3 := ((hasDerivAt_pow 2 s).const_mul M)
    refine ((a1.add a2).sub a3).congr_deriv ?_
    push_cast; ring
  have an : AntitoneOn φ (Icc 0 δ) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 δ) (fun z _ => (hd z).continuousAt.continuousWithinAt)
      (fun z _ => (hd z).differentiableAt.differentiableWithinAt) fun z hz => ?_
    rw [interior_Icc] at hz
    rw [(hd z).deriv]
    have := mono (v - z) (v + z) (by linarith [hz.1]) (by linarith [hz.2]) (by linarith [hz.2])
    linarith
  have := an ⟨le_rfl, hδ⟩ ⟨hδ, le_rfl⟩ hδ
  simp only [hφ, add_zero, sub_zero] at this
  linarith

/-- The profile of one direction. -/
noncomputable def lowProf (e u : ℝ) : ℝ :=
  Real.exp (-(e / 2 * u)) / (e * (e + 1)) - Real.exp (-((1 + e / 2) * u)) / ((e + 1) * (e + 2))

/-- **The second difference of the profile.** -/
lemma lowProf_second {e v δ : ℝ} (he : 0 < e) (hδ : 0 ≤ δ) :
    lowProf e |v + δ| + lowProf e |v - δ| - 2 * lowProf e |v| ≤
      (e * (Real.exp (e / 2 * δ) * Real.exp (-(e / 2 * |v|))) - (2 + e) * Real.exp (-((1 + e / 2) * (|v| + δ)))) / (4 * (e + 1)) * δ ^ 2 := by
  have hx : ∀ a u : ℝ, HasDerivAt (fun u => Real.exp (-(a * u))) (-(a * Real.exp (-(a * u)))) u := fun a u => by
    have h := (((hasDerivAt_id' u).const_mul a).neg).exp
    refine h.congr_deriv ?_; simp; ring
  refine second_diff_abs (F1 := fun u => (Real.exp (-((1 + e / 2) * u)) - Real.exp (-(e / 2 * u))) / (2 * (e + 1)))
    (F2 := fun u => (e * Real.exp (-(e / 2 * u)) - (2 + e) * Real.exp (-((1 + e / 2) * u))) / (4 * (e + 1))) (fun u => ?_) (fun u => ?_)
    (by simp) hδ fun u h0 hu1 hu2 => ?_
  · refine (((hx (e / 2) u).div_const _).sub ((hx (1 + e / 2) u).div_const _)).congr_deriv ?_
    have : e + 2 ≠ 0 := by positivity
    field_simp; ring
  · refine (((hx (1 + e / 2) u).sub (hx (e / 2) u)).div_const _).congr_deriv ?_
    field_simp; ring
  · have a1 : Real.exp (-(e / 2 * u)) ≤ Real.exp (e / 2 * δ) * Real.exp (-(e / 2 * |v|)) := by
      rw [← Real.exp_add]; refine Real.exp_le_exp.2 ?_; nlinarith
    have a2 : Real.exp (-((1 + e / 2) * (|v| + δ))) ≤ Real.exp (-((1 + e / 2) * u)) := by
      refine Real.exp_le_exp.2 (neg_le_neg ?_); gcongr
    gcongr

end InverseConstants
