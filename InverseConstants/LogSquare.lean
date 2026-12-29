/-
Copyright (c) 2026 YK-math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: YK-math
-/
module

public import Mathlib

@[expose] public section

/-!
# The logarithmic energy of the square in the direction of a linear form

The closed form of the energy as a function of the logarithm of the ratio of the coefficients is even and convex, its
second derivative decreases on the half line, and hence so do its second differences.
-/

open Set Filter Topology

namespace InverseConstants

/-- `2 * cosh (v / 2)`. -/
noncomputable def cc (v : ℝ) : ℝ := 2 * Real.cosh (v / 2)

/-- `2 * sinh (v / 2)`. -/
noncomputable def ss (v : ℝ) : ℝ := 2 * Real.sinh (v / 2)

lemma cc_pos (v : ℝ) : 0 < cc v := by have := Real.cosh_pos (v / 2); unfold cc; positivity

lemma ss_pos {v : ℝ} (hv : 0 < v) : 0 < ss v := by have := Real.sinh_pos_iff.2 (half_pos hv); unfold ss; positivity

lemma cc_sq (v : ℝ) : cc v ^ 2 = ss v ^ 2 + 4 := by
  have := Real.cosh_sq (v / 2)
  unfold cc ss; linear_combination 4 * this

lemma cc_neg (v : ℝ) : cc (-v) = cc v := by unfold cc; rw [neg_div, Real.cosh_neg]
lemma ss_neg (v : ℝ) : ss (-v) = -ss v := by unfold ss; rw [neg_div, Real.sinh_neg]; ring

lemma hasDerivAt_cc (v : ℝ) : HasDerivAt cc (ss v / 2) v := by
  have h := ((Real.hasDerivAt_cosh (v / 2)).comp v ((hasDerivAt_id' v).div_const 2)).const_mul 2
  exact h.congr_deriv (by unfold ss; ring)

lemma hasDerivAt_ss (v : ℝ) : HasDerivAt ss (cc v / 2) v := by
  have h := ((Real.hasDerivAt_sinh (v / 2)).comp v ((hasDerivAt_id' v).div_const 2)).const_mul 2
  exact h.congr_deriv (by unfold cc; ring)

/-- The derivative of `x ^ n * log x` for `n ≥ 2`, also at the origin. -/
lemma hasDerivAt_pow_mul_log (n : ℕ) (x : ℝ) :
    HasDerivAt (fun x => x ^ (n + 2) * Real.log x) ((n + 2) * (x ^ (n + 1) * Real.log x) + x ^ (n + 1)) x := by
  rcases eq_or_ne x 0 with rfl | hx
  · have h : HasDerivAt (fun x : ℝ => x * (x ^ n * (x * Real.log x))) (0 : ℝ) 0 := by
      have c : ContinuousAt (fun x : ℝ => x ^ n * (x * Real.log x)) 0 := ((continuous_pow n).mul Real.continuous_mul_log).continuousAt
      rw [hasDerivAt_iff_tendsto_slope]
      have := c.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
      simp only [zero_mul, mul_zero] at this
      refine this.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      rw [slope_def_field]
      field_simp [show y ≠ 0 from hy]
      ring
    refine (h.congr_deriv (by simp)).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
    simp only; ring
  · have h := (hasDerivAt_pow (n + 2) x).mul (Real.hasDerivAt_log hx)
    refine h.congr_deriv ?_
    push_cast
    rw [pow_succ x (n + 1), mul_assoc _ x, mul_inv_cancel₀ hx]; ring

/-- The closed form of the energy. -/
noncomputable def gfun (v : ℝ) : ℝ :=
  (cc v ^ 4 * Real.log (cc v) + ss v ^ 4 * Real.log (ss v) - v * (cc v * ss v * (cc v ^ 2 + ss v ^ 2) / 2)) / 12

/-- Its derivative. -/
noncomputable def gfun₁ (v : ℝ) : ℝ :=
  (2 * ss v * (cc v ^ 3 * Real.log (cc v)) + 2 * cc v * (ss v ^ 3 * Real.log (ss v)) - v * (4 + 2 * (cc v ^ 2 * ss v ^ 2))) / 12

/-- Its second derivative. -/
noncomputable def gfun₂ (v : ℝ) : ℝ :=
  (cc v ^ 2 * (cc v ^ 2 + 3 * ss v ^ 2) * Real.log (cc v) + (ss v ^ 2 + 3 * cc v ^ 2) * (ss v ^ 2 * Real.log (ss v)) - 4 -
    v * (2 * (cc v * ss v * (cc v ^ 2 + ss v ^ 2)))) / 12

/-- Its third derivative. -/
noncomputable def gfun₃ (v : ℝ) : ℝ :=
  (cc v * ss v * ((5 * cc v ^ 2 + 3 * ss v ^ 2) * Real.log (cc v) + (3 * cc v ^ 2 + 5 * ss v ^ 2) * Real.log (ss v)) -
    v * (16 + 8 * (cc v ^ 2 * ss v ^ 2))) / 12

lemma gfun_neg (v : ℝ) : gfun (-v) = gfun v := by
  unfold gfun; rw [cc_neg, ss_neg, Real.log_neg_eq_log]; ring

lemma gfun₂_neg (v : ℝ) : gfun₂ (-v) = gfun₂ v := by
  unfold gfun₂; rw [cc_neg, ss_neg, Real.log_neg_eq_log]; ring

lemma gfun₁_neg (v : ℝ) : gfun₁ (-v) = -gfun₁ v := by
  unfold gfun₁; rw [cc_neg, ss_neg, Real.log_neg_eq_log]; ring

lemma hasDerivAt_gfun (v : ℝ) : HasDerivAt gfun (gfun₁ v) v := by
  have hc := hasDerivAt_cc v
  have hs := hasDerivAt_ss v
  have h1 := (hasDerivAt_pow_mul_log 2 (cc v)).comp v hc
  have h2 := (hasDerivAt_pow_mul_log 2 (ss v)).comp v hs
  have h3 := (hasDerivAt_id' v).mul (((hc.mul hs).mul ((hc.pow 2).add (hs.pow 2))).div_const 2)
  refine (((h1.add h2).sub h3).div_const 12).congr_deriv ?_
  have e := cc_sq v
  unfold gfun₁
  push_cast
  simp only [Pi.mul_apply, Pi.add_apply, Pi.pow_apply]
  linear_combination (v * (- cc v ^ 2 + ss v ^ 2 - 4) / 48) * e

lemma hasDerivAt_gfun₁ (v : ℝ) : HasDerivAt gfun₁ (gfun₂ v) v := by
  have hc := hasDerivAt_cc v
  have hs := hasDerivAt_ss v
  have h1 := (hs.const_mul 2).mul ((hasDerivAt_pow_mul_log 1 (cc v)).comp v hc)
  have h2 := (hc.const_mul 2).mul ((hasDerivAt_pow_mul_log 1 (ss v)).comp v hs)
  have h3 := (hasDerivAt_id' v).mul ((((hc.pow 2).mul (hs.pow 2)).const_mul 2).const_add 4)
  refine (((h1.add h2).sub h3).div_const 12).congr_deriv ?_
  unfold gfun₂
  push_cast
  simp only [Pi.mul_apply, Pi.pow_apply, Function.comp_apply]
  ring

lemma hasDerivAt_gfun₂ {v : ℝ} (hv : 0 < v) : HasDerivAt gfun₂ (gfun₃ v) v := by
  have hc := hasDerivAt_cc v
  have hs := hasDerivAt_ss v
  have pc := cc_pos v
  have ps := ss_pos hv
  have h1 := ((hc.pow 2).mul ((hc.pow 2).add ((hs.pow 2).const_mul 3))).mul (hc.log pc.ne')
  have h2 := ((hs.pow 2).add ((hc.pow 2).const_mul 3)).mul ((hs.pow 2).mul (hs.log ps.ne'))
  have h3 := (hasDerivAt_id' v).mul (((hc.mul hs).mul ((hc.pow 2).add (hs.pow 2))).const_mul 2)
  refine ((((h1.add h2).sub_const 4).sub h3).div_const 12).congr_deriv ?_
  have e := cc_sq v
  unfold gfun₃
  push_cast
  simp only [Pi.mul_apply, Pi.add_apply, Pi.pow_apply]
  field_simp
  linear_combination (v * (cc v ^ 2 - ss v ^ 2 + 4) * (-2)) * e

lemma continuous_cc : Continuous cc := continuous_iff_continuousAt.2 fun v => (hasDerivAt_cc v).continuousAt
lemma continuous_ss : Continuous ss := continuous_iff_continuousAt.2 fun v => (hasDerivAt_ss v).continuousAt

lemma continuous_gfun : Continuous gfun := continuous_iff_continuousAt.2 fun v => (hasDerivAt_gfun v).continuousAt

lemma continuous_gfun₂ : Continuous gfun₂ := by
  have c1 := continuous_cc
  have c2 := continuous_ss
  have c3 : Continuous fun v => ss v ^ 2 * Real.log (ss v) := by
    have : Continuous fun v => ss v * (ss v * Real.log (ss v)) := c2.mul (Real.continuous_mul_log.comp c2)
    refine this.congr fun v => by ring
  have c4 : Continuous fun v => Real.log (cc v) := c1.log fun v => (cc_pos v).ne'
  unfold gfun₂
  fun_prop

/-- The variables `x = exp (-v)` and the logarithms. -/
lemma cc_ss_exp (v : ℝ) (hv : 0 < v) : ∃ x E : ℝ, 0 < x ∧ x < 1 ∧ 0 < E ∧ E ^ 2 * x = 1 ∧ cc v = E * (1 + x) ∧ ss v = E * (1 - x) ∧
    Real.log (cc v) = v / 2 + Real.log (1 + x) ∧ Real.log (ss v) = v / 2 + Real.log (1 - x) := by
  have e1 : Real.exp (-(v / 2)) = Real.exp (v / 2) * Real.exp (-v) := by rw [← Real.exp_add]; congr 1; ring
  have h1 : Real.exp (-v) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have h0 := Real.exp_pos (-v)
  have hc : cc v = Real.exp (v / 2) * (1 + Real.exp (-v)) := by unfold cc; rw [Real.cosh_eq, e1]; ring
  have hs : ss v = Real.exp (v / 2) * (1 - Real.exp (-v)) := by unfold ss; rw [Real.sinh_eq, e1]; ring
  refine ⟨Real.exp (-v), Real.exp (v / 2), h0, h1, Real.exp_pos _, ?_, hc, hs, ?_, ?_⟩
  · rw [← Real.exp_natCast_mul, ← Real.exp_add]; norm_num; ring
  · rw [hc, Real.log_mul (Real.exp_pos _).ne' (by linarith), Real.log_exp]
  · rw [hs, Real.log_mul (Real.exp_pos _).ne' (by linarith), Real.log_exp]

/-- The estimates of the two logarithms. -/
lemma log_estimates {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    x + x ^ 2 / 2 + x ^ 3 / 3 ≤ -Real.log (1 - x) ∧ Real.log (1 + x) ≤ x - x ^ 2 / 2 + x ^ 3 / 3 ∧
      2 * x ≤ Real.log (1 + x) - Real.log (1 - x) ∧ -Real.log (1 - x ^ 2) ≤ x ^ 2 / (1 - x ^ 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := Real.hasSum_pow_div_log_of_abs_lt_one (x := x) (by rwa [abs_of_pos h0])
    have := h.summable.sum_le_tsum (Finset.range 3) fun i _ => by positivity
    rw [h.tsum_eq] at this
    norm_num [Finset.sum_range_succ] at this
    linarith
  · have hd : ∀ y ∈ Ici (0 : ℝ), HasDerivAt (fun y => y - y ^ 2 / 2 + y ^ 3 / 3 - Real.log (1 + y)) (y ^ 3 / (1 + y)) y := fun y hy => by
      have hy : (0 : ℝ) ≤ y := hy
      have h1 : 1 + y ≠ 0 := by positivity
      refine ((((hasDerivAt_id' y).sub ((hasDerivAt_pow 2 y).div_const 2)).add ((hasDerivAt_pow 3 y).div_const 3)).sub
        (((hasDerivAt_id' y).const_add 1).log h1)).congr_deriv ?_
      field_simp; ring
    have hm : MonotoneOn (fun y => y - y ^ 2 / 2 + y ^ 3 / 3 - Real.log (1 + y)) (Ici (0 : ℝ)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun y hy => (hd y hy).continuousAt.continuousWithinAt)
        (fun y hy => ?_) fun y hy => ?_
      · rw [interior_Ici] at hy; exact (hd y (le_of_lt hy)).differentiableAt.differentiableWithinAt
      · rw [interior_Ici] at hy
        have hy : (0 : ℝ) < y := hy
        rw [(hd y hy.le).deriv]; positivity
    have := hm (mem_Ici.2 le_rfl) (mem_Ici.2 h0.le) h0.le
    norm_num at this
    linarith
  · have h := Real.hasSum_log_sub_log_of_abs_lt_one (x := x) (by rwa [abs_of_pos h0])
    have := h.summable.sum_le_tsum (Finset.range 1) fun i _ => by positivity
    rw [h.tsum_eq] at this
    norm_num [Finset.sum_range_succ] at this
    linarith
  · have h2 : 0 < 1 - x ^ 2 := by nlinarith
    have := Real.log_le_sub_one_of_pos (inv_pos.2 h2)
    rw [Real.log_inv] at this
    refine this.trans (le_of_eq ?_)
    field_simp; ring

lemma gfun₃_nonpos {v : ℝ} (hv : 0 < v) : gfun₃ v ≤ 0 := by
  obtain ⟨x, E, h0, h1, hE, hEx, hc, hs, lc, ls⟩ := cc_ss_exp v hv
  obtain ⟨a1, a2, -, -⟩ := log_estimates h0 h1
  unfold gfun₃
  rw [lc, ls, hc, hs]
  set A := -Real.log (1 - x) with hA
  set B := Real.log (1 + x) with hB
  have hA' : Real.log (1 - x) = -A := by rw [hA, neg_neg]
  rw [hA']
  have hE2 : E ^ 2 = 1 / x := by rw [eq_div_iff h0.ne', hEx]
  have key : 2 * (1 + x ^ 2) * (B - A) + x * (A + B) ≤ 0 := by
    nlinarith [mul_le_mul_of_nonneg_right a1 (show 0 ≤ 2 * (1 + x ^ 2) - x by nlinarith),
      mul_le_mul_of_nonneg_right a2 (show 0 ≤ 2 * (1 + x ^ 2) + x by positivity), pow_pos h0 4, pow_pos h0 5]
  have e : E * (1 + x) * (E * (1 - x)) * ((5 * (E * (1 + x)) ^ 2 + 3 * (E * (1 - x)) ^ 2) * (v / 2 + B) +
      (3 * (E * (1 + x)) ^ 2 + 5 * (E * (1 - x)) ^ 2) * (v / 2 + -A)) - v * (16 + 8 * ((E * (1 + x)) ^ 2 * (E * (1 - x)) ^ 2)) =
      4 * (1 - x ^ 2) / x ^ 2 * (2 * (1 + x ^ 2) * (B - A) + x * (A + B)) - 16 * x ^ 2 * v := by
    have e2 : E * (1 + x) * (E * (1 - x)) = (1 - x ^ 2) / x := by
      rw [show E * (1 + x) * (E * (1 - x)) = E ^ 2 * (1 - x ^ 2) by ring, hE2]; ring
    rw [e2, mul_pow, mul_pow, hE2]
    field_simp
    ring
  rw [e]
  have h2 : 0 ≤ 4 * (1 - x ^ 2) / x ^ 2 := div_nonneg (by nlinarith) (by positivity)
  have h3 := mul_nonneg h2 (neg_nonneg.2 key)
  have h4 : 0 ≤ 16 * x ^ 2 * v := by positivity
  linarith

/-- The second derivative decreases on the half line. -/
lemma antitoneOn_gfun₂ : AntitoneOn gfun₂ (Ici 0) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ici 0) continuous_gfun₂.continuousOn (fun v hv => ?_) fun v hv => ?_
  · rw [interior_Ici] at hv; exact (hasDerivAt_gfun₂ hv).differentiableAt.differentiableWithinAt
  · rw [interior_Ici] at hv; rw [(hasDerivAt_gfun₂ hv).deriv]; exact gfun₃_nonpos hv

lemma gfun₂_nonneg_of_large {v : ℝ} (hv : 1 ≤ v) : 0 ≤ gfun₂ v := by
  obtain ⟨x, E, h0, h1, hE, hEx, hc, hs, lc, ls⟩ := cc_ss_exp v (by linarith)
  obtain ⟨-, -, a3, a4⟩ := log_estimates h0 h1
  have hE2 : E ^ 2 = 1 / x := by rw [eq_div_iff h0.ne', hEx]
  have hx : 3 * x ^ 2 ≤ 1 := by
    have h2 : Real.log x = -v := by
      have h3 : Real.log (cc v) + Real.log (ss v) = v + Real.log (1 - x ^ 2) := by
        rw [lc, ls, show 1 - x ^ 2 = (1 + x) * (1 - x) by ring, Real.log_mul (by linarith) (by linarith)]; ring
      have h4 : cc v * ss v = (1 - x ^ 2) / x := by
        rw [hc, hs, show E * (1 + x) * (E * (1 - x)) = E ^ 2 * (1 - x ^ 2) by ring, hE2]; ring
      rw [← Real.log_mul (cc_pos v).ne' (ss_pos (by linarith)).ne', h4, Real.log_div (by nlinarith) h0.ne'] at h3
      linarith
    have h5 : x ≤ 1 / 2 := by
      by_contra h
      have := Real.log_lt_log (by norm_num) (not_le.1 h)
      rw [h2, one_div, Real.log_inv] at this
      linarith [Real.log_two_lt_d9]
    nlinarith
  have hp : 0 < 1 - x ^ 2 := by nlinarith
  have e4 : Real.log (1 - x ^ 2) = Real.log (1 + x) + Real.log (1 - x) := by
    rw [show 1 - x ^ 2 = (1 + x) * (1 - x) by ring, Real.log_mul (by linarith) (by linarith)]
  rw [e4] at a4
  unfold gfun₂
  rw [lc, ls, hc, hs]
  set A := Real.log (1 - x)
  set B := Real.log (1 + x)
  have e : (E * (1 + x)) ^ 2 * ((E * (1 + x)) ^ 2 + 3 * (E * (1 - x)) ^ 2) * (v / 2 + B) +
      ((E * (1 - x)) ^ 2 + 3 * (E * (1 + x)) ^ 2) * ((E * (1 - x)) ^ 2 * (v / 2 + A)) - 4 -
      v * (2 * (E * (1 + x) * (E * (1 - x)) * ((E * (1 + x)) ^ 2 + (E * (1 - x)) ^ 2))) =
      8 * x ^ 2 * v + 4 * (1 + x ^ 4) / x ^ 2 * (B + A) + 4 * (1 + x ^ 2) / x * (B - A) - 4 := by
    have e2 : E * (1 + x) * (E * (1 - x)) = (1 - x ^ 2) / x := by
      rw [show E * (1 + x) * (E * (1 - x)) = E ^ 2 * (1 - x ^ 2) by ring, hE2]; ring
    rw [e2, mul_pow, mul_pow, hE2]
    field_simp
    ring
  rw [e]
  have b1 : 4 * (1 + x ^ 4) / x ^ 2 * -(B + A) ≤ 4 * (1 + x ^ 4) / x ^ 2 * (x ^ 2 / (1 - x ^ 2)) :=
    mul_le_mul_of_nonneg_left a4 (by positivity)
  have b2 : 4 * (1 + x ^ 2) / x * (2 * x) ≤ 4 * (1 + x ^ 2) / x * (B - A) := mul_le_mul_of_nonneg_left a3 (by positivity)
  have b3 : 0 ≤ 8 * x ^ 2 * v := by positivity
  have b4 : 4 * (1 + x ^ 2) / x * (2 * x) - 4 * (1 + x ^ 4) / x ^ 2 * (x ^ 2 / (1 - x ^ 2)) - 4 =
      4 * x ^ 2 * (1 - 3 * x ^ 2) / (1 - x ^ 2) := by field_simp; ring
  have b5 : 0 ≤ 4 * x ^ 2 * (1 - 3 * x ^ 2) / (1 - x ^ 2) := div_nonneg (mul_nonneg (by positivity) (by linarith)) hp.le
  linarith

lemma gfun₂_nonneg (v : ℝ) : 0 ≤ gfun₂ v := by
  have h : ∀ v, 0 ≤ v → 0 ≤ gfun₂ v := fun v hv =>
    (gfun₂_nonneg_of_large (le_max_right v 1)).trans (antitoneOn_gfun₂ hv (hv.trans (le_max_left _ _)) (le_max_left _ _))
  rcases le_total 0 v with hv | hv
  · exact h v hv
  · rw [← gfun₂_neg]; exact h _ (by linarith)

/-- The second difference of the energy. -/
noncomputable def gdiff (h v : ℝ) : ℝ := gfun (v + h) + gfun (v - h) - 2 * gfun v

lemma gdiff_neg (h v : ℝ) : gdiff h (-v) = gdiff h v := by
  unfold gdiff
  rw [gfun_neg, show -v + h = -(v - h) by ring, show -v - h = -(v + h) by ring, gfun_neg, gfun_neg]; ring

lemma continuous_gdiff (h : ℝ) : Continuous (gdiff h) := by have := continuous_gfun; unfold gdiff; fun_prop

lemma gfun₂_le_of_abs {a b : ℝ} (h : |a| ≤ |b|) : gfun₂ b ≤ gfun₂ a := by
  have e : ∀ a, gfun₂ |a| = gfun₂ a := fun a => by
    rcases abs_choice a with h | h <;> rw [h]; exact gfun₂_neg a
  rw [← e a, ← e b]; exact antitoneOn_gfun₂ (abs_nonneg a) (abs_nonneg b) h

lemma hasDerivAt_gdiff (h v : ℝ) : HasDerivAt (gdiff h) (gfun₁ (v + h) + gfun₁ (v - h) - 2 * gfun₁ v) v :=
  (((hasDerivAt_gfun _).comp_add_const v h).add ((hasDerivAt_gfun _).comp_sub_const v h)).sub ((hasDerivAt_gfun v).const_mul 2)

/-- **The second differences decrease on the half line.** -/
lemma antitoneOn_gdiff {h : ℝ} (hh : 0 ≤ h) : AntitoneOn (gdiff h) (Ici 0) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ici 0) (continuous_gdiff h).continuousOn
    (fun v _ => (hasDerivAt_gdiff h v).differentiableAt.differentiableWithinAt) fun v hv => ?_
  rw [interior_Ici] at hv
  have hv : (0 : ℝ) < v := hv
  rw [(hasDerivAt_gdiff h v).deriv]
  have hd : ∀ u : ℝ, HasDerivAt (fun u => gfun₁ (v + u) + gfun₁ (v - u) - 2 * gfun₁ v) (gfun₂ (v + u) - gfun₂ (v - u)) u := fun u =>
    ((((hasDerivAt_gfun₁ _).comp_const_add v u).add ((hasDerivAt_gfun₁ _).comp_const_sub v u)).sub_const _).congr_deriv (by ring)
  have ha : AntitoneOn (fun u => gfun₁ (v + u) + gfun₁ (v - u) - 2 * gfun₁ v) (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) (fun u _ => (hd u).continuousAt.continuousWithinAt)
      (fun u _ => (hd u).differentiableAt.differentiableWithinAt) fun u hu => ?_
    rw [interior_Ici] at hu
    have hu : (0 : ℝ) < u := hu
    rw [(hd u).deriv, sub_nonpos]
    refine gfun₂_le_of_abs ?_
    rw [abs_of_pos (by positivity : 0 < v + u), abs_le]; constructor <;> linarith
  have := ha (mem_Ici.2 le_rfl) (mem_Ici.2 hh) hh
  simp only [add_zero, sub_zero] at this
  linarith

lemma gdiff_nonneg {h : ℝ} (hh : 0 ≤ h) (v : ℝ) : 0 ≤ gdiff h v := by
  have hd : ∀ u : ℝ, HasDerivAt (fun u => gdiff u v) (gfun₁ (v + u) - gfun₁ (v - u)) u := fun u =>
    ((((hasDerivAt_gfun _).comp_const_add v u).add ((hasDerivAt_gfun _).comp_const_sub v u)).sub_const _).congr_deriv (by ring)
  have mono : Monotone gfun₁ := monotone_of_deriv_nonneg (fun v => (hasDerivAt_gfun₁ v).differentiableAt)
    fun v => by rw [(hasDerivAt_gfun₁ v).deriv]; exact gfun₂_nonneg v
  have ha : MonotoneOn (fun u => gdiff u v) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun u _ => (hd u).continuousAt.continuousWithinAt)
      (fun u _ => (hd u).differentiableAt.differentiableWithinAt) fun u hu => ?_
    rw [interior_Ici] at hu
    have hu : (0 : ℝ) < u := hu
    rw [(hd u).deriv, sub_nonneg]
    exact mono (by linarith)
  have := ha (mem_Ici.2 le_rfl) (mem_Ici.2 hh) hh
  refine le_trans (le_of_eq ?_) this
  simp only [gdiff, add_zero, sub_zero]; ring

end InverseConstants
