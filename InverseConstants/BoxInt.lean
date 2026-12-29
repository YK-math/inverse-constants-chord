/-
Copyright (c) 2026 YK-math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: YK-math
-/
module

public import InverseConstants.Box

@[expose] public section

/-!
# The chord integral of a rectangle as a convolution

With the logarithm of the tangent of the direction as variable, the chord integrals of the rectangles of a fixed area are the values
of the convolution of a fixed even weight with the profile.
-/

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace InverseConstants

variable {q p t : ℝ}

/-- The weight `(2 cosh u) ^ (p / 2 - 1)`. -/
noncomputable def wt (p u : ℝ) : ℝ := (2 * Real.cosh u) ^ (p / 2 - 1)

/-- The convolution of the weight and the profile. -/
noncomputable def boxFun (p x : ℝ) : ℝ := ∫ u, wt p u * profile p (x + u)

lemma two_cosh (u : ℝ) : 2 * Real.cosh u = Real.exp u + Real.exp (-u) := by rw [Real.cosh_eq]; ring

lemma two_cosh_pos (u : ℝ) : 0 < 2 * Real.cosh u := by have := Real.cosh_pos u; positivity

lemma wt_pos (p u : ℝ) : 0 < wt p u := Real.rpow_pos_of_pos (two_cosh_pos u) _

/-- The direction with logarithmic cotangent `u`. -/
noncomputable def angle (u : ℝ) : ℝ := Real.arctan (Real.exp (-u))

lemma angle_injective : Function.Injective angle := fun a b h => by
  have := Real.exp_injective (Real.arctan_injective h)
  linarith

lemma range_angle : angle '' univ = Ioo 0 (Real.pi / 2) := by
  ext θ
  constructor
  · rintro ⟨u, -, rfl⟩
    refine ⟨?_, Real.arctan_lt_pi_div_two _⟩
    rw [angle, ← Real.arctan_zero]
    exact Real.arctan_strictMono (Real.exp_pos _)
  · intro h
    have ht := Real.tan_pos_of_pos_of_lt_pi_div_two h.1 h.2
    refine ⟨-Real.log (Real.tan θ), mem_univ _, ?_⟩
    rw [angle, neg_neg, Real.exp_log ht, Real.arctan_tan (by linarith [h.1, Real.pi_pos]) h.2]

lemma cos_mul_sin_angle (u : ℝ) : Real.cos (angle u) * Real.sin (angle u) = (2 * Real.cosh u)⁻¹ := by
  have h : 0 < 1 + Real.exp (-u) ^ 2 := by positivity
  have e : Real.exp u * Real.exp (-u) = 1 := by rw [← Real.exp_add]; simp
  rw [angle, Real.cos_arctan, Real.sin_arctan, div_mul_div_comm, Real.mul_self_sqrt h.le, one_mul, two_cosh, div_eq_iff h.ne',
    inv_mul_eq_div, eq_div_iff (by positivity)]
  linear_combination e

lemma cos_div_sin_angle (u : ℝ) : Real.log (Real.cos (angle u) / Real.sin (angle u)) = u := by
  have h : 0 < 1 + Real.exp (-u) ^ 2 := by positivity
  rw [angle, Real.cos_arctan, Real.sin_arctan, div_div_div_cancel_right₀ (Real.sqrt_pos.2 h).ne', one_div, Real.log_inv, Real.log_exp,
    neg_neg]

lemma hasDerivAt_angle (u : ℝ) : HasDerivAt angle (-(2 * Real.cosh u)⁻¹) u := by
  have h := (Real.hasDerivAt_arctan (Real.exp (-u))).comp u ((Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_neg u))
  refine h.congr_deriv ?_
  have e : Real.exp u * Real.exp (-u) = 1 := by rw [← Real.exp_add]; simp
  have h' : 0 < 1 + Real.exp (-u) ^ 2 := by positivity
  rw [two_cosh, mul_neg_one, mul_neg, neg_inj, one_div, inv_mul_eq_div, div_eq_iff h'.ne', inv_mul_eq_div,
    eq_div_iff (by positivity)]
  linear_combination e

lemma chord_box_pi_sub (t θ s : ℝ) : chord (box t) (Real.pi - θ) s = chord (box t) θ (-s) := by
  unfold chord
  congr 3
  ext τ
  have e1 : linePt (Real.pi - θ) s τ 0 = linePt θ (-s) τ 0 := by
    rw [linePt_zero, linePt_zero, Real.cos_pi_sub, Real.sin_pi_sub]; ring
  have e2 : linePt (Real.pi - θ) s τ 1 = -linePt θ (-s) τ 1 := by
    rw [linePt_one, linePt_one, Real.cos_pi_sub, Real.sin_pi_sub]; ring
  simp only [box, mem_ofPred_eq, e1, e2, abs_neg]

/-- **The chord integral of a rectangle.** -/
theorem chordInt_box (hq : 1 ≤ q) (t : ℝ) : chordInt q (box t) = 2 ^ (q + 2) * boxFun (q - 1) (2 * t) := by
  have hK := isBody_box t
  obtain ⟨R, hR0, hR⟩ := hK.exists_norm_le
  have i := integrableOn_chord hK.measurableSet (by linarith : 0 < q) hR0.le hR
  set G : ℝ → ℝ := fun θ => ∫ s, chord (box t) θ s ^ q with hG
  have e1 : chordInt q (box t) = ∫ θ in Ioc 0 Real.pi, G θ := by
    unfold chordInt
    rw [Measure.volume_eq_prod] at i ⊢
    rw [setIntegral_prod _ i]
    simp only [setIntegral_univ, hG]
  have iG : IntegrableOn G (Ioc 0 Real.pi) := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ] at i
    exact i.integral_prod_left
  have hsym : ∀ θ, G (Real.pi - θ) = G θ := fun θ => by
    simp only [hG, chord_box_pi_sub]
    exact integral_neg_eq_self (fun s => chord (box t) θ s ^ q) volume
  have hp := Real.pi_pos
  have iI : IntervalIntegrable G volume 0 Real.pi := (intervalIntegrable_iff_integrableOn_Ioc_of_le hp.le).2 iG
  have i1 : IntervalIntegrable G volume 0 (Real.pi / 2) := iI.mono_set (by
    rw [uIcc_of_le (by linarith), uIcc_of_le hp.le]; exact Icc_subset_Icc_right (by linarith))
  have i2 : IntervalIntegrable G volume (Real.pi / 2) Real.pi := iI.mono_set (by
    rw [uIcc_of_le (by linarith), uIcc_of_le hp.le]; exact Icc_subset_Icc_left (by linarith))
  have e2 : ∫ θ in (Real.pi / 2)..Real.pi, G θ = ∫ θ in (0 : ℝ)..(Real.pi / 2), G θ := by
    have := intervalIntegral.integral_comp_sub_left G Real.pi (a := 0) (b := Real.pi / 2)
    simp only [hsym, sub_zero] at this
    rw [this]; congr 1; ring
  have e3 : ∫ θ in (0 : ℝ)..(Real.pi / 2), G θ = 2 ^ (q + 1) * boxFun (q - 1) (2 * t) := by
    rw [intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo, ← range_angle,
      integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ (fun u _ => (hasDerivAt_angle u).hasDerivWithinAt)
        angle_injective.injOn, setIntegral_univ, boxFun, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    have h1 : angle u ∈ Ioo 0 (Real.pi / 2) := range_angle ▸ mem_image_of_mem _ (mem_univ u)
    have hS := Real.sin_pos_of_pos_of_lt_pi h1.1 (by linarith [h1.2])
    have hc := Real.cos_pos_of_mem_Ioo ⟨by linarith [h1.1], h1.2⟩
    have h2 := two_cosh_pos u
    simp only [hG]
    rw [integral_chord_box hS hc hq, cos_mul_sin_angle, cos_div_sin_angle, abs_neg, abs_of_pos (inv_pos.2 h2), smul_eq_mul, wt,
      Real.inv_rpow h2.le, Real.rpow_neg h2.le, inv_inv, Real.rpow_sub_one h2.ne']
    ring
  rw [e1, ← intervalIntegral.integral_of_le hp.le, ← intervalIntegral.integral_add_adjacent_intervals i1 i2, e2, e3,
    show q + 2 = q + 1 + 1 by ring, Real.rpow_add_one (by norm_num) (q + 1)]
  ring

end InverseConstants
