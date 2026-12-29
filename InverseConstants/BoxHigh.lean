/-
Copyright (c) 2026 YK-math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: YK-math
-/
module

public import InverseConstants.BoxDeriv

@[expose] public section

/-!
# Rectangles near the upper end of the exponents

An integration by parts puts both derivatives of the convolution on the weight. The variance of the hyperbolic tangent has the right
sign, and the second variation at the rectangle with ratio `H` of the sides is at most `e H ^ e d₊(H)` up to a factor that depends
only on the distance `e` of the exponent from `3`.
-/

open Set Filter Topology MeasureTheory

namespace InverseConstants

variable {p b x : ℝ}

/-! ### The derivatives of the weight -/

/-- The first derivative of the weight. -/
noncomputable def wt₁ (p u : ℝ) : ℝ := (p / 2 - 1) * (Real.sinh u / Real.cosh u) * wt p u

/-- The second derivative of the weight. -/
noncomputable def wt₂ (p u : ℝ) : ℝ :=
  ((p / 2 - 1) ^ 2 * (Real.sinh u / Real.cosh u) ^ 2 + (p / 2 - 1) * (1 / Real.cosh u ^ 2)) * wt p u

lemma hasDerivAt_wt (p u : ℝ) : HasDerivAt (wt p) (wt₁ p u) u := by
  have h := ((Real.hasDerivAt_cosh u).const_mul 2).rpow_const (p := p / 2 - 1) (Or.inl (two_cosh_pos u).ne')
  refine h.congr_deriv ?_
  have := Real.cosh_pos u
  rw [Real.rpow_sub_one (two_cosh_pos u).ne', wt₁, wt]
  field_simp

lemma hasDerivAt_tanh' (u : ℝ) : HasDerivAt (fun u => Real.sinh u / Real.cosh u) (1 / Real.cosh u ^ 2) u := by
  refine ((Real.hasDerivAt_sinh u).div (Real.hasDerivAt_cosh u) (Real.cosh_pos u).ne').congr_deriv ?_
  congr 1; linear_combination Real.cosh_sq_sub_sinh_sq u

lemma hasDerivAt_wt₁ (p u : ℝ) : HasDerivAt (wt₁ p) (wt₂ p u) u := by
  refine (((hasDerivAt_tanh' u).const_mul (p / 2 - 1)).mul (hasDerivAt_wt p u)).congr_deriv ?_
  rw [wt₂, wt₁]; ring

lemma sq_tanh_le (u : ℝ) : (Real.sinh u / Real.cosh u) ^ 2 ≤ 1 := by
  rw [div_pow, div_le_one (pow_pos (Real.cosh_pos u) 2)]
  linarith [Real.cosh_sq_sub_sinh_sq u]

lemma abs_tanh_le' (u : ℝ) : |Real.sinh u / Real.cosh u| ≤ 1 := by
  have h := sq_tanh_le u
  rwa [← sq_abs, sq_le_one_iff₀ (abs_nonneg _)] at h

lemma continuous_tanh' : Continuous fun u : ℝ => Real.sinh u / Real.cosh u :=
  Real.continuous_sinh.div Real.continuous_cosh fun u => (Real.cosh_pos u).ne'

lemma continuous_sech : Continuous fun u : ℝ => 1 / Real.cosh u ^ 2 :=
  continuous_const.div (Real.continuous_cosh.pow 2) fun u => (pow_pos (Real.cosh_pos u) 2).ne'

lemma sech_le_one (u : ℝ) : 1 / Real.cosh u ^ 2 ≤ 1 := by
  rw [div_le_one (pow_pos (Real.cosh_pos u) 2)]
  exact one_le_pow₀ (Real.one_le_cosh u)

/-- Integrability of a bounded factor against the weight and a dominated function. -/
lemma integrable_bdd_mul_wt (hp : p ∈ Icc (0 : ℝ) 2) {g f : ℝ → ℝ} (hg : Continuous g) {B : ℝ} (hB : ∀ u, |g u| ≤ B) (hf : Continuous f)
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ s, |f s| ≤ C * profile p s) (x : ℝ) : Integrable fun u => g u * (wt p u * f (x + u)) :=
  (integrable_wt_mul hp hf hC h x).bdd_mul hg.aestronglyMeasurable (ae_of_all _ hB)

/-- The average of the hyperbolic tangent, not normalized. -/
noncomputable def tanhInt (p x : ℝ) : ℝ := ∫ u, Real.sinh u / Real.cosh u * (wt p u * profile p (x + u))

/-- The average of the square of the hyperbolic tangent, not normalized. -/
noncomputable def tanhSqInt (p x : ℝ) : ℝ := ∫ u, (Real.sinh u / Real.cosh u) ^ 2 * (wt p u * profile p (x + u))

/-- The average of the square of the hyperbolic secant, not normalized. -/
noncomputable def sechInt (p x : ℝ) : ℝ := ∫ u, 1 / Real.cosh u ^ 2 * (wt p u * profile p (x + u))

lemma integrable_tanhInt (hp : p ∈ Icc (0 : ℝ) 2) (x : ℝ) :
    Integrable fun u => Real.sinh u / Real.cosh u * (wt p u * profile p (x + u)) :=
  integrable_bdd_mul_wt hp continuous_tanh' abs_tanh_le' (continuous_profile p) one_pos.le (abs_profile_le hp) x

lemma integrable_tanhSqInt (hp : p ∈ Icc (0 : ℝ) 2) (x : ℝ) :
    Integrable fun u => (Real.sinh u / Real.cosh u) ^ 2 * (wt p u * profile p (x + u)) :=
  integrable_bdd_mul_wt hp (continuous_tanh'.pow 2) (B := 1) (fun u => by rw [abs_of_nonneg (sq_nonneg _)]; exact sq_tanh_le u)
    (continuous_profile p) one_pos.le (abs_profile_le hp) x

lemma integrable_sechInt (hp : p ∈ Icc (0 : ℝ) 2) (x : ℝ) :
    Integrable fun u => 1 / Real.cosh u ^ 2 * (wt p u * profile p (x + u)) :=
  integrable_bdd_mul_wt hp continuous_sech (B := 1)
    (fun u => by rw [abs_of_pos (one_div_pos.2 (pow_pos (Real.cosh_pos u) 2))]; exact sech_le_one u)
    (continuous_profile p) one_pos.le (abs_profile_le hp) x

lemma boxFun₁_eq (hp : p ∈ Icc (0 : ℝ) 2) (x : ℝ) : boxFun₁ p x = (1 - p / 2) * tanhInt p x := by
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable (u := wt p) (v := fun u => profile p (x + u)) (u' := wt₁ p)
    (v' := fun u => profile₁ p (x + u)) (fun u _ => hasDerivAt_wt p u) (fun u _ => (hasDerivAt_profile hp.1 (x + u)).comp_const_add x u)
    (integrable_boxFun₁ hp x) (((integrable_tanhInt hp x).const_mul (p / 2 - 1)).congr (ae_of_all _ fun u => by
      simp only [Pi.mul_apply, wt₁]; ring)) (integrable_boxFun hp x)
  rw [boxFun₁, h, tanhInt, ← integral_const_mul, ← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  simp only [wt₁]; ring

lemma boxFun₂_eq (hp : p ∈ Icc (0 : ℝ) 2) (x : ℝ) :
    boxFun₂ p x = (1 - p / 2) ^ 2 * tanhSqInt p x - (1 - p / 2) * sechInt p x := by
  have i1 : Integrable fun u => wt₁ p u * profile₁ p (x + u) :=
    ((integrable_bdd_mul_wt hp continuous_tanh' abs_tanh_le' (continuous_profile₁ p) hp.1 (abs_profile₁_le hp) x).const_mul
      (p / 2 - 1)).congr (ae_of_all _ fun u => by simp only [wt₁]; ring)
  have i2 : Integrable fun u => wt₂ p u * profile p (x + u) :=
    (((integrable_tanhSqInt hp x).const_mul ((p / 2 - 1) ^ 2)).add ((integrable_sechInt hp x).const_mul (p / 2 - 1))).congr
      (ae_of_all _ fun u => by simp only [Pi.add_apply, wt₂]; ring)
  have i3 : Integrable fun u => wt₁ p u * profile p (x + u) :=
    ((integrable_tanhInt hp x).const_mul (p / 2 - 1)).congr (ae_of_all _ fun u => by simp only [wt₁]; ring)
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable (u := wt p) (v := fun u => profile₁ p (x + u)) (u' := wt₁ p)
    (v' := fun u => profile₂ p (x + u)) (fun u _ => hasDerivAt_wt p u) (fun u _ => (hasDerivAt_profile₁ p (x + u)).comp_const_add x u)
    (integrable_boxFun₂ hp x) i1 (integrable_boxFun₁ hp x)
  have h' := integral_mul_deriv_eq_deriv_mul_of_integrable (u := wt₁ p) (v := fun u => profile p (x + u)) (u' := wt₂ p)
    (v' := fun u => profile₁ p (x + u)) (fun u _ => hasDerivAt_wt₁ p u) (fun u _ => (hasDerivAt_profile hp.1 (x + u)).comp_const_add x u)
    i1 i2 i3
  rw [boxFun₂, h, h', neg_neg, tanhSqInt, sechInt, ← integral_const_mul, ← integral_const_mul,
    ← integral_sub ((integrable_tanhSqInt hp x).const_mul _) ((integrable_sechInt hp x).const_mul _)]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  simp only [wt₂]; ring

/-- The variance is nonnegative. -/
lemma sq_tanhInt_le (hp : p ∈ Icc (0 : ℝ) 2) (x : ℝ) : tanhInt p x ^ 2 ≤ tanhSqInt p x * boxFun p x := by
  have hf := boxFun_pos hp x
  set m := tanhInt p x / boxFun p x with hm
  have h : 0 ≤ ∫ u, (Real.sinh u / Real.cosh u - m) ^ 2 * (wt p u * profile p (x + u)) :=
    integral_nonneg fun u => mul_nonneg (sq_nonneg _) (mul_pos (wt_pos p u) (profile_pos hp _)).le
  have e : ∫ u, (Real.sinh u / Real.cosh u - m) ^ 2 * (wt p u * profile p (x + u)) =
      tanhSqInt p x - 2 * m * tanhInt p x + m ^ 2 * boxFun p x := by
    have i0 : Integrable fun u => (Real.sinh u / Real.cosh u) ^ 2 * (wt p u * profile p (x + u)) -
        2 * m * (Real.sinh u / Real.cosh u * (wt p u * profile p (x + u))) :=
      (integrable_tanhSqInt hp x).sub ((integrable_tanhInt hp x).const_mul _)
    rw [tanhSqInt, tanhInt, boxFun, ← integral_const_mul, ← integral_const_mul,
      ← integral_sub (integrable_tanhSqInt hp x) ((integrable_tanhInt hp x).const_mul _),
      ← integral_add i0 ((integrable_boxFun hp x).const_mul _)]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    ring
  have h2 : m * boxFun p x = tanhInt p x := div_mul_cancel₀ _ hf.ne'
  rw [e] at h
  have h3 := mul_nonneg h hf.le
  have h4 : (tanhSqInt p x - 2 * m * tanhInt p x + m ^ 2 * boxFun p x) * boxFun p x =
      tanhSqInt p x * boxFun p x - tanhInt p x ^ 2 := by
    linear_combination (m * boxFun p x - tanhInt p x) * h2
  linarith

/-- The second variation is bounded by the average of the square of the hyperbolic secant. -/
lemma boxCurv_le_sech (hp : p ∈ Icc (0 : ℝ) 2) (x : ℝ) :
    boxCurv p x ≤ 4 / (p + 2) * ((1 - p / 2) * (sechInt p x / boxFun p x)) := by
  have hf := boxFun_pos hp x
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (by norm_num) (by linarith [hp.1]))
  rw [boxFun₁_eq hp, boxFun₂_eq hp]
  have h := sq_tanhInt_le hp x
  have e : (1 - p / 2) * (sechInt p x / boxFun p x) -
      (((1 - p / 2) * tanhInt p x / boxFun p x) ^ 2 - ((1 - p / 2) ^ 2 * tanhSqInt p x - (1 - p / 2) * sechInt p x) / boxFun p x) =
      (1 - p / 2) ^ 2 * (tanhSqInt p x * boxFun p x - tanhInt p x ^ 2) / boxFun p x ^ 2 := by
    field_simp; ring
  have : 0 ≤ (1 - p / 2) ^ 2 * (tanhSqInt p x * boxFun p x - tanhInt p x ^ 2) / boxFun p x ^ 2 :=
    div_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (sq_nonneg _)
  linarith

/-! ### The explicit coefficient -/

/-- The function `x arctan (1 / x) - (x ^ 2 / 2) log (1 + 1 / x ^ 2)`. -/
noncomputable def coefL (x : ℝ) : ℝ := x * Real.arctan x⁻¹ - x ^ 2 / 2 * Real.log (1 + x⁻¹ ^ 2)

/-- The coefficient of the upper end. -/
noncomputable def dPlus (H : ℝ) : ℝ := 2 / 3 * (coefL H⁻¹ + coefL H - 1 / 2)

lemma integral_split_even {f : ℝ → ℝ} (hf : Integrable f) : ∫ s, f s = ∫ s in Ioi (0 : ℝ), (f s + f (-s)) := by
  rw [integral_add hf.integrableOn hf.comp_neg.integrableOn, integral_comp_neg_Ioi, neg_zero, ← intervalIntegral.integral_Iic_add_Ioi
    (b := (0 : ℝ)) hf.integrableOn hf.integrableOn, add_comm]

lemma tendsto_exp_neg_atTop : Tendsto (fun s : ℝ => Real.exp (-s)) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot

lemma two_mul_cosh_sub (x s : ℝ) :
    2 * Real.cosh (s - x) = (1 + (Real.exp x * Real.exp (-s)) ^ 2) / (Real.exp x * Real.exp (-s)) := by
  have h : 0 < Real.exp x * Real.exp (-s) := by positivity
  rw [two_cosh, eq_div_iff h.ne', ← Real.exp_add, add_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_natCast_mul]
  congr 1
  · rw [← Real.exp_zero]; congr 1; ring
  · congr 1; push_cast; ring

lemma sech_sub (x s : ℝ) : 1 / Real.cosh (s - x) ^ 2 =
    4 * (Real.exp x * Real.exp (-s)) ^ 2 / (1 + (Real.exp x * Real.exp (-s)) ^ 2) ^ 2 := by
  have h : 0 < Real.exp x * Real.exp (-s) := by positivity
  have e := two_mul_cosh_sub x s
  have h2 : 0 < 1 + (Real.exp x * Real.exp (-s)) ^ 2 := by positivity
  rw [show Real.cosh (s - x) = (2 * Real.cosh (s - x)) / 2 by ring, e]
  field_simp; norm_num

/-- The antiderivative on the half line. -/
noncomputable def sechPrim (H v : ℝ) : ℝ :=
  -2 * v / (1 + (H * v) ^ 2) + 2 / H * Real.arctan (H * v) - 1 / H ^ 2 * (Real.log (1 + (H * v) ^ 2) + 1 / (1 + (H * v) ^ 2))

lemma hasDerivAt_sechPrim {H : ℝ} (hH : 0 < H) (v : ℝ) :
    HasDerivAt (sechPrim H) (4 * (H * v) ^ 2 * (1 - v / 2) / (1 + (H * v) ^ 2) ^ 2) v := by
  have h0 : 1 + (H * v) ^ 2 ≠ 0 := by positivity
  have h1 : HasDerivAt (fun v => H * v) H v := by simpa using (hasDerivAt_id' v).const_mul H
  have h2 : HasDerivAt (fun v => 1 + (H * v) ^ 2) (2 * (H * v) * H) v := by
    refine ((h1.pow 2).const_add 1).congr_deriv ?_; push_cast; ring
  have a1 := ((hasDerivAt_id' v).const_mul (-2)).div h2 h0
  have a2 := ((Real.hasDerivAt_arctan (H * v)).comp v h1).const_mul (2 / H)
  have a3 := ((h2.log h0).add ((hasDerivAt_const v (1 : ℝ)).div h2 h0)).const_mul (1 / H ^ 2)
  refine ((a1.add a2).sub a3).congr_deriv ?_
  field_simp; ring

lemma integral_sech_half (x : ℝ) :
    IntegrableOn (fun s => 1 / Real.cosh (s - x) ^ 2 * (Real.exp (-s) - 1 / 2 * Real.exp (-(2 * s)))) (Ioi 0) ∧
    ∫ s in Ioi (0 : ℝ), 1 / Real.cosh (s - x) ^ 2 * (Real.exp (-s) - 1 / 2 * Real.exp (-(2 * s))) =
      2 * coefL (Real.exp x)⁻¹ - 1 / (1 + Real.exp x ^ 2) := by
  set H := Real.exp x with hH
  have hH0 : 0 < H := Real.exp_pos x
  have d : ∀ s ∈ Ici (0 : ℝ), HasDerivAt (fun s => -sechPrim H (Real.exp (-s)))
      (1 / Real.cosh (s - x) ^ 2 * (Real.exp (-s) - 1 / 2 * Real.exp (-(2 * s)))) s := fun s _ => by
    have h1 := (hasDerivAt_sechPrim hH0 (Real.exp (-s))).comp s ((Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s))
    refine h1.neg.congr_deriv ?_
    rw [sech_sub, ← hH, show Real.exp (-(2 * s)) = Real.exp (-s) ^ 2 by rw [← Real.exp_natCast_mul]; push_cast; ring_nf]
    have : 1 + (H * Real.exp (-s)) ^ 2 ≠ 0 := by positivity
    field_simp
  have h0 : ∀ s ∈ Ioi (0 : ℝ), 0 ≤ 1 / Real.cosh (s - x) ^ 2 * (Real.exp (-s) - 1 / 2 * Real.exp (-(2 * s))) := fun s hs => by
    refine mul_nonneg (one_div_nonneg.2 (sq_nonneg _)) ?_
    have : Real.exp (-(2 * s)) ≤ Real.exp (-s) := Real.exp_le_exp.2 (by linarith [mem_Ioi.1 hs])
    linarith [Real.exp_pos (-s)]
  have l : Tendsto (fun s => -sechPrim H (Real.exp (-s))) atTop (𝓝 (-sechPrim H 0)) :=
    ((hasDerivAt_sechPrim hH0 0).continuousAt.tendsto.comp tendsto_exp_neg_atTop).neg
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' d h0 l, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' d h0 l, neg_zero, Real.exp_zero, coefL, sechPrim, sechPrim]
  simp only [mul_zero, mul_one, Real.arctan_zero, inv_inv, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
    Real.log_one, zero_add, div_one]
  have : 1 + H ^ 2 ≠ 0 := by positivity
  field_simp; ring

lemma profile_two (s : ℝ) : profile 2 s = Real.exp (-|s|) - 1 / 2 * Real.exp (-(2 * |s|)) := by
  rw [profile]; norm_num

/-- The integral that defines the upper coefficient. -/
lemma integral_sech_profile (x : ℝ) : ∫ u, 1 / Real.cosh u ^ 2 * profile 2 (x + u) = 3 * dPlus (Real.exp x) := by
  have i : Integrable fun u : ℝ => 1 / Real.cosh u ^ 2 * profile 2 (x + u) := by
    refine (integrable_sechInt (p := 2) ⟨by norm_num, le_rfl⟩ x).congr (ae_of_all _ fun u => ?_)
    simp [wt]
  have e : ∫ u, 1 / Real.cosh u ^ 2 * profile 2 (x + u) = ∫ s, 1 / Real.cosh (s - x) ^ 2 * profile 2 s := by
    rw [← integral_add_left_eq_self (fun s => 1 / Real.cosh (s - x) ^ 2 * profile 2 s) x]
    simp only [add_sub_cancel_left]
  have i' : Integrable fun s : ℝ => 1 / Real.cosh (s - x) ^ 2 * profile 2 s := by
    refine (i.comp_sub_right x).congr (ae_of_all _ fun s => ?_)
    simp only [add_sub_cancel]
  rw [e, integral_split_even i']
  have e2 : ∫ s in Ioi (0 : ℝ), (1 / Real.cosh (s - x) ^ 2 * profile 2 s + 1 / Real.cosh (-s - x) ^ 2 * profile 2 (-s)) =
      ∫ s in Ioi (0 : ℝ), (1 / Real.cosh (s - x) ^ 2 * (Real.exp (-s) - 1 / 2 * Real.exp (-(2 * s))) +
        1 / Real.cosh (s - -x) ^ 2 * (Real.exp (-s) - 1 / 2 * Real.exp (-(2 * s)))) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    simp only [profile_two, abs_neg, abs_of_pos (mem_Ioi.1 hs)]
    rw [show -s - x = -(s - -x) by ring, Real.cosh_neg]
  rw [e2, integral_add (integral_sech_half x).1 (integral_sech_half (-x)).1, (integral_sech_half x).2, (integral_sech_half (-x)).2,
    Real.exp_neg, inv_inv, dPlus]
  have := Real.exp_pos x
  field_simp; ring

lemma integral_profile_two (x : ℝ) : ∫ u, profile 2 (x + u) = 3 / 2 := by
  rw [integral_add_left_eq_self (fun s => profile 2 s) x]
  have h : ∀ s : ℝ, profile 2 s = (fun r => Real.exp (-r) - 1 / 2 * Real.exp (-(2 * r))) |s| := profile_two
  have d : ∀ s ∈ Ici (0 : ℝ), HasDerivAt (fun s => -Real.exp (-s) + 1 / 4 * Real.exp (-(2 * s)))
      (Real.exp (-s) - 1 / 2 * Real.exp (-(2 * s))) s := fun s _ => by
    have := (hasDerivAt_exp_neg_mul 1 s).neg.add ((hasDerivAt_exp_neg_mul 2 s).const_mul (1 / 4))
    simp only [one_mul] at this
    exact this.congr_deriv (by ring)
  have h0 : ∀ s ∈ Ioi (0 : ℝ), 0 ≤ Real.exp (-s) - 1 / 2 * Real.exp (-(2 * s)) := fun s hs => by
    have : Real.exp (-(2 * s)) ≤ Real.exp (-s) := Real.exp_le_exp.2 (by linarith [mem_Ioi.1 hs])
    linarith [Real.exp_pos (-s)]
  have l : Tendsto (fun s : ℝ => -Real.exp (-s) + 1 / 4 * Real.exp (-(2 * s))) atTop (𝓝 (-0 + 1 / 4 * 0)) :=
    tendsto_exp_neg_atTop.neg.add ((tendsto_exp_neg_atTop.comp (tendsto_id.const_mul_atTop two_pos)).const_mul _)
  simp_rw [h]
  rw [integral_comp_abs (f := fun r => Real.exp (-r) - 1 / 2 * Real.exp (-(2 * r))), integral_Ioi_of_hasDerivAt_of_nonneg' d h0 l]
  norm_num

/-! ### The uniform upper bound -/

lemma profile_eq (b s : ℝ) (hb : b < 2) : profile (2 - 2 * b) s =
    Real.exp (b * |s|) * (Real.exp (-|s|) - (1 - b) / (2 - b) * Real.exp (-(2 * |s|))) := by
  have : 2 - b ≠ 0 := by linarith
  rw [profile, mul_sub, mul_left_comm, ← Real.exp_add, ← Real.exp_add]
  congr 1
  · congr 1; ring
  · congr 1
    · rw [show 2 - 2 * b + 2 = 2 * (2 - b) by ring, show 2 - 2 * b = 2 * (1 - b) by ring, mul_div_mul_left _ _ two_ne_zero]
    · congr 1; ring

lemma profile_two_nonneg (s : ℝ) : 0 ≤ profile 2 s := (profile_pos ⟨by norm_num, le_rfl⟩ s).le

lemma le_profile (hb : b ∈ Icc (0 : ℝ) 1) (s : ℝ) : Real.exp (b * |s|) * profile 2 s ≤ profile (2 - 2 * b) s := by
  rw [profile_eq b s (by linarith [hb.2]), profile_two]
  refine mul_le_mul_of_nonneg_left (sub_le_sub_left (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le) _) (Real.exp_pos _).le
  rw [div_le_div_iff₀ (by linarith [hb.2]) two_pos]; linarith [hb.1]

lemma profile_le_two (hb : b ∈ Icc (0 : ℝ) 1) (s : ℝ) :
    profile (2 - 2 * b) s ≤ 2 / (2 - b) * (Real.exp (b * |s|) * profile 2 s) := by
  have h2 : 0 < 2 - b := by linarith [hb.2]
  rw [profile_eq b s (by linarith), profile_two, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  have h : Real.exp (-(2 * |s|)) ≤ Real.exp (-|s|) := Real.exp_le_exp.2 (by linarith [abs_nonneg s])
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ h2, sub_mul, div_mul_cancel₀ _ h2.ne']
  nlinarith [mul_nonneg hb.1 (sub_nonneg.2 h)]

lemma two_cosh_le (u : ℝ) : 2 * Real.cosh u ≤ 2 * Real.exp |u| := by
  rw [two_cosh]
  linarith [Real.exp_le_exp.2 (le_abs_self u), Real.exp_le_exp.2 (neg_le_abs u)]

lemma wt_le_exp (hb : 0 ≤ b) (u : ℝ) : wt (2 - 2 * b) u ≤ Real.exp (-(b * |u|)) := by
  rw [show -(b * |u|) = |u| * ((2 - 2 * b) / 2 - 1) by ring, Real.exp_mul]
  exact Real.rpow_le_rpow_of_nonpos (Real.exp_pos _) (exp_abs_le_two_cosh u) (by linarith)

lemma exp_le_wt (hb : 0 ≤ b) (u : ℝ) : Real.exp (-(b * |u|)) ≤ 2 ^ b * wt (2 - 2 * b) u := by
  have h : (2 * Real.exp |u|) ^ ((2 - 2 * b) / 2 - 1) ≤ wt (2 - 2 * b) u :=
    Real.rpow_le_rpow_of_nonpos (two_cosh_pos u) (two_cosh_le u) (by linarith)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h (by positivity))
  rw [show (2 - 2 * b) / 2 - 1 = -b by ring, Real.mul_rpow two_pos.le (Real.exp_pos _).le, ← mul_assoc, ← Real.rpow_add two_pos,
    add_neg_cancel, Real.rpow_zero, one_mul, ← Real.exp_mul]
  congr 1; ring

/-- **Rectangles near the upper end.** The second variation is at most `e H ^ e d₊(H)`, up to a factor that depends only on the
distance `e = 2 b` from the end. -/
theorem boxCurv_high_le (hb : b ∈ Icc (0 : ℝ) 1) (hx : 0 ≤ x) :
    boxCurv (2 - 2 * b) x ≤ 4 * 2 ^ b / (2 - b) ^ 2 * (2 * b * Real.exp (2 * b * x) * dPlus (Real.exp x)) := by
  have hp : 2 - 2 * b ∈ Icc (0 : ℝ) 2 := ⟨by linarith [hb.2], by linarith [hb.1]⟩
  have h2 : 0 < 2 - b := by linarith [hb.2]
  have hf := boxFun_pos hp x
  have hB : (0 : ℝ) < 2 ^ b := by positivity
  have i2 : Integrable fun u => profile 2 (x + u) := by
    refine (integrable_boxFun (p := 2) ⟨by norm_num, le_rfl⟩ x).congr (ae_of_all _ fun u => ?_)
    simp [wt]
  have is : Integrable fun u : ℝ => 1 / Real.cosh u ^ 2 * profile 2 (x + u) := by
    refine (integrable_sechInt (p := 2) ⟨by norm_num, le_rfl⟩ x).congr (ae_of_all _ fun u => ?_)
    simp [wt]
  have a1 : ∀ u, |x + u| ≤ x + |u| := fun u => (abs_add_le x u).trans (by rw [abs_of_nonneg hx])
  have a2 : ∀ u, |u| ≤ x + |x + u| := fun u => by
    have := abs_sub (x + u) x
    rw [add_sub_cancel_left, abs_of_nonneg hx] at this
    linarith
  have hS : sechInt (2 - 2 * b) x ≤ 2 / (2 - b) * Real.exp (b * x) * (3 * dPlus (Real.exp x)) := by
    rw [← integral_sech_profile, ← integral_const_mul]
    refine integral_mono (integrable_sechInt hp x) (is.const_mul _) fun u => ?_
    have k1 : wt (2 - 2 * b) u * profile (2 - 2 * b) (x + u) ≤ 2 / (2 - b) * Real.exp (b * x) * profile 2 (x + u) := by
      calc wt (2 - 2 * b) u * profile (2 - 2 * b) (x + u)
          ≤ Real.exp (-(b * |u|)) * (2 / (2 - b) * (Real.exp (b * |x + u|) * profile 2 (x + u))) :=
            mul_le_mul (wt_le_exp hb.1 u) (profile_le_two hb _) (profile_pos hp _).le (Real.exp_pos _).le
        _ = 2 / (2 - b) * (Real.exp (-(b * |u|)) * Real.exp (b * |x + u|)) * profile 2 (x + u) := by ring
        _ ≤ 2 / (2 - b) * Real.exp (b * x) * profile 2 (x + u) := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) (profile_two_nonneg _)
            rw [← Real.exp_add]
            exact Real.exp_le_exp.2 (by nlinarith [mul_le_mul_of_nonneg_left (a1 u) hb.1])
    calc 1 / Real.cosh u ^ 2 * (wt (2 - 2 * b) u * profile (2 - 2 * b) (x + u))
        ≤ 1 / Real.cosh u ^ 2 * (2 / (2 - b) * Real.exp (b * x) * profile 2 (x + u)) :=
          mul_le_mul_of_nonneg_left k1 (one_div_nonneg.2 (sq_nonneg _))
      _ = _ := by ring
  have hF : Real.exp (-(b * x)) * (3 / 2) ≤ 2 ^ b * boxFun (2 - 2 * b) x := by
    rw [← integral_profile_two x, ← integral_const_mul, boxFun, ← integral_const_mul]
    refine integral_mono (i2.const_mul _) ((integrable_boxFun hp x).const_mul _) fun u => ?_
    calc Real.exp (-(b * x)) * profile 2 (x + u)
        ≤ Real.exp (-(b * |u|)) * Real.exp (b * |x + u|) * profile 2 (x + u) := by
          refine mul_le_mul_of_nonneg_right ?_ (profile_two_nonneg _)
          rw [← Real.exp_add]
          exact Real.exp_le_exp.2 (by nlinarith [mul_le_mul_of_nonneg_left (a2 u) hb.1])
      _ = Real.exp (-(b * |u|)) * (Real.exp (b * |x + u|) * profile 2 (x + u)) := by ring
      _ ≤ 2 ^ b * wt (2 - 2 * b) u * profile (2 - 2 * b) (x + u) :=
          mul_le_mul (exp_le_wt hb.1 u) (le_profile hb _) (mul_nonneg (Real.exp_pos _).le (profile_two_nonneg _))
            (mul_pos hB (wt_pos _ _)).le
      _ = _ := by ring
  have hd : 0 ≤ dPlus (Real.exp x) := by
    have := integral_nonneg (μ := volume) fun u : ℝ => mul_nonneg (one_div_nonneg.2 (sq_nonneg (Real.cosh u))) (profile_two_nonneg (x + u))
    rw [integral_sech_profile] at this
    linarith
  have hq : sechInt (2 - 2 * b) x / boxFun (2 - 2 * b) x ≤ 4 * 2 ^ b / (2 - b) * Real.exp (2 * b * x) * dPlus (Real.exp x) := by
    rw [div_le_iff₀ hf]
    refine hS.trans ?_
    have e : Real.exp (2 * b * x) * Real.exp (-(b * x)) = Real.exp (b * x) := by rw [← Real.exp_add]; congr 1; ring
    calc 2 / (2 - b) * Real.exp (b * x) * (3 * dPlus (Real.exp x))
        = 4 / (2 - b) * Real.exp (2 * b * x) * dPlus (Real.exp x) * (Real.exp (-(b * x)) * (3 / 2)) := by rw [← e]; ring
      _ ≤ 4 / (2 - b) * Real.exp (2 * b * x) * dPlus (Real.exp x) * (2 ^ b * boxFun (2 - 2 * b) x) :=
          mul_le_mul_of_nonneg_left hF (by positivity)
      _ = _ := by ring
  refine (boxCurv_le_sech hp x).trans ?_
  have hb0 := hb.1
  calc 4 / (2 - 2 * b + 2) * ((1 - (2 - 2 * b) / 2) * (sechInt (2 - 2 * b) x / boxFun (2 - 2 * b) x))
      = 2 / (2 - b) * b * (sechInt (2 - 2 * b) x / boxFun (2 - 2 * b) x) := by
        rw [show 2 - 2 * b + 2 = 2 * (2 - b) by ring]; field_simp; ring
    _ ≤ 2 / (2 - b) * b * (4 * 2 ^ b / (2 - b) * Real.exp (2 * b * x) * dPlus (Real.exp x)) :=
        mul_le_mul_of_nonneg_left hq (by positivity)
    _ = _ := by field_simp

end InverseConstants
