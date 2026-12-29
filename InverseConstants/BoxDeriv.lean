/-
Copyright (c) 2026 YK-math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: YK-math
-/
module

public import InverseConstants.BoxInt
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section

/-!
# The derivatives of the chord integral of a rectangle

The profile is twice continuously differentiable, although it is a function of the absolute value. Its derivatives are bounded by
multiples of the profile itself, uniformly in the exponent.
-/

open Set Filter Topology MeasureTheory

namespace InverseConstants

variable {p x : ℝ}

/-- The first derivative of the profile. -/
noncomputable def profile₁ (p s : ℝ) : ℝ :=
  if 0 ≤ s then -(p / 2) * (Real.exp (-(p / 2 * s)) - Real.exp (-((p + 2) / 2 * s)))
  else p / 2 * (Real.exp (p / 2 * s) - Real.exp ((p + 2) / 2 * s))

/-- The second derivative of the profile. -/
noncomputable def profile₂ (p s : ℝ) : ℝ :=
  p ^ 2 / 4 * Real.exp (-(p / 2 * |s|)) - p * (p + 2) / 4 * Real.exp (-((p + 2) / 2 * |s|))

lemma hasDerivAt_glue {f g h : ℝ → ℝ} {d a : ℝ} (hf : HasDerivAt f d a) (hg : HasDerivAt g d a) (h1 : ∀ x ≤ a, h x = f x)
    (h2 : ∀ x ≥ a, h x = g x) : HasDerivAt h d a := by
  have := (hf.hasDerivWithinAt (s := Iic a)).congr h1 (h1 a le_rfl) |>.union
    ((hg.hasDerivWithinAt (s := Ici a)).congr h2 (h2 a le_rfl))
  rwa [Iic_union_Ici, hasDerivWithinAt_univ] at this

lemma hasDerivAt_exp_mul (a s : ℝ) : HasDerivAt (fun s => Real.exp (a * s)) (a * Real.exp (a * s)) s := by
  have := ((hasDerivAt_id' s).const_mul a).exp
  rw [mul_one, mul_comm] at this
  exact this

lemma hasDerivAt_exp_neg_mul (a s : ℝ) : HasDerivAt (fun s => Real.exp (-(a * s))) (-(a * Real.exp (-(a * s)))) s := by
  have := ((hasDerivAt_id' s).const_mul a).neg.exp
  rw [mul_one] at this
  exact this.congr_deriv (by simp only [Pi.neg_apply]; ring)

/-- The derivative of a function that is given by different formulas on the two sides of the origin. -/
lemma hasDerivAt_two_sided {f g h : ℝ → ℝ} {d : ℝ → ℝ} (h1 : ∀ x ≤ 0, h x = f x) (h2 : ∀ x ≥ 0, h x = g x)
    (hf : ∀ x ≤ 0, HasDerivAt f (d x) x) (hg : ∀ x ≥ 0, HasDerivAt g (d x) x) (x : ℝ) : HasDerivAt h (d x) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · exact (hf x hx.le).congr_of_eventuallyEq (eventually_of_mem (Iio_mem_nhds hx) fun y hy => h1 y (le_of_lt hy))
  · exact hasDerivAt_glue (hf 0 le_rfl) (hg 0 le_rfl) h1 h2
  · exact (hg x hx.le).congr_of_eventuallyEq (eventually_of_mem (Ioi_mem_nhds hx) fun y hy => h2 y (le_of_lt hy))

lemma hasDerivAt_profile (hp : 0 ≤ p) (s : ℝ) : HasDerivAt (profile p) (profile₁ p s) s := by
  have hp2 : p + 2 ≠ 0 := by linarith
  refine hasDerivAt_two_sided (f := fun s => Real.exp (p / 2 * s) - p / (p + 2) * Real.exp ((p + 2) / 2 * s))
    (g := fun s => Real.exp (-(p / 2 * s)) - p / (p + 2) * Real.exp (-((p + 2) / 2 * s))) (fun x hx => ?_) (fun x hx => ?_)
    (fun x hx => ?_) (fun x hx => ?_) s
  · simp only [profile, abs_of_nonpos hx]; ring_nf
  · simp only [profile, abs_of_nonneg hx]
  · refine ((hasDerivAt_exp_mul (p / 2) x).sub ((hasDerivAt_exp_mul ((p + 2) / 2) x).const_mul (p / (p + 2)))).congr_deriv ?_
    rcases hx.lt_or_eq with h | rfl
    · rw [profile₁, ite_eq_right (not_le.2 h)]; field_simp
    · simp [profile₁]; field_simp; simp
  · refine ((hasDerivAt_exp_neg_mul (p / 2) x).sub ((hasDerivAt_exp_neg_mul ((p + 2) / 2) x).const_mul (p / (p + 2)))).congr_deriv ?_
    rw [profile₁, ite_eq_left hx]; field_simp; ring

lemma hasDerivAt_profile₁ (p s : ℝ) : HasDerivAt (profile₁ p) (profile₂ p s) s := by
  refine hasDerivAt_two_sided (f := fun s => p / 2 * (Real.exp (p / 2 * s) - Real.exp ((p + 2) / 2 * s)))
    (g := fun s => -(p / 2) * (Real.exp (-(p / 2 * s)) - Real.exp (-((p + 2) / 2 * s)))) (fun x hx => ?_) (fun x hx => ?_)
    (fun x hx => ?_) (fun x hx => ?_) s
  · rcases hx.lt_or_eq with h | rfl
    · rw [profile₁, ite_eq_right (not_le.2 h)]
    · simp [profile₁]
  · rw [profile₁, ite_eq_left hx]
  · refine (((hasDerivAt_exp_mul (p / 2) x).sub (hasDerivAt_exp_mul ((p + 2) / 2) x)).const_mul (p / 2)).congr_deriv ?_
    rw [profile₂, abs_of_nonpos hx]; ring_nf
  · refine (((hasDerivAt_exp_neg_mul (p / 2) x).sub (hasDerivAt_exp_neg_mul ((p + 2) / 2) x)).const_mul (-(p / 2))).congr_deriv ?_
    rw [profile₂, abs_of_nonneg hx]; ring_nf

lemma continuous_profile (p : ℝ) : Continuous (profile p) := by unfold profile; fun_prop

lemma continuous_profile₁ (p : ℝ) : Continuous (profile₁ p) :=
  continuous_iff_continuousAt.2 fun s => (hasDerivAt_profile₁ p s).continuousAt

lemma continuous_profile₂ (p : ℝ) : Continuous (profile₂ p) := by unfold profile₂; fun_prop

lemma exp_le_two_mul_profile (hp : p ∈ Icc (0 : ℝ) 2) (s : ℝ) : Real.exp (-(p / 2 * |s|)) ≤ 2 * profile p s := by
  have h1 : Real.exp (-((p + 2) / 2 * |s|)) ≤ Real.exp (-(p / 2 * |s|)) :=
    Real.exp_le_exp.2 (by nlinarith [abs_nonneg s])
  have h2 : p / (p + 2) ≤ 1 / 2 := by rw [div_le_div_iff₀ (by linarith [hp.1]) (by norm_num)]; linarith [hp.2]
  have h3 : 0 ≤ p / (p + 2) := div_nonneg hp.1 (by linarith [hp.1])
  have h4 := mul_le_mul h2 h1 (Real.exp_pos _).le (by norm_num)
  unfold profile; linarith

lemma profile_pos (hp : p ∈ Icc (0 : ℝ) 2) (s : ℝ) : 0 < profile p s := by
  have := exp_le_two_mul_profile hp s
  linarith [Real.exp_pos (-(p / 2 * |s|))]

lemma profile_le (hp : 0 ≤ p) (s : ℝ) : profile p s ≤ Real.exp (-(p / 2 * |s|)) := by
  have h3 : 0 ≤ p / (p + 2) * Real.exp (-((p + 2) / 2 * |s|)) := by positivity
  unfold profile; linarith

lemma abs_profile₁_le (hp : p ∈ Icc (0 : ℝ) 2) (s : ℝ) : |profile₁ p s| ≤ p * profile p s := by
  have h0 := exp_le_two_mul_profile hp s
  have e : |profile₁ p s| = p / 2 * (Real.exp (-(p / 2 * |s|)) - Real.exp (-((p + 2) / 2 * |s|))) := by
    have h : Real.exp (-((p + 2) / 2 * |s|)) ≤ Real.exp (-(p / 2 * |s|)) :=
      Real.exp_le_exp.2 (by nlinarith [abs_nonneg s])
    have hn : 0 ≤ p / 2 * (Real.exp (-(p / 2 * |s|)) - Real.exp (-((p + 2) / 2 * |s|))) :=
      mul_nonneg (by linarith [hp.1]) (by linarith)
    rw [profile₁]
    split_ifs with hs
    · rw [abs_of_nonneg hs] at hn ⊢
      rw [neg_mul, abs_neg, abs_of_nonneg hn]
    · rw [abs_of_neg (not_le.1 hs)] at hn ⊢
      rw [show p / 2 * s = -(p / 2 * -s) by ring, show (p + 2) / 2 * s = -((p + 2) / 2 * -s) by ring, abs_of_nonneg hn]
  rw [e]
  have h1 := Real.exp_pos (-((p + 2) / 2 * |s|))
  nlinarith [hp.1, mul_nonneg hp.1 h1.le, mul_le_mul_of_nonneg_left h0 hp.1]

lemma abs_profile₂_le (hp : p ∈ Icc (0 : ℝ) 2) (s : ℝ) : |profile₂ p s| ≤ 2 * p * profile p s := by
  have h0 := exp_le_two_mul_profile hp s
  have h1 := Real.exp_pos (-((p + 2) / 2 * |s|))
  have h : Real.exp (-((p + 2) / 2 * |s|)) ≤ Real.exp (-(p / 2 * |s|)) :=
    Real.exp_le_exp.2 (by nlinarith [abs_nonneg s])
  set E := Real.exp (-(p / 2 * |s|)) with hE
  set E' := Real.exp (-((p + 2) / 2 * |s|)) with hE'
  have hp0 := hp.1
  have hp2 := hp.2
  have k1 : p ^ 2 / 4 * E ≤ p * E := mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
  have k2 : p * (p + 2) / 4 * E' ≤ p * E := mul_le_mul (by nlinarith) h h1.le hp0
  have k3 : p * E ≤ 2 * p * profile p s := by nlinarith
  have k4 : 0 ≤ p ^ 2 / 4 * E := mul_nonneg (by positivity) (by linarith)
  have k5 : 0 ≤ p * (p + 2) / 4 * E' := by positivity
  rw [profile₂, ← hE, ← hE', abs_le]
  constructor <;> linarith

/-! ### Integration against the weight -/

lemma continuous_wt (p : ℝ) : Continuous (wt p) := by
  unfold wt
  exact (continuous_const.mul Real.continuous_cosh).rpow_const fun u => Or.inl (two_cosh_pos u).ne'

lemma exp_abs_le_two_cosh (u : ℝ) : Real.exp |u| ≤ 2 * Real.cosh u := by
  rw [two_cosh]
  rcases abs_cases u with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> linarith [Real.exp_pos u, Real.exp_pos (-u)]

lemma wt_mul_exp_le (hp : p ∈ Icc (0 : ℝ) 2) (x u : ℝ) :
    wt p u * Real.exp (-(p / 2 * |x + u|)) ≤ Real.exp |x| * Real.exp (-|u|) := by
  have h1 : wt p u ≤ Real.exp ((p / 2 - 1) * |u|) := by
    rw [mul_comm, Real.exp_mul]
    exact Real.rpow_le_rpow_of_nonpos (Real.exp_pos _) (exp_abs_le_two_cosh u) (by linarith [hp.2])
  refine (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h2 : |u| ≤ |x + u| + |x| := by
    have := abs_sub (x + u) x
    rwa [add_sub_cancel_left] at this
  nlinarith [hp.1, hp.2, abs_nonneg x]

lemma integrable_exp_neg_abs : Integrable fun u : ℝ => Real.exp (-|u|) := by
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  refine IntegrableOn.union ((integrableOn_exp_Iic 0).congr_fun (fun u hu => ?_) measurableSet_Iic)
    ((integrableOn_exp_neg_Ioi 0).congr_fun (fun u hu => ?_) measurableSet_Ioi)
  · simp only [abs_of_nonpos hu, neg_neg]
  · simp only [abs_of_pos hu]

/-- Integrability against the weight of a function that is dominated by the profile. -/
lemma integrable_wt_mul (hp : p ∈ Icc (0 : ℝ) 2) {f : ℝ → ℝ} (hf : Continuous f) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ s, |f s| ≤ C * profile p s) (x : ℝ) : Integrable fun u => wt p u * f (x + u) := by
  refine (integrable_exp_neg_abs.const_mul (C * Real.exp |x|)).mono'
    ((continuous_wt p).mul (hf.comp (by fun_prop))).aestronglyMeasurable (ae_of_all _ fun u => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (wt_pos p u)]
  calc wt p u * |f (x + u)| ≤ wt p u * (C * Real.exp (-(p / 2 * |x + u|))) :=
        mul_le_mul_of_nonneg_left ((h _).trans (mul_le_mul_of_nonneg_left (profile_le hp.1 _) hC)) (wt_pos p u).le
    _ = C * (wt p u * Real.exp (-(p / 2 * |x + u|))) := by ring
    _ ≤ C * (Real.exp |x| * Real.exp (-|u|)) := mul_le_mul_of_nonneg_left (wt_mul_exp_le hp x u) hC
    _ = _ := by ring

lemma hasDerivAt_wt_mul (hp : p ∈ Icc (0 : ℝ) 2) {f f' : ℝ → ℝ} (hf : ∀ s, HasDerivAt f (f' s) s) (hf' : Continuous f')
    {C C' : ℝ} (hC : 0 ≤ C) (hC' : 0 ≤ C') (h : ∀ s, |f s| ≤ C * profile p s) (h' : ∀ s, |f' s| ≤ C' * profile p s) (x : ℝ) :
    HasDerivAt (fun x => ∫ u, wt p u * f (x + u)) (∫ u, wt p u * f' (x + u)) x := by
  have cf : Continuous f := continuous_iff_continuousAt.2 fun s => (hf s).continuousAt
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F' := fun x u => wt p u * f' (x + u)) (bound := fun u => C' * Real.exp (|x| + 1) * Real.exp (-|u|))
    (Metric.ball_mem_nhds x one_pos) (Eventually.of_forall fun y => (integrable_wt_mul hp cf hC h y).aestronglyMeasurable)
    (integrable_wt_mul hp cf hC h x) (integrable_wt_mul hp hf' hC' h' x).aestronglyMeasurable (ae_of_all _ fun u y hy => ?_)
    (integrable_exp_neg_abs.const_mul _) (ae_of_all _ fun u y _ => ?_)).2
  · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (wt_pos p u)]
    have hy' : |y| ≤ |x| + 1 := by
      rw [Metric.mem_ball, Real.dist_eq] at hy
      have := abs_sub_abs_le_abs_sub y x
      linarith
    calc wt p u * |f' (y + u)| ≤ wt p u * (C' * Real.exp (-(p / 2 * |y + u|))) :=
          mul_le_mul_of_nonneg_left ((h' _).trans (mul_le_mul_of_nonneg_left (profile_le hp.1 _) hC')) (wt_pos p u).le
      _ = C' * (wt p u * Real.exp (-(p / 2 * |y + u|))) := by ring
      _ ≤ C' * (Real.exp (|x| + 1) * Real.exp (-|u|)) := mul_le_mul_of_nonneg_left
          ((wt_mul_exp_le hp y u).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hy') (Real.exp_pos _).le)) hC'
      _ = _ := by ring
  · have := (hf (y + u)).comp_add_const y u
    exact this.const_mul (wt p u)

/-- The first derivative of the convolution. -/
noncomputable def boxFun₁ (p x : ℝ) : ℝ := ∫ u, wt p u * profile₁ p (x + u)

/-- The second derivative of the convolution. -/
noncomputable def boxFun₂ (p x : ℝ) : ℝ := ∫ u, wt p u * profile₂ p (x + u)

lemma abs_profile_le (hp : p ∈ Icc (0 : ℝ) 2) (s : ℝ) : |profile p s| ≤ 1 * profile p s := by
  rw [abs_of_pos (profile_pos hp s), one_mul]

lemma hasDerivAt_boxFun (hp : p ∈ Icc (0 : ℝ) 2) (x : ℝ) : HasDerivAt (boxFun p) (boxFun₁ p x) x :=
  hasDerivAt_wt_mul hp (hasDerivAt_profile hp.1) (continuous_profile₁ p) one_pos.le hp.1 (abs_profile_le hp) (abs_profile₁_le hp) x

lemma hasDerivAt_boxFun₁ (hp : p ∈ Icc (0 : ℝ) 2) (x : ℝ) : HasDerivAt (boxFun₁ p) (boxFun₂ p x) x :=
  hasDerivAt_wt_mul hp (hasDerivAt_profile₁ p) (continuous_profile₂ p) hp.1 (by linarith [hp.1]) (abs_profile₁_le hp)
    (abs_profile₂_le hp) x

lemma integrable_boxFun (hp : p ∈ Icc (0 : ℝ) 2) (x : ℝ) : Integrable fun u => wt p u * profile p (x + u) :=
  integrable_wt_mul hp (continuous_profile p) one_pos.le (abs_profile_le hp) x

lemma integrable_boxFun₁ (hp : p ∈ Icc (0 : ℝ) 2) (x : ℝ) : Integrable fun u => wt p u * profile₁ p (x + u) :=
  integrable_wt_mul hp (continuous_profile₁ p) hp.1 (abs_profile₁_le hp) x

lemma integrable_boxFun₂ (hp : p ∈ Icc (0 : ℝ) 2) (x : ℝ) : Integrable fun u => wt p u * profile₂ p (x + u) :=
  integrable_wt_mul hp (continuous_profile₂ p) (by linarith [hp.1]) (abs_profile₂_le hp) x

lemma boxFun_pos (hp : p ∈ Icc (0 : ℝ) 2) (x : ℝ) : 0 < boxFun p x := by
  refine (integral_pos_iff_support_of_nonneg (fun u => (mul_pos (wt_pos p u) (profile_pos hp _)).le) (integrable_boxFun hp x)).2 ?_
  have : Function.support (fun u => wt p u * profile p (x + u)) = univ :=
    eq_univ_of_forall fun u => (mul_pos (wt_pos p u) (profile_pos hp _)).ne'
  rw [this]; simp

lemma abs_integral_wt_le (hp : p ∈ Icc (0 : ℝ) 2) {f : ℝ → ℝ} (hf : Continuous f) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ s, |f s| ≤ C * profile p s) (x : ℝ) : |∫ u, wt p u * f (x + u)| ≤ C * boxFun p x := by
  refine abs_integral_le_integral_abs.trans ?_
  rw [boxFun, ← integral_const_mul]
  refine integral_mono (integrable_wt_mul hp hf hC h x).abs ((integrable_boxFun hp x).const_mul C) fun u => ?_
  simp only [abs_mul, abs_of_pos (wt_pos p u)]
  have := mul_le_mul_of_nonneg_left (h (x + u)) (wt_pos p u).le
  linarith

lemma abs_boxFun₁_le (hp : p ∈ Icc (0 : ℝ) 2) (x : ℝ) : |boxFun₁ p x| ≤ p * boxFun p x :=
  abs_integral_wt_le hp (continuous_profile₁ p) hp.1 (abs_profile₁_le hp) x

lemma abs_boxFun₂_le (hp : p ∈ Icc (0 : ℝ) 2) (x : ℝ) : |boxFun₂ p x| ≤ 2 * p * boxFun p x :=
  abs_integral_wt_le hp (continuous_profile₂ p) (by linarith [hp.1]) (abs_profile₂_le hp) x

/-- The second variation of the normalized logarithmic chord integral of exponent `p + 1` at the rectangle with logarithmic
ratio `x` of the sides, where the velocities of the two logarithmic side lengths are `1` and `-1`. -/
noncomputable def boxCurv (p x : ℝ) : ℝ := 4 / (p + 2) * ((boxFun₁ p x / boxFun p x) ^ 2 - boxFun₂ p x / boxFun p x)

lemma hasDerivAt_log_boxFun (hp : p ∈ Icc (0 : ℝ) 2) (x : ℝ) :
    HasDerivAt (fun x => Real.log (boxFun p x) / (p + 2)) (boxFun₁ p x / boxFun p x / (p + 2)) x :=
  ((hasDerivAt_boxFun hp x).log (boxFun_pos hp x).ne').div_const _

lemma hasDerivAt_log_boxFun₁ (hp : p ∈ Icc (0 : ℝ) 2) (x : ℝ) :
    HasDerivAt (fun x => boxFun₁ p x / boxFun p x / (p + 2)) (-(boxCurv p x) / 4) x := by
  have h := (boxFun_pos hp x).ne'
  refine (((hasDerivAt_boxFun₁ hp x).div (hasDerivAt_boxFun hp x) h).div_const _).congr_deriv ?_
  have : p + 2 ≠ 0 := by linarith [hp.1]
  unfold boxCurv; field_simp; ring

lemma abs_boxCurv_le (hp : p ∈ Icc (0 : ℝ) 2) (x : ℝ) : |boxCurv p x| ≤ 8 * p := by
  have h := boxFun_pos hp x
  have h1 : |boxFun₁ p x / boxFun p x| ≤ p := by
    rw [abs_div, abs_of_pos h, div_le_iff₀ h]; exact abs_boxFun₁_le hp x
  have h2 : |boxFun₂ p x / boxFun p x| ≤ 2 * p := by
    rw [abs_div, abs_of_pos h, div_le_iff₀ h]; exact abs_boxFun₂_le hp x
  have h3 : (boxFun₁ p x / boxFun p x) ^ 2 ≤ p ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hp0 := hp.1
  have h4 : |(boxFun₁ p x / boxFun p x) ^ 2 - boxFun₂ p x / boxFun p x| ≤ p ^ 2 + 2 * p := by
    rw [abs_le] at h2 ⊢
    constructor <;> nlinarith [sq_nonneg (boxFun₁ p x / boxFun p x)]
  rw [boxCurv, abs_mul, abs_of_nonneg (by positivity), div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
  nlinarith

end InverseConstants
