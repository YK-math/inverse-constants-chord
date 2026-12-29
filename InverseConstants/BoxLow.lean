/-
Copyright (c) 2026 YK-math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: YK-math
-/
module

public import InverseConstants.BoxHigh

@[expose] public section

/-!
# Rectangles near the lower end of the exponents

After the exponential factor is removed from the convolution, the second variation at the rectangle with ratio `H` of the sides is
at most `d₋(H) (H ^ e - 1) / log H`, up to a factor that tends to one with the distance `e` of the exponent from `1`, uniformly in `H`.
-/

open Set Filter Topology MeasureTheory

namespace InverseConstants

variable {p a x : ℝ}

/-- The kernel of the lower end. -/
noncomputable def lowInt (a x : ℝ) : ℝ := ∫ u, wt (2 * a) u * Real.exp (-((a + 1) * |x + u|))

lemma exp_low_le (ha : a ∈ Icc (0 : ℝ) 1) (s : ℝ) :
    |Real.exp (-((a + 1) * |s|))| ≤ 2 * profile (2 * a) s := by
  rw [abs_of_pos (Real.exp_pos _)]
  refine le_trans (Real.exp_le_exp.2 ?_) (exp_le_two_mul_profile ⟨by linarith [ha.1], by linarith [ha.2]⟩ s)
  nlinarith [abs_nonneg s, ha.1]

lemma mem_two_mul (ha : a ∈ Icc (0 : ℝ) 1) : 2 * a ∈ Icc (0 : ℝ) 2 := ⟨by linarith [ha.1], by linarith [ha.2]⟩

lemma integrable_lowInt (ha : a ∈ Icc (0 : ℝ) 1) (x : ℝ) :
    Integrable fun u => wt (2 * a) u * Real.exp (-((a + 1) * |x + u|)) :=
  integrable_wt_mul (mem_two_mul ha) (f := fun s => Real.exp (-((a + 1) * |s|))) (by fun_prop) two_pos.le (exp_low_le ha) x

lemma lowInt_le (ha : a ∈ Icc (0 : ℝ) 1) (x : ℝ) : lowInt a x ≤ 2 * boxFun (2 * a) x := by
  have hp := mem_two_mul ha
  rw [lowInt, boxFun, ← integral_const_mul]
  refine integral_mono (integrable_lowInt ha x) ((integrable_boxFun hp x).const_mul 2) fun u => ?_
  have := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (exp_low_le ha (x + u))) (wt_pos (2 * a) u).le
  simp only; linarith

lemma profile_low (a s : ℝ) : profile (2 * a) s =
    Real.exp (-(a * |s|)) - a / (a + 1) * Real.exp (-((a + 1) * |s|)) := by
  rw [profile, show 2 * a / 2 = a by ring, show (2 * a + 2) / 2 = a + 1 by ring, show 2 * a + 2 = 2 * (a + 1) by ring,
    mul_div_mul_left _ _ two_ne_zero]

/-- The second derivative after the exponential factor is removed. -/
lemma profile_second_low (ha : 0 ≤ a) (s : ℝ) :
    -(a / (a + 1) * Real.exp (-((a + 1) * |s|))) ≤ profile₂ (2 * a) s + 2 * a * profile₁ (2 * a) s + a ^ 2 * profile (2 * a) s := by
  have ha1 : a + 1 ≠ 0 := by linarith
  have e2 : profile₂ (2 * a) s = a ^ 2 * Real.exp (-(a * |s|)) - a * (a + 1) * Real.exp (-((a + 1) * |s|)) := by
    rw [profile₂, show 2 * a / 2 = a by ring, show (2 * a + 2) / 2 = a + 1 by ring]; ring
  rw [e2, profile_low a s, profile₁, show 2 * a / 2 = a by ring, show (2 * a + 2) / 2 = a + 1 by ring]
  split_ifs with hs
  · rw [abs_of_nonneg hs]
    refine le_of_eq ?_
    field_simp; ring
  · have hs' := not_le.1 hs
    rw [abs_of_neg hs', show -(a * -s) = a * s by ring, show -((a + 1) * -s) = (a + 1) * s by ring]
    have h : Real.exp ((a + 1) * s) ≤ Real.exp (a * s) := Real.exp_le_exp.2 (by nlinarith)
    have e : a ^ 2 * Real.exp (a * s) - a * (a + 1) * Real.exp ((a + 1) * s) +
        2 * a * (a * (Real.exp (a * s) - Real.exp ((a + 1) * s))) +
        a ^ 2 * (Real.exp (a * s) - a / (a + 1) * Real.exp ((a + 1) * s)) - -(a / (a + 1) * Real.exp ((a + 1) * s)) =
        4 * a ^ 2 * (Real.exp (a * s) - Real.exp ((a + 1) * s)) := by
      field_simp; ring
    have : 0 ≤ 4 * a ^ 2 * (Real.exp (a * s) - Real.exp ((a + 1) * s)) := mul_nonneg (by positivity) (by linarith)
    linarith

/-- The first derivative after the exponential factor is removed. -/
lemma profile_first_low (ha : 0 ≤ a) (s : ℝ) :
    |profile₁ (2 * a) s + a * profile (2 * a) s| ≤
      2 * a * (Real.exp (-((a + 1) * |s|)) + (Iio (0 : ℝ)).indicator (fun s => Real.exp (a * s)) s) := by
  have ha1 : 0 < a + 1 := by linarith
  have hq : a / (a + 1) ≤ 2 * a := by
    rw [div_le_iff₀ ha1]; nlinarith
  have hq0 : 0 ≤ a / (a + 1) := by positivity
  rw [profile_low a s, profile₁, show 2 * a / 2 = a by ring, show (2 * a + 2) / 2 = a + 1 by ring]
  split_ifs with hs
  · rw [indicator_of_notMem (by simpa using hs), add_zero, abs_of_nonneg hs]
    have hE := Real.exp_pos (-((a + 1) * s))
    have e : -a * (Real.exp (-(a * s)) - Real.exp (-((a + 1) * s))) +
        a * (Real.exp (-(a * s)) - a / (a + 1) * Real.exp (-((a + 1) * s))) = a / (a + 1) * Real.exp (-((a + 1) * s)) := by
      field_simp; ring
    rw [e, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right hq hE.le
  · have hs' := not_le.1 hs
    rw [indicator_of_mem (by simpa using hs'), abs_of_neg hs', show -(a * -s) = a * s by ring,
      show -((a + 1) * -s) = (a + 1) * s by ring]
    have h : Real.exp ((a + 1) * s) ≤ Real.exp (a * s) := Real.exp_le_exp.2 (by nlinarith)
    have hE := Real.exp_pos ((a + 1) * s)
    have e : a * (Real.exp (a * s) - Real.exp ((a + 1) * s)) + a * (Real.exp (a * s) - a / (a + 1) * Real.exp ((a + 1) * s)) =
        2 * a * (Real.exp (a * s) - Real.exp ((a + 1) * s)) + a / (a + 1) * Real.exp ((a + 1) * s) := by
      field_simp; ring
    have h1 : 0 ≤ 2 * a * (Real.exp (a * s) - Real.exp ((a + 1) * s)) := mul_nonneg (by positivity) (by linarith)
    have h2 := mul_le_mul_of_nonneg_right hq hE.le
    have h3 : 0 ≤ a / (a + 1) * Real.exp ((a + 1) * s) := by positivity
    rw [e, abs_of_nonneg (by linarith)]
    nlinarith

lemma wt_low (a u : ℝ) : wt (2 * a) u = (2 * Real.cosh u) ^ a / (2 * Real.cosh u) := by
  rw [wt, show 2 * a / 2 - 1 = a - 1 by ring, Real.rpow_sub_one (two_cosh_pos u).ne']

lemma wt_low_le (ha : a ≤ 1) (u : ℝ) : wt (2 * a) u ≤ Real.exp (-((1 - a) * |u|)) := by
  rw [show -((1 - a) * |u|) = |u| * (2 * a / 2 - 1) by ring, Real.exp_mul]
  exact Real.rpow_le_rpow_of_nonpos (Real.exp_pos _) (exp_abs_le_two_cosh u) (by linarith)

/-- The part of the first derivative beyond the corner. -/
lemma integral_corner_le (ha : a ∈ Icc (0 : ℝ) 1) (hx : 0 ≤ x) :
    Integrable (fun u => wt (2 * a) u * (Iio (0 : ℝ)).indicator (fun s => Real.exp (a * s)) (x + u)) ∧
    ∫ u, wt (2 * a) u * (Iio (0 : ℝ)).indicator (fun s => Real.exp (a * s)) (x + u) ≤ Real.exp ((a - 1) * x) := by
  have e : (fun u => wt (2 * a) u * (Iio (0 : ℝ)).indicator (fun s => Real.exp (a * s)) (x + u)) =
      (Iio (-x)).indicator fun u => wt (2 * a) u * Real.exp (a * (x + u)) := by
    funext u
    by_cases h : u < -x
    · rw [indicator_of_mem (by simp only [mem_Iio]; linarith), indicator_of_mem (by simpa using h)]
    · rw [indicator_of_notMem (by simp only [mem_Iio]; linarith), indicator_of_notMem (by simpa using h), mul_zero]
  have hb : ∀ u ∈ Iio (-x), wt (2 * a) u * Real.exp (a * (x + u)) ≤ Real.exp (a * x) * Real.exp u := fun u hu => by
    have hu' : u < -x := hu
    refine (mul_le_mul_of_nonneg_right (wt_low_le ha.2 u) (Real.exp_pos _).le).trans (le_of_eq ?_)
    rw [abs_of_neg (by linarith), ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have i1 : IntegrableOn (fun u => Real.exp (a * x) * Real.exp u) (Iio (-x)) :=
    ((integrableOn_exp_Iic (-x)).mono_set Iio_subset_Iic_self).const_mul _
  have i2 : IntegrableOn (fun u => wt (2 * a) u * Real.exp (a * (x + u))) (Iio (-x)) := by
    refine i1.mono' (((continuous_wt _).mul (by fun_prop)).aestronglyMeasurable) ?_
    refine (ae_restrict_iff' measurableSet_Iio).2 (ae_of_all _ fun u hu => ?_)
    rw [Real.norm_of_nonneg (mul_pos (wt_pos _ _) (Real.exp_pos _)).le]
    exact hb u hu
  rw [e]
  refine ⟨(integrable_indicator_iff measurableSet_Iio).2 i2, ?_⟩
  rw [integral_indicator measurableSet_Iio]
  refine (setIntegral_mono_on i2 i1 measurableSet_Iio hb).trans (le_of_eq ?_)
  rw [integral_const_mul, ← integral_Iic_eq_integral_Iio, integral_exp_Iic, ← Real.exp_add]
  congr 1; ring

/-- The base measure of the lower end. -/
noncomputable def baseInt (x : ℝ) : ℝ := ∫ u, Real.exp (-|x + u|) / (2 * Real.cosh u)

/-- The coefficient of the lower end. -/
noncomputable def dMinus (H : ℝ) : ℝ := (Real.log (1 + H ^ 2) / H + H * Real.log (1 + H⁻¹ ^ 2)) / Real.pi

lemma integrable_base (x : ℝ) : Integrable fun u => Real.exp (-|x + u|) / (2 * Real.cosh u) := by
  refine (integrable_lowInt (a := 0) ⟨le_rfl, zero_le_one⟩ x).congr (ae_of_all _ fun u => ?_)
  simp only [wt_low, Real.rpow_zero, zero_add, one_mul]
  rw [one_div_mul_eq_div]

lemma integral_Ioi_base (y : ℝ) :
    ∫ u in Ioi y, Real.exp (-u) / (2 * Real.cosh u) = 1 / 2 * Real.log (1 + Real.exp (-(2 * y))) := by
  have d : ∀ u ∈ Ici y, HasDerivAt (fun u => -(1 / 2 * Real.log (1 + Real.exp (-(2 * u))))) (Real.exp (-u) / (2 * Real.cosh u)) u :=
    fun u _ => by
    have h := (((hasDerivAt_exp_neg_mul 2 u).const_add 1).log (by positivity)).const_mul (1 / 2)
    refine h.neg.congr_deriv ?_
    have e : Real.exp (-(2 * u)) = Real.exp (-u) / Real.exp u := by rw [← Real.exp_sub]; congr 1; ring
    rw [two_cosh, e]
    have := Real.exp_pos u
    have := Real.exp_pos (-u)
    field_simp
  have l : Tendsto (fun u : ℝ => -(1 / 2 * Real.log (1 + Real.exp (-(2 * u))))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun u : ℝ => 1 + Real.exp (-(2 * u))) atTop (𝓝 (1 + 0)) :=
      (tendsto_exp_neg_atTop.comp (tendsto_id.const_mul_atTop two_pos)).const_add 1
    have h2 := ((h1.log (by norm_num)).const_mul (1 / 2)).neg
    simpa using h2
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' d (fun u _ => (div_pos (Real.exp_pos _) (two_cosh_pos u)).le) l]
  ring

lemma baseInt_eq (x : ℝ) :
    baseInt x = 1 / 2 * (Real.exp (-x) * Real.log (1 + Real.exp (2 * x)) + Real.exp x * Real.log (1 + Real.exp (-(2 * x)))) := by
  have i := integrable_base x
  have h1 : ∫ u in Ioi (-x), Real.exp (-|x + u|) / (2 * Real.cosh u) = Real.exp (-x) * (1 / 2 * Real.log (1 + Real.exp (2 * x))) := by
    rw [show 2 * x = -(2 * -x) by ring, ← integral_Ioi_base, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    have hu' : -x < u := hu
    rw [abs_of_pos (by linarith), ← mul_div_assoc, ← Real.exp_add]; congr 2; ring
  have h2 : ∫ u in Iic (-x), Real.exp (-|x + u|) / (2 * Real.cosh u) = Real.exp x * (1 / 2 * Real.log (1 + Real.exp (-(2 * x)))) := by
    rw [← integral_Ioi_base, ← integral_const_mul, ← integral_comp_neg_Ioi]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    have hu' : x < u := hu
    rw [abs_of_neg (by linarith), Real.cosh_neg, ← mul_div_assoc, ← Real.exp_add]; congr 2; ring
  rw [baseInt, ← intervalIntegral.integral_Iic_add_Ioi i.integrableOn i.integrableOn, h1, h2]; ring

lemma dMinus_exp (x : ℝ) : dMinus (Real.exp x) = 2 / Real.pi * baseInt x := by
  rw [dMinus, baseInt_eq, ← Real.exp_neg, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul, div_eq_mul_inv _ (Real.exp x), ← Real.exp_neg]
  push_cast
  rw [mul_neg]; ring

lemma mul_exp_le_baseInt (x : ℝ) : x * Real.exp (-x) ≤ baseInt x := by
  rw [baseInt_eq]
  have h1 : 2 * x ≤ Real.log (1 + Real.exp (2 * x)) := by
    rw [Real.le_log_iff_exp_le (by positivity)]; linarith
  have h2 : 0 ≤ Real.log (1 + Real.exp (-(2 * x))) := Real.log_nonneg (by linarith [Real.exp_pos (-(2 * x))])
  have h3 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-x)).le
  have h4 := mul_nonneg (Real.exp_pos x).le h2
  linarith

lemma baseInt_pos (x : ℝ) : 0 < baseInt x := by
  rw [baseInt_eq]
  have h1 : 0 < Real.log (1 + Real.exp (2 * x)) := Real.log_pos (by linarith [Real.exp_pos (2 * x)])
  have h2 : 0 < Real.log (1 + Real.exp (-(2 * x))) := Real.log_pos (by linarith [Real.exp_pos (-(2 * x))])
  positivity

/-- The kernel controls the corner. -/
lemma corner_le_lowInt (ha : a ∈ Icc (0 : ℝ) 1) (hx : 0 ≤ x) : Real.exp ((a - 1) * x) ≤ 4 * lowInt a x := by
  have h1 : ∫ u in Ioi x, Real.exp (a * x + x) * (Real.exp (-u) / (2 * Real.cosh u)) ≤ lowInt a x := by
    have e : lowInt a x = ∫ u, wt (2 * a) (-u) * Real.exp (-((a + 1) * |x + -u|)) :=
      (integral_neg_eq_self (fun u => wt (2 * a) u * Real.exp (-((a + 1) * |x + u|))) volume).symm
    have i := (integrable_lowInt ha x).comp_neg
    rw [e]
    refine le_trans ?_ (setIntegral_le_integral (s := Ioi x) i (ae_of_all _ fun u => (mul_pos (wt_pos _ _) (Real.exp_pos _)).le))
    have i0 : IntegrableOn (fun u => Real.exp (a * x + x) * (Real.exp (-u) / (2 * Real.cosh u))) (Ioi x) := by
      refine (((integrable_base 0).integrableOn (s := Ioi x)).congr_fun (fun u hu => ?_) measurableSet_Ioi).const_mul _
      simp only [zero_add, abs_of_pos (hx.trans_lt hu)]
    refine setIntegral_mono_on i0 i.integrableOn measurableSet_Ioi fun u hu => ?_
    have hu' : x < u := hu
    have hu0 : 0 < u := hx.trans_lt hu'
    have h2 : Real.exp (a * u) ≤ (2 * Real.cosh u) ^ a := by
      rw [mul_comm, Real.exp_mul]
      refine Real.rpow_le_rpow (Real.exp_pos _).le ?_ ha.1
      have := exp_abs_le_two_cosh u
      rwa [abs_of_pos hu0] at this
    have hc := two_cosh_pos u
    rw [wt_low, Real.cosh_neg, abs_of_neg (by linarith : x + -u < 0), ← mul_div_assoc, div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ hc.le
    calc Real.exp (a * x + x) * Real.exp (-u) = Real.exp (a * u) * Real.exp (-((a + 1) * -(x + -u))) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
  rw [integral_const_mul, integral_Ioi_base] at h1
  set y := Real.exp (-(2 * x)) with hy
  have hy0 : 0 < y := Real.exp_pos _
  have hy1 : y ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h3 : y / 2 ≤ Real.log (1 + y) := by
    have := Real.one_sub_inv_le_log_of_pos (show 0 < 1 + y by linarith)
    refine le_trans ?_ this
    rw [show 1 - (1 + y)⁻¹ = y / (1 + y) by field_simp; ring]
    exact div_le_div_of_nonneg_left hy0.le (by linarith) (by linarith)
  have h4 : Real.exp (a * x + x) * (1 / 2 * (y / 2)) ≤ lowInt a x :=
    le_trans (mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le) h1
  have h5 : Real.exp ((a - 1) * x) = Real.exp (a * x + x) * y := by rw [hy, ← Real.exp_add]; congr 1; ring
  rw [h5]; linarith

lemma lowInt_pos (ha : a ∈ Icc (0 : ℝ) 1) (hx : 0 ≤ x) : 0 < lowInt a x := by
  have := corner_le_lowInt ha hx
  linarith [Real.exp_pos ((a - 1) * x)]

/-- The second variation in terms of the kernel. -/
lemma boxCurv_le_lowInt (ha : a ∈ Icc (0 : ℝ) 1) (hx : 0 ≤ x) :
    boxCurv (2 * a) x ≤ 2 * a * (1 + 200 * a) * (lowInt a x / boxFun (2 * a) x) := by
  have hp := mem_two_mul ha
  have ha0 := ha.1
  have hf := boxFun_pos hp x
  have hE := lowInt_pos ha hx
  set f := boxFun (2 * a) x with hfdef
  set E := lowInt a x with hEdef
  obtain ⟨ic, hc⟩ := integral_corner_le ha hx
  have r1 : |boxFun₁ (2 * a) x + a * f| ≤ 10 * a * E := by
    have e : boxFun₁ (2 * a) x + a * f = ∫ u, wt (2 * a) u * (profile₁ (2 * a) (x + u) + a * profile (2 * a) (x + u)) := by
      rw [hfdef, boxFun₁, boxFun, ← integral_const_mul, ← integral_add (integrable_boxFun₁ hp x) ((integrable_boxFun hp x).const_mul a)]
      refine integral_congr_ae (ae_of_all _ fun u => ?_)
      simp only; ring
    have i : Integrable fun u => wt (2 * a) u * (profile₁ (2 * a) (x + u) + a * profile (2 * a) (x + u)) :=
      ((integrable_boxFun₁ hp x).add ((integrable_boxFun hp x).const_mul a)).congr (ae_of_all _ fun u => by
        simp only [Pi.add_apply]; ring)
    rw [e]
    refine abs_integral_le_integral_abs.trans ?_
    calc ∫ u, |wt (2 * a) u * (profile₁ (2 * a) (x + u) + a * profile (2 * a) (x + u))|
        ≤ ∫ u, 2 * a * (wt (2 * a) u * Real.exp (-((a + 1) * |x + u|)) +
            wt (2 * a) u * (Iio (0 : ℝ)).indicator (fun s => Real.exp (a * s)) (x + u)) := by
          refine integral_mono i.abs (((integrable_lowInt ha x).add ic).const_mul _) fun u => ?_
          simp only
          rw [abs_mul, abs_of_pos (wt_pos _ _), ← mul_add, mul_left_comm]
          exact mul_le_mul_of_nonneg_left (profile_first_low ha0 _) (wt_pos _ _).le
      _ = 2 * a * (E + ∫ u, wt (2 * a) u * (Iio (0 : ℝ)).indicator (fun s => Real.exp (a * s)) (x + u)) := by
          rw [integral_const_mul, integral_add (integrable_lowInt ha x) ic, hEdef, lowInt]
      _ ≤ 2 * a * (E + 4 * E) :=
          mul_le_mul_of_nonneg_left (by linarith [corner_le_lowInt ha hx]) (by positivity)
      _ = 10 * a * E := by ring
  have r2 : -(a / (a + 1) * E) ≤ boxFun₂ (2 * a) x + 2 * a * boxFun₁ (2 * a) x + a ^ 2 * f := by
    have i0 : Integrable fun u => wt (2 * a) u * profile₂ (2 * a) (x + u) + 2 * a * (wt (2 * a) u * profile₁ (2 * a) (x + u)) :=
      (integrable_boxFun₂ hp x).add ((integrable_boxFun₁ hp x).const_mul _)
    have e : boxFun₂ (2 * a) x + 2 * a * boxFun₁ (2 * a) x + a ^ 2 * f =
        ∫ u, (wt (2 * a) u * profile₂ (2 * a) (x + u) + 2 * a * (wt (2 * a) u * profile₁ (2 * a) (x + u)) +
          a ^ 2 * (wt (2 * a) u * profile (2 * a) (x + u))) := by
      rw [integral_add i0 ((integrable_boxFun hp x).const_mul _),
        integral_add (integrable_boxFun₂ hp x) ((integrable_boxFun₁ hp x).const_mul _), integral_const_mul, integral_const_mul]
      rfl
    rw [e, hEdef, lowInt, ← integral_const_mul, ← integral_neg]
    refine integral_mono ((integrable_lowInt ha x).const_mul _).neg (i0.add ((integrable_boxFun hp x).const_mul _)) fun u => ?_
    have := mul_le_mul_of_nonneg_left (profile_second_low ha0 (x + u)) (wt_pos (2 * a) u).le
    simp only; linarith
  have r3 : E ≤ 2 * f := lowInt_le ha x
  have r4 : (boxFun₁ (2 * a) x + a * f) ^ 2 ≤ (10 * a * E) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) r1 2
  have ha1 : 0 < a + 1 := by linarith
  have e : (boxFun₁ (2 * a) x / f) ^ 2 - boxFun₂ (2 * a) x / f =
      ((boxFun₁ (2 * a) x + a * f) ^ 2 - f * (boxFun₂ (2 * a) x + 2 * a * boxFun₁ (2 * a) x + a ^ 2 * f)) / f ^ 2 := by
    field_simp; ring
  have h : (boxFun₁ (2 * a) x / f) ^ 2 - boxFun₂ (2 * a) x / f ≤ a * (1 + 200 * a) * (E / f) := by
    rw [e, div_le_iff₀ (by positivity)]
    have k1 : a / (a + 1) ≤ a := div_le_self ha0 (by linarith)
    have k2 : a / (a + 1) * E * f ≤ a * E * f := by gcongr
    have k3 : a ^ 2 * E * E ≤ a ^ 2 * E * (2 * f) := mul_le_mul_of_nonneg_left r3 (by positivity)
    have k4 := mul_le_mul_of_nonneg_left r2 hf.le
    have e2 : a * (1 + 200 * a) * (E / f) * f ^ 2 = a * E * f + 200 * a ^ 2 * E * f := by field_simp
    rw [e2]; nlinarith
  have h0 : 0 ≤ a * (1 + 200 * a) * (E / f) := by positivity
  calc boxCurv (2 * a) x = 4 / (2 * a + 2) * ((boxFun₁ (2 * a) x / f) ^ 2 - boxFun₂ (2 * a) x / f) := rfl
    _ ≤ 4 / (2 * a + 2) * (a * (1 + 200 * a) * (E / f)) := mul_le_mul_of_nonneg_left h (by positivity)
    _ ≤ 2 * (a * (1 + 200 * a) * (E / f)) := by
        refine mul_le_mul_of_nonneg_right ?_ h0
        rw [div_le_iff₀ (by linarith)]; linarith
    _ = _ := by ring

/-! ### Uniformity in the ratio -/

lemma integrable_inv_two_cosh : Integrable fun u : ℝ => (2 * Real.cosh u)⁻¹ := by
  refine (integrable_boxFun (p := 0) ⟨le_rfl, two_pos.le⟩ 0).congr (ae_of_all _ fun u => ?_)
  simp [wt, profile, Real.rpow_neg_one]

lemma integral_inv_two_cosh : ∫ u : ℝ, (2 * Real.cosh u)⁻¹ = Real.pi / 2 := by
  have d : ∀ u : ℝ, HasDerivAt (fun u => Real.arctan (Real.exp u)) (2 * Real.cosh u)⁻¹ u := fun u => by
    refine ((Real.hasDerivAt_arctan (Real.exp u)).comp u (Real.hasDerivAt_exp u)).congr_deriv ?_
    have e : Real.exp u * Real.exp (-u) = 1 := by rw [← Real.exp_add]; simp
    have h' : 0 < 1 + Real.exp u ^ 2 := by positivity
    rw [two_cosh, one_div, inv_mul_eq_div, div_eq_iff h'.ne', inv_mul_eq_div, eq_div_iff (by positivity)]
    linear_combination e
  have l1 : Tendsto (fun u : ℝ => Real.arctan (Real.exp u)) atBot (𝓝 0) := by
    have := (Real.continuous_arctan.tendsto 0).comp Real.tendsto_exp_atBot
    rw [Real.arctan_zero] at this
    exact this
  have l2 : Tendsto (fun u : ℝ => Real.arctan (Real.exp u)) atTop (𝓝 (Real.pi / 2)) :=
    (tendsto_nhdsWithin_iff.1 Real.tendsto_arctan_atTop).1.comp Real.tendsto_exp_atTop
  rw [integral_of_hasDerivAt_of_tendsto d integrable_inv_two_cosh l1 l2, sub_zero]

/-- The lower bound for the convolution. -/
lemma le_boxFun_low (ha : a ∈ Icc (0 : ℝ) 1) (hx : 0 ≤ x) :
    Real.pi / 2 ≤ (1 + a) * (Real.exp (a * x) * boxFun (2 * a) x) := by
  have hp := mem_two_mul ha
  have ha0 := ha.1
  rw [← integral_inv_two_cosh, boxFun, ← integral_const_mul, ← integral_const_mul]
  refine integral_mono integrable_inv_two_cosh (((integrable_boxFun hp x).const_mul _).const_mul _) fun u => ?_
  have hc := two_cosh_pos u
  have h1 : Real.exp (-(a * |x + u|)) ≤ (1 + a) * profile (2 * a) (x + u) := by
    have h : Real.exp (-((a + 1) * |x + u|)) ≤ Real.exp (-(a * |x + u|)) := Real.exp_le_exp.2 (by nlinarith [abs_nonneg (x + u)])
    rw [profile_low]
    have e : (1 + a) * (Real.exp (-(a * |x + u|)) - a / (a + 1) * Real.exp (-((a + 1) * |x + u|))) =
        Real.exp (-(a * |x + u|)) + a * (Real.exp (-(a * |x + u|)) - Real.exp (-((a + 1) * |x + u|))) := by
      field_simp; ring
    rw [e]
    linarith [mul_nonneg ha0 (sub_nonneg.2 h)]
  have h2 : Real.exp (a * |u|) ≤ (2 * Real.cosh u) ^ a := by
    rw [mul_comm, Real.exp_mul]
    exact Real.rpow_le_rpow (Real.exp_pos _).le (exp_abs_le_two_cosh u) ha0
  have h3 : 1 ≤ Real.exp (a * x) * (Real.exp (a * |u|) * Real.exp (-(a * |x + u|))) := by
    rw [← Real.exp_add, ← Real.exp_add]
    refine Real.one_le_exp ?_
    have := (abs_add_le x u).trans_eq (by rw [abs_of_nonneg hx])
    nlinarith [mul_le_mul_of_nonneg_left this ha0]
  simp only
  rw [wt_low]
  calc (2 * Real.cosh u)⁻¹ = 1 * (2 * Real.cosh u)⁻¹ := (one_mul _).symm
    _ ≤ Real.exp (a * x) * ((2 * Real.cosh u) ^ a * ((1 + a) * profile (2 * a) (x + u))) * (2 * Real.cosh u)⁻¹ := by
        refine mul_le_mul_of_nonneg_right (h3.trans ?_) (inv_nonneg.2 hc.le)
        exact mul_le_mul_of_nonneg_left (mul_le_mul h2 h1 (Real.exp_pos _).le (by positivity)) (Real.exp_pos _).le
    _ = _ := by rw [div_eq_mul_inv]; ring

lemma rpow_two_cosh_le (ha : 0 ≤ a) (u : ℝ) : (2 * Real.cosh u) ^ a ≤ 2 ^ a * Real.exp (a * |u|) := by
  refine (Real.rpow_le_rpow (two_cosh_pos u).le (two_cosh_le u) ha).trans (le_of_eq ?_)
  rw [Real.mul_rpow two_pos.le (Real.exp_pos _).le, ← Real.exp_mul, mul_comm a]

/-- The bound of the kernel for bounded ratios. -/
lemma lowInt_le_bounded (ha : a ∈ Icc (0 : ℝ) 1) (hx : 0 ≤ x) :
    Real.exp (a * x) * lowInt a x ≤ 2 ^ a * Real.exp (2 * a * x) * baseInt x := by
  have ha0 := ha.1
  rw [lowInt, baseInt, ← integral_const_mul, ← integral_const_mul]
  refine integral_mono ((integrable_lowInt ha x).const_mul _) ((integrable_base x).const_mul _) fun u => ?_
  have hc := two_cosh_pos u
  have h : |u| ≤ x + |x + u| := by
    have := abs_sub (x + u) x
    rw [add_sub_cancel_left, abs_of_nonneg hx] at this
    linarith
  simp only
  rw [wt_low, div_mul_eq_mul_div, ← mul_div_assoc, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ hc.le
  calc Real.exp (a * x) * ((2 * Real.cosh u) ^ a * Real.exp (-((a + 1) * |x + u|)))
      ≤ Real.exp (a * x) * (2 ^ a * Real.exp (a * |u|) * Real.exp (-((a + 1) * |x + u|))) := by
        have := rpow_two_cosh_le ha0 u; gcongr
    _ = 2 ^ a * (Real.exp (a * x) * Real.exp (a * |u|) * Real.exp (-((a + 1) * |x + u|))) := by ring
    _ ≤ 2 ^ a * (Real.exp (2 * a * x) * Real.exp (-|x + u|)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        exact Real.exp_le_exp.2 (by nlinarith [mul_le_mul_of_nonneg_left h ha0])
    _ = _ := by ring

/-- The bound of the kernel for large ratios. -/
lemma lowInt_le_large (ha : 0 < a) (ha1 : a ≤ 1) (hx : 0 ≤ x) :
    Real.exp (a * x) * lowInt a x ≤
      2 ^ a * Real.exp (-x) * ((Real.exp (2 * a * x) - 1) / (2 * a) + 1 / 2 + Real.exp (2 * a * x) / 2) := by
  have hI : a ∈ Icc (0 : ℝ) 1 := ⟨ha.le, ha1⟩
  have i := (integrable_lowInt hI x).const_mul (Real.exp (a * x))
  have hB : (0 : ℝ) < 2 ^ a := by positivity
  have key : ∀ u, Real.exp (a * x) * (wt (2 * a) u * Real.exp (-((a + 1) * |x + u|))) ≤
      2 ^ a * Real.exp (a * x + (a - 1) * |u| - (a + 1) * |x + u|) := fun u => by
    have h1 : wt (2 * a) u ≤ 2 ^ a * Real.exp ((a - 1) * |u|) := by
      rw [wt_low, div_le_iff₀ (two_cosh_pos u)]
      refine (rpow_two_cosh_le ha.le u).trans ?_
      rw [show a * |u| = (a - 1) * |u| + |u| by ring, Real.exp_add, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left (exp_abs_le_two_cosh u) (by positivity)
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le) (Real.exp_pos _).le).trans (le_of_eq ?_)
    rw [show a * x + (a - 1) * |u| - (a + 1) * |x + u| = a * x + ((a - 1) * |u| + -((a + 1) * |x + u|)) by ring, Real.exp_add, Real.exp_add]
    ring
  have p1 : ∫ u in Ioi (0 : ℝ), Real.exp (a * x) * (wt (2 * a) u * Real.exp (-((a + 1) * |x + u|))) ≤
      2 ^ a * Real.exp (-x) * (1 / 2) := by
    have e : ∫ u in Ioi (0 : ℝ), 2 ^ a * Real.exp (-x) * Real.exp (-2 * u) = 2 ^ a * Real.exp (-x) * (1 / 2) := by
      rw [integral_const_mul, integral_exp_mul_Ioi (by norm_num)]; norm_num
    rw [← e]
    refine setIntegral_mono_on i.integrableOn ((integrableOn_exp_mul_Ioi (by norm_num) 0).const_mul _) measurableSet_Ioi fun u hu => ?_
    have hu' : 0 < u := hu
    refine (key u).trans (le_of_eq ?_)
    rw [abs_of_pos hu', abs_of_pos (by linarith), mul_assoc, ← Real.exp_add]; congr 2; ring
  have p2 : ∫ u in Iic (-x), Real.exp (a * x) * (wt (2 * a) u * Real.exp (-((a + 1) * |x + u|))) ≤
      2 ^ a * Real.exp (-x) * (Real.exp (2 * a * x) / 2) := by
    have e : ∫ u in Iic (-x), 2 ^ a * Real.exp (2 * a * x + x) * Real.exp (2 * u) = 2 ^ a * Real.exp (-x) * (Real.exp (2 * a * x) / 2) := by
      have e0 : Real.exp (2 * a * x + x) * Real.exp (2 * -x) = Real.exp (-x) * Real.exp (2 * a * x) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      rw [integral_const_mul, integral_exp_mul_Iic two_pos]
      linear_combination 2 ^ a / 2 * e0
    rw [← e]
    refine setIntegral_mono_on i.integrableOn ((integrableOn_exp_mul_Iic two_pos _).const_mul _) measurableSet_Iic fun u hu => ?_
    have hu' : u ≤ -x := hu
    refine (key u).trans (le_of_eq ?_)
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith), mul_assoc, ← Real.exp_add]; congr 2; ring
  have p3 : ∫ u in Ioc (-x) 0, Real.exp (a * x) * (wt (2 * a) u * Real.exp (-((a + 1) * |x + u|))) ≤
      2 ^ a * Real.exp (-x) * ((Real.exp (2 * a * x) - 1) / (2 * a)) := by
    have e : ∫ u in Ioc (-x) 0, 2 ^ a * Real.exp (-x) * Real.exp (-(2 * a) * u) =
        2 ^ a * Real.exp (-x) * ((Real.exp (2 * a * x) - 1) / (2 * a)) := by
      rw [integral_const_mul, ← intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_comp_mul_left (fun u => Real.exp u) (neg_ne_zero.2 (mul_pos two_pos ha).ne'),
        integral_exp, smul_eq_mul, mul_zero, Real.exp_zero, show -(2 * a) * -x = 2 * a * x by ring]
      field_simp; ring
    rw [← e]
    refine setIntegral_mono_on i.integrableOn ((Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioc_subset_Icc_self)
      measurableSet_Ioc fun u hu => ?_
    refine (key u).trans (le_of_eq ?_)
    rw [abs_of_nonpos hu.2, abs_of_pos (by linarith [hu.1]), mul_assoc, ← Real.exp_add]; congr 2; ring
  rw [lowInt, ← integral_const_mul, ← intervalIntegral.integral_Iic_add_Ioi (b := (0 : ℝ)) i.integrableOn i.integrableOn,
    ← Iic_union_Ioc_eq_Iic (show -x ≤ 0 by linarith),
    setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc i.integrableOn i.integrableOn]
  linarith

/-- **Rectangles near the lower end.** The second variation is at most `d₋(H) (H ^ e - 1) / log H`, up to a factor that tends to
one with the distance `e = 2 a` from the end, uniformly in the ratio `H = exp x`. -/
theorem exists_boxCurv_low_le {ε : ℝ} (hε : 0 < ε) : ∃ a₀ > 0, ∀ a, 0 < a → a ≤ a₀ → ∀ x > 0,
    boxCurv (2 * a) x ≤ (1 + ε) * (dMinus (Real.exp x) * ((Real.exp (2 * a * x) - 1) / x)) := by
  set X := 2 / ε with hX
  have hX0 : 0 < X := by positivity
  have t1 : ∀ᶠ a : ℝ in 𝓝 0, (1 + 200 * a) * (1 + a) * 2 ^ a * Real.exp (2 * a * X) < 1 + ε := by
    have c : Continuous fun a : ℝ => (1 + 200 * a) * (1 + a) * 2 ^ a * Real.exp (2 * a * X) := by
      have : Continuous fun a : ℝ => (2 : ℝ) ^ a := Real.continuous_const_rpow two_ne_zero
      fun_prop
    refine c.continuousAt.eventually_lt continuousAt_const ?_
    simp; linarith
  have t2 : ∀ᶠ a : ℝ in 𝓝 0, (1 + 200 * a) * (1 + a) * 2 ^ a * (1 + a + 1 / X) < 1 + ε := by
    have c : Continuous fun a : ℝ => (1 + 200 * a) * (1 + a) * 2 ^ a * (1 + a + 1 / X) := by
      have : Continuous fun a : ℝ => (2 : ℝ) ^ a := Real.continuous_const_rpow two_ne_zero
      fun_prop
    refine c.continuousAt.eventually_lt continuousAt_const ?_
    simp [hX]; linarith
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.1 (t1.and t2)
  refine ⟨min (r / 2) 1, by positivity, fun a ha hle x hx => ?_⟩
  have ha1 : a ≤ 1 := hle.trans (min_le_right _ _)
  have har : a < r := by linarith [hle.trans (min_le_left _ _)]
  obtain ⟨h1, h2⟩ := h (y := a) (by rw [Real.dist_eq, sub_zero, abs_of_pos ha]; exact har)
  have hI : a ∈ Icc (0 : ℝ) 1 := ⟨ha.le, ha1⟩
  have hp := mem_two_mul hI
  have hf := boxFun_pos hp x
  have hb := baseInt_pos x
  have hE := lowInt_pos hI hx.le
  have hB : (0 : ℝ) < 2 ^ a := by positivity
  have hpi := Real.pi_pos
  have k0 : lowInt a x / boxFun (2 * a) x ≤ (1 + a) * (2 / Real.pi) * (Real.exp (a * x) * lowInt a x) := by
    rw [div_le_iff₀ hf]
    have := mul_le_mul_of_nonneg_left (le_boxFun_low hI hx.le) (show 0 ≤ 2 / Real.pi * lowInt a x by positivity)
    have e : 2 / Real.pi * lowInt a x * (Real.pi / 2) = lowInt a x := by field_simp
    rw [e] at this; linarith
  have k1 : boxCurv (2 * a) x ≤ 2 * a * (1 + 200 * a) * ((1 + a) * (2 / Real.pi) * (Real.exp (a * x) * lowInt a x)) :=
    (boxCurv_le_lowInt hI hx.le).trans (mul_le_mul_of_nonneg_left k0 (by positivity))
  set Y := (Real.exp (2 * a * x) - 1) / (2 * a) with hY
  have eY : (Real.exp (2 * a * x) - 1) / x = 2 * a * (Y / x) := by rw [hY]; field_simp
  have hYx : x ≤ Y := by
    rw [hY, le_div_iff₀ (by positivity)]
    linarith [Real.add_one_le_exp (2 * a * x)]
  have hY0 : 0 < Y := hx.trans_le hYx
  rw [dMinus_exp, eY]
  rcases le_total x X with hc | hc
  · have k2 : Real.exp (a * x) * lowInt a x ≤ 2 ^ a * Real.exp (2 * a * X) * baseInt x :=
      (lowInt_le_bounded hI hx.le).trans (by gcongr)
    calc boxCurv (2 * a) x ≤ 2 * a * (1 + 200 * a) * ((1 + a) * (2 / Real.pi) * (2 ^ a * Real.exp (2 * a * X) * baseInt x)) :=
          k1.trans (by gcongr)
      _ = (1 + 200 * a) * (1 + a) * 2 ^ a * Real.exp (2 * a * X) * (2 / Real.pi * baseInt x * (2 * a * 1)) := by ring
      _ ≤ (1 + ε) * (2 / Real.pi * baseInt x * (2 * a * (Y / x))) := by
          have : 1 ≤ Y / x := by rwa [le_div_iff₀ hx, one_mul]
          exact mul_le_mul h1.le (by gcongr) (by positivity) (by positivity)
  · have e : Real.exp (2 * a * x) = 1 + 2 * a * Y := by rw [hY]; field_simp; ring
    have k2 : Real.exp (a * x) * lowInt a x ≤ 2 ^ a * (1 + a + 1 / X) * (baseInt x * (Y / x)) := by
      refine (lowInt_le_large ha ha1 hx.le).trans ?_
      rw [← hY, e]
      have q1 : Y + 1 / 2 + (1 + 2 * a * Y) / 2 ≤ (1 + a + 1 / X) * Y := by
        have : 1 ≤ 1 / X * Y := by
          rw [one_div, inv_mul_eq_div, le_div_iff₀ hX0]; linarith
        nlinarith
      have q2 : Real.exp (-x) ≤ baseInt x / x := by
        rw [le_div_iff₀ hx]; linarith [mul_exp_le_baseInt x]
      calc 2 ^ a * Real.exp (-x) * (Y + 1 / 2 + (1 + 2 * a * Y) / 2) ≤ 2 ^ a * (baseInt x / x) * ((1 + a + 1 / X) * Y) := by
            gcongr
        _ = _ := by ring
    calc boxCurv (2 * a) x ≤ 2 * a * (1 + 200 * a) * ((1 + a) * (2 / Real.pi) * (2 ^ a * (1 + a + 1 / X) * (baseInt x * (Y / x)))) :=
          k1.trans (by gcongr)
      _ = (1 + 200 * a) * (1 + a) * 2 ^ a * (1 + a + 1 / X) * (2 / Real.pi * baseInt x * (2 * a * (Y / x))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h2.le (by positivity)

end InverseConstants
