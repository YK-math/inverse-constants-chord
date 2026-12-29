/-
Copyright (c) 2026 YK-math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: YK-math
-/
module

public import InverseConstants.LogEnergy
public import InverseConstants.SquareHom

@[expose] public section

/-!
# The second difference of the logarithmic energy of a rectangle

The directional integral of a rectangle is bounded below by the explicit coefficient of the upper end.
-/

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace InverseConstants

variable {H t : ℝ}

/-- The second difference of the logarithm of the norm of a rectangle. -/
noncomputable def rectDiff (H t s r : ℝ) : ℝ :=
  (Real.log ((H * Real.exp t * s) ^ 2 + (Real.exp (-t) * r) ^ 2) + Real.log ((H * Real.exp (-t) * s) ^ 2 + (Real.exp t * r) ^ 2)) / 2 -
    Real.log ((H * s) ^ 2 + r ^ 2)

/-- The same quantity as a function of the logarithmic ratio. -/
noncomputable def rectProf (H t x : ℝ) : ℝ := 1 / 2 * Real.log (1 + (Real.cosh (4 * t) - 1) / (2 * Real.cosh (x + Real.log H) ^ 2))

lemma rect_prod (H t s r : ℝ) : ((H * Real.exp t * s) ^ 2 + (Real.exp (-t) * r) ^ 2) * ((H * Real.exp (-t) * s) ^ 2 + (Real.exp t * r) ^ 2) =
    ((H * s) ^ 2 + r ^ 2) ^ 2 + 2 * (Real.cosh (4 * t) - 1) * (H * s * r) ^ 2 := by
  have e : Real.exp (-t) = (Real.exp t)⁻¹ := Real.exp_neg t
  have hc : Real.cosh (4 * t) = ((Real.exp t) ^ 4 + ((Real.exp t) ^ 4)⁻¹) / 2 := by
    rw [Real.cosh_eq, Real.exp_neg, ← Real.exp_natCast_mul]; norm_num
  have hE := (Real.exp_pos t).ne'
  rw [hc, e]; field_simp; ring

lemma rectDiff_nonneg (H t s r : ℝ) : 0 ≤ rectDiff H t s r := by
  have p1 := Real.exp_pos t
  have p2 := Real.exp_pos (-t)
  by_cases h0 : (H * s) ^ 2 + r ^ 2 = 0
  · have h1 : H * s = 0 := by nlinarith [sq_nonneg (H * s), sq_nonneg r]
    have h2 : r = 0 := by nlinarith [sq_nonneg (H * s), sq_nonneg r]
    have e1 : H * Real.exp t * s = 0 := by linear_combination Real.exp t * h1
    have e2 : H * Real.exp (-t) * s = 0 := by linear_combination Real.exp (-t) * h1
    rw [rectDiff, h1, e1, e2, h2]; simp
  have hp : 0 < (H * s) ^ 2 + r ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h0)
  have hpr : (((H * s) ^ 2 + r ^ 2)) ^ 2 ≤ ((H * Real.exp t * s) ^ 2 + (Real.exp (-t) * r) ^ 2) * ((H * Real.exp (-t) * s) ^ 2 + (Real.exp t * r) ^ 2) := by
    rw [rect_prod]
    have := mul_nonneg (mul_nonneg zero_le_two (sub_nonneg.2 (Real.one_le_cosh (4 * t)))) (sq_nonneg (H * s * r))
    linarith
  have hpp := lt_of_lt_of_le (pow_pos hp 2) hpr
  have h1 : (H * Real.exp t * s) ^ 2 + (Real.exp (-t) * r) ^ 2 ≠ 0 := fun h => by rw [h, zero_mul] at hpp; exact lt_irrefl _ hpp
  have h2 : (H * Real.exp (-t) * s) ^ 2 + (Real.exp t * r) ^ 2 ≠ 0 := fun h => by rw [h, mul_zero] at hpp; exact lt_irrefl _ hpp
  have := Real.log_le_log (pow_pos hp 2) hpr
  rw [Real.log_mul h1 h2, Real.log_pow] at this
  push_cast at this
  rw [rectDiff]; linarith

lemma rectDiff_eq (hH : 0 < H) (t : ℝ) {s r : ℝ} (hs : 0 < s) (hr : 0 < r) : rectDiff H t s r = rectProf H t (Real.log (s / r)) := by
  have p1 := Real.exp_pos t
  have p2 := Real.exp_pos (-t)
  have hp : 0 < (H * s) ^ 2 + r ^ 2 := by positivity
  have e : Real.log (s / r) + Real.log H = Real.log (H * s / r) := by
    rw [← Real.log_mul (by positivity) hH.ne']; congr 1; field_simp
  have hx : 0 < H * s / r := by positivity
  have hc : Real.cosh (Real.log (s / r) + Real.log H) = ((H * s) ^ 2 + r ^ 2) / (2 * (H * s * r)) := by
    rw [e, Real.cosh_log hx]; field_simp
  rw [rectDiff, ← Real.log_mul (by positivity) (by positivity), rect_prod, rectProf, hc,
    show 1 + (Real.cosh (4 * t) - 1) / (2 * (((H * s) ^ 2 + r ^ 2) / (2 * (H * s * r))) ^ 2) =
      (((H * s) ^ 2 + r ^ 2) ^ 2 + 2 * (Real.cosh (4 * t) - 1) * (H * s * r) ^ 2) / ((H * s) ^ 2 + r ^ 2) ^ 2 by field_simp]
  have : 0 < ((H * s) ^ 2 + r ^ 2) ^ 2 + 2 * (Real.cosh (4 * t) - 1) * (H * s * r) ^ 2 := by
    have := mul_nonneg (mul_nonneg zero_le_two (sub_nonneg.2 (Real.one_le_cosh (4 * t)))) (sq_nonneg (H * s * r))
    positivity
  rw [Real.log_div this.ne' (by positivity), Real.log_pow]
  push_cast; ring

lemma rectProf_ge (H t x : ℝ) : 2 * t ^ 2 / Real.cosh (2 * t) ^ 2 * (1 / Real.cosh (x + Real.log H) ^ 2) ≤ rectProf H t x := by
  set C := Real.cosh (x + Real.log H) with hC
  have hC1 : 1 ≤ C := Real.one_le_cosh _
  have hC2 : 1 ≤ C ^ 2 := one_le_pow₀ hC1
  have hK : 0 < Real.cosh (2 * t) ^ 2 := pow_pos (Real.cosh_pos _) 2
  have e : Real.cosh (4 * t) = 2 * Real.cosh (2 * t) ^ 2 - 1 := by
    rw [show 4 * t = 2 * (2 * t) by ring, Real.cosh_two_mul]; linarith [Real.cosh_sq (2 * t)]
  have hd : 4 * t ^ 2 ≤ Real.cosh (2 * t) ^ 2 - 1 := by
    have h1 : (2 * t) ^ 2 ≤ Real.sinh (2 * t) ^ 2 := sq_le_sq.2 (by
      rw [Real.abs_sinh]; exact Real.self_le_sinh_iff.2 (abs_nonneg _))
    linarith [Real.cosh_sq (2 * t)]
  set K := Real.cosh (2 * t) ^ 2 with hKd
  have hK1 : 1 ≤ K := by nlinarith [sq_nonneg t]
  have ex : (Real.cosh (4 * t) - 1) / (2 * C ^ 2) = (K - 1) / C ^ 2 := by rw [e]; field_simp; ring
  rw [rectProf, ex]
  have hy0 : 0 ≤ (K - 1) / C ^ 2 := div_nonneg (by linarith) (by positivity)
  have hy1 : (K - 1) / C ^ 2 ≤ K - 1 := div_le_self (by linarith) hC2
  have h1 := Real.one_sub_inv_le_log_of_pos (show 0 < 1 + (K - 1) / C ^ 2 by linarith)
  have h2 : (K - 1) / C ^ 2 / K ≤ 1 - (1 + (K - 1) / C ^ 2)⁻¹ := by
    rw [show 1 - (1 + (K - 1) / C ^ 2)⁻¹ = (K - 1) / C ^ 2 / (1 + (K - 1) / C ^ 2) by field_simp; ring]
    exact div_le_div_of_nonneg_left hy0 (by linarith) (by linarith)
  have h3 : 4 * t ^ 2 / C ^ 2 / K ≤ (K - 1) / C ^ 2 / K := by gcongr
  have h4 : 2 * t ^ 2 / K * (1 / C ^ 2) = 1 / 2 * (4 * t ^ 2 / C ^ 2 / K) := by field_simp; ring
  rw [h4]; linarith

lemma measurable_rectDiff (H t : ℝ) : Measurable (Function.uncurry (rectDiff H t)) := by
  have ml := Real.measurable_log
  unfold rectDiff Function.uncurry; fun_prop

lemma profile_two_neg (x : ℝ) : profile 2 (-x) = profile 2 x := by rw [profile_two, profile_two, abs_neg]

/-- The logarithmic energy of the rectangle. -/
lemma dirInt_rect (hH : 0 < H) (ht0 : 0 ≤ t) (ht : t ≤ 1 / 8) :
    16 * dirInt H 0 t = ∫⁻ x, ENNReal.ofReal (32 / 3 * profile 2 x) * ENNReal.ofReal (Real.pi * rectProf H t x) := by
  have hpi := Real.pi_pos
  have hE := Real.exp_pos t
  have hE' := Real.exp_pos (-t)
  have hE1 : Real.exp t ≤ 2 := by
    have h1 := Real.exp_bound_div_one_sub_of_interval ht0 (by linarith)
    exact h1.trans (by rw [div_le_iff₀ (by linarith)]; linarith)
  have hE2 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hE3 : 1 ≤ Real.exp t := Real.one_le_exp ht0
  set D := 8 * (H + 1) with hDd
  have hD : 0 < D := by positivity
  have hD1 : 1 ≤ D := by linarith
  have hlog : 0 ≤ Real.log D := Real.log_nonneg hD1
  have e := sqEnergy_diff (a := H) (b := 0) (c := 1) (M := Real.log D) hH one_pos ht0 hlog (by
    rw [Real.exp_log hD, abs_zero]; nlinarith)
  -- the pointwise identity
  have bd : ∀ A B s r : ℝ, 0 ≤ A → 0 ≤ B → A ≤ 2 * (H + 1) → B ≤ 2 * (H + 1) → |s| ≤ 2 → |r| ≤ 2 →
      Real.log ((A * s) ^ 2 + (B * r) ^ 2) / 2 ≤ Real.log D := fun A B s r hA hB hA' hB' hs hr => by
    rcases eq_or_ne ((A * s) ^ 2 + (B * r) ^ 2) 0 with h | h
    · rw [h]; simpa using hlog
    have hq : 0 < (A * s) ^ 2 + (B * r) ^ 2 := lt_of_le_of_ne (by positivity) h.symm
    have b1 : (A * s) ^ 2 ≤ (4 * (H + 1)) ^ 2 := sq_le_sq.2 (by
      rw [abs_mul, abs_of_nonneg hA, abs_of_pos (by positivity : 0 < 4 * (H + 1))]
      nlinarith [mul_le_mul hA' hs (abs_nonneg _) (by positivity)])
    have b2 : (B * r) ^ 2 ≤ (4 * (H + 1)) ^ 2 := sq_le_sq.2 (by
      rw [abs_mul, abs_of_nonneg hB, abs_of_pos (by positivity : 0 < 4 * (H + 1))]
      nlinarith [mul_le_mul hB' hr (abs_nonneg _) (by positivity)])
    have := Real.log_le_log hq (show (A * s) ^ 2 + (B * r) ^ 2 ≤ D ^ 2 by rw [hDd]; nlinarith [sq_nonneg (H + 1)])
    rw [Real.log_pow] at this; push_cast at this; linarith
  have key : sqEnergy (H * Real.exp t) (0 * Real.exp (-t)) (1 * Real.exp (-t)) (Real.log D) +
      sqEnergy (H * Real.exp (-t)) (0 * Real.exp t) (1 * Real.exp t) (Real.log D) +
      ∫⁻ x in unitSq, ∫⁻ y in unitSq, ENNReal.ofReal (Real.pi * rectDiff H t (x 0 - y 0) (x 1 - y 1)) = 2 * sqEnergy H 0 1 (Real.log D) := by
    have ml := Real.measurable_log
    have m0 : ∀ a b c : ℝ, Measurable (Function.uncurry fun x y : Plane => ENNReal.ofReal (Real.pi * (Real.log D - Real.log (qf a b c (x - y)) / 2 + Real.log 2))) := by
      intro a b c
      have := (continuous_qf a b c).measurable
      unfold Function.uncurry; fun_prop
    have m1 : Measurable (Function.uncurry fun x y : Plane => ENNReal.ofReal (Real.pi * rectDiff H t (x 0 - y 0) (x 1 - y 1))) := by
      unfold rectDiff Function.uncurry; fun_prop
    have m0' : ∀ a b c : ℝ, ∀ x, Measurable fun y : Plane => ENNReal.ofReal (Real.pi * (Real.log D - Real.log (qf a b c (x - y)) / 2 + Real.log 2)) :=
      fun a b c x => (m0 a b c).of_uncurry_left
    have M0 : ∀ a b c : ℝ, Measurable fun x : Plane => ∫⁻ y in unitSq, ENNReal.ofReal (Real.pi * (Real.log D - Real.log (qf a b c (x - y)) / 2 + Real.log 2)) :=
      fun a b c => (m0 a b c).lintegral_prod_right'
    have M1 : Measurable fun x : Plane => ∫⁻ y in unitSq, ENNReal.ofReal (Real.pi * rectDiff H t (x 0 - y 0) (x 1 - y 1)) := m1.lintegral_prod_right'
    unfold sqEnergy
    rw [← lintegral_add_left (M0 _ _ _), ← lintegral_add_right _ M1, ← lintegral_const_mul _ (M0 _ _ _)]
    refine setLIntegral_congr_fun measurableSet_unitSq fun x hx => ?_
    simp only []
    have m1' : Measurable fun y : Plane => ENNReal.ofReal (Real.pi * rectDiff H t (x 0 - y 0) (x 1 - y 1)) := m1.of_uncurry_left
    rw [← lintegral_add_left (m0' _ _ _ x), ← lintegral_add_right _ m1', ← lintegral_const_mul _ (m0' _ _ _ x)]
    refine setLIntegral_congr_fun measurableSet_unitSq fun y hy => ?_
    have sb : ∀ i, |x i| ≤ 1 → |y i| ≤ 1 → |x i - y i| ≤ 2 := fun i h1 h2 => (abs_sub _ _).trans (by linarith)
    have s0 := sb 0 hx.1 hy.1
    have s1 := sb 1 hx.2 hy.2
    set s := x 0 - y 0
    set r := x 1 - y 1
    have q0 : qf (H * Real.exp t) (0 * Real.exp (-t)) (1 * Real.exp (-t)) (x - y) = (H * Real.exp t * s) ^ 2 + (Real.exp (-t) * r) ^ 2 := by
      simp only [qf, PiLp.sub_apply]; ring
    have q1 : qf (H * Real.exp (-t)) (0 * Real.exp t) (1 * Real.exp t) (x - y) = (H * Real.exp (-t) * s) ^ 2 + (Real.exp t * r) ^ 2 := by
      simp only [qf, PiLp.sub_apply]; ring
    have q2 : qf H 0 1 (x - y) = (H * s) ^ 2 + (1 * r) ^ 2 := by simp only [qf, PiLp.sub_apply]; ring
    have b0 := bd (H * Real.exp t) (Real.exp (-t)) s r (by positivity) hE'.le (by nlinarith) (by linarith) s0 s1
    have b1 := bd (H * Real.exp (-t)) (Real.exp t) s r (by positivity) hE.le (by nlinarith) (by linarith) s0 s1
    have b2 := bd H 1 s r hH.le zero_le_one (by linarith) (by linarith) s0 s1
    have l2 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
    have nn := rectDiff_nonneg H t s r
    simp only [q0, q1, q2]
    rw [← ENNReal.ofReal_add (mul_nonneg hpi.le (by linarith)) (mul_nonneg hpi.le (by linarith)),
      ← ENNReal.ofReal_add (add_nonneg (mul_nonneg hpi.le (by linarith)) (mul_nonneg hpi.le (by linarith))) (mul_nonneg hpi.le nn),
      two_mul, ← ENNReal.ofReal_add (mul_nonneg hpi.le (by linarith)) (mul_nonneg hpi.le (by linarith))]
    congr 1
    rw [rectDiff, one_mul]; ring
  have F : Frm H 0 1 (min H 1) (max H 1) := by
    have e0 : ∀ v : Plane, ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := fun v => by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    have hm : 0 < min H 1 := lt_min hH one_pos
    have k1 : (min H 1) ^ 2 ≤ H ^ 2 := pow_le_pow_left₀ hm.le (min_le_left _ _) 2
    have k2 : (min H 1) ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ hm.le (min_le_right H 1) 2
    have k3 : H ^ 2 ≤ (max H 1) ^ 2 := pow_le_pow_left₀ hH.le (le_max_left _ _) 2
    have k4 : 1 ≤ (max H 1) ^ 2 := by simpa using pow_le_pow_left₀ zero_le_one (le_max_right H 1) 2
    refine ⟨hH, one_pos, hm, fun v => ?_, fun v => ?_⟩
    · refine Real.le_sqrt_of_sq_le ?_
      rw [mul_pow, e0, qf]; nlinarith [mul_le_mul_of_nonneg_right k1 (sq_nonneg (v 0)), mul_le_mul_of_nonneg_right k2 (sq_nonneg (v 1))]
    · refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      rw [mul_pow, e0, qf]; nlinarith [mul_le_mul_of_nonneg_right k3 (sq_nonneg (v 0)), mul_le_mul_of_nonneg_right k4 (sq_nonneg (v 1))]
  have fin : 2 * sqEnergy H 0 1 (Real.log D) ≠ ⊤ := by
    rw [sqEnergy_ker F hD1 (by rcases max_choice H 1 with h | h <;> rw [h] <;> linarith)]
    exact ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top
  rw [div_one, zero_div, ← key] at e
  rw [← key] at fin
  have h16 := (ENNReal.add_right_inj (ENNReal.add_ne_top.1 fin).1).1 e
  have h16' : 16 * dirInt H 0 t = ∫⁻ x in unitSq, ∫⁻ y in unitSq, ENNReal.ofReal (Real.pi * rectDiff H t (x 0 - y 0) (x 1 - y 1)) := h16
  rw [h16']
  have ml := Real.measurable_log
  refine lintegral_sq_ratio (F := fun s r => ENNReal.ofReal (Real.pi * rectDiff H t s r)) (Ψ := fun x => ENNReal.ofReal (Real.pi * rectProf H t x)) ?_ ?_ ?_ ?_ ?_
  · exact ((measurable_rectDiff H t).const_mul _).ennreal_ofReal
  · have := Real.continuous_cosh.measurable
    unfold rectProf; fun_prop
  · intro a b; simp only [rectDiff, mul_neg, neg_sq]
  · intro a b; simp only [rectDiff, mul_neg, neg_sq]
  · intro a ha b hb; simp only [rectDiff_eq hH t ha hb]

lemma integrable_sech_two (x : ℝ) : Integrable fun u : ℝ => 1 / Real.cosh u ^ 2 * profile 2 (x + u) :=
  (integrable_sechInt (p := 2) ⟨by norm_num, le_rfl⟩ x).congr (ae_of_all _ fun u => by simp [wt])

lemma dPlus_nonneg (hH : 0 < H) : 0 ≤ dPlus H := by
  have := integral_nonneg (μ := volume) fun u : ℝ => mul_nonneg (one_div_nonneg.2 (sq_nonneg (Real.cosh u))) (profile_two_nonneg (Real.log H + u))
  rw [integral_sech_profile, Real.exp_log hH] at this
  linarith

/-- **The directional integral of the rectangle dominates the explicit coefficient.** -/
theorem dirInt_rect_ge (hH : 0 < H) (ht0 : 0 ≤ t) (ht : t ≤ 1 / 8) (hf : dirInt H 0 t ≠ ⊤) :
    64 * dPlus H * t ^ 2 / Real.cosh (2 * t) ^ 2 ≤ 16 / Real.pi * (dirInt H 0 t).toReal := by
  have hpi := Real.pi_pos
  have hK : 0 < Real.cosh (2 * t) ^ 2 := pow_pos (Real.cosh_pos _) 2
  have hd := dPlus_nonneg hH
  have e := integral_sech_profile (Real.log H)
  rw [Real.exp_log hH] at e
  have i : Integrable fun x : ℝ => 1 / Real.cosh (x + Real.log H) ^ 2 * profile 2 x := by
    have := (integrable_sech_two (Real.log H)).comp_neg.comp_add_right (Real.log H)
    refine this.congr (ae_of_all _ fun x => ?_)
    simp only [Real.cosh_neg]
    rw [show Real.log H + -(x + Real.log H) = -x by ring, profile_two_neg]
  have e' : ∫ x, 1 / Real.cosh (x + Real.log H) ^ 2 * profile 2 x = 3 * dPlus H := by
    have a := integral_neg_eq_self (fun u : ℝ => 1 / Real.cosh u ^ 2 * profile 2 (Real.log H + u)) volume
    have b := integral_add_right_eq_self (μ := volume) (fun u : ℝ => 1 / Real.cosh (-u) ^ 2 * profile 2 (Real.log H + -u)) (Real.log H)
    rw [← e, ← a, ← b]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [Real.cosh_neg]
    rw [show Real.log H + -(x + Real.log H) = -x by ring, profile_two_neg]
  set k := Real.pi * (64 / 3) * (t ^ 2 / Real.cosh (2 * t) ^ 2) with hk
  have hk0 : 0 ≤ k := by positivity
  have low : ENNReal.ofReal (k * (3 * dPlus H)) ≤ 16 * dirInt H 0 t := by
    rw [dirInt_rect hH ht0 ht, ← e', ← integral_const_mul, ofReal_integral_eq_lintegral_ofReal (i.const_mul k)
      (ae_of_all _ fun x => mul_nonneg hk0 (mul_nonneg (by positivity) (profile_two_nonneg x)))]
    refine lintegral_mono fun x => ?_
    have hp := profile_two_nonneg x
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := mul_le_mul_of_nonneg_left (rectProf_ge H t x) (show 0 ≤ 32 / 3 * profile 2 x * Real.pi by positivity)
    calc _ = _ := by rw [hk]; ring
      _ ≤ _ := h1
      _ = _ := by ring
  have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hf) low
  rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_mul] at h2
  have h3 : (16 : ℝ≥0∞).toReal = 16 := by norm_num
  rw [h3] at h2
  calc 64 * dPlus H * t ^ 2 / Real.cosh (2 * t) ^ 2 = 1 / Real.pi * (k * (3 * dPlus H)) := by rw [hk]; field_simp
    _ ≤ 1 / Real.pi * (16 * (dirInt H 0 t).toReal) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by ring

end InverseConstants
