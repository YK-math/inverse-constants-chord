/-
Copyright (c) 2026 YK-math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: YK-math
-/
module


public import InverseConstants.ShapeDist
public import InverseConstants.CompareUpper

@[expose] public section

/-!
# The derivative distance and the area

The square of the derivative distance is at most a constant times the deficit of the area plus the square of half the
oscillation. In the other direction the area of a body changes at most quadratically, in the derivative norm, under a symmetric
perturbation of its logarithmic support function.
-/

open Set Filter Topology MeasureTheory
open scoped NNReal Pointwise

namespace InverseConstants

variable {f g u v : Dir → ℝ} {K L : Set Plane} {k : ℝ}

lemma PerLip.angForm_mul {g : ℝ → ℝ} (a : ℝ) : angForm (fun θ => a * g θ) = a ^ 2 * angForm g := by
  unfold angForm; rw [← intervalIntegral.integral_const_mul]; congr 1; funext θ
  rw [deriv_const_mul_field]; ring

lemma PerLip.angForm_le {g : ℝ → ℝ} (hg : PerLip g) {M : ℝ} (h : ∀ θ, |g θ| ≤ M) : angForm g ≤ Real.pi * M ^ 2 := by
  rw [hg.angForm_eq]
  have h1 : 0 ≤ ∫ θ in (0 : ℝ)..Real.pi, deriv g θ ^ 2 := intervalIntegral.integral_nonneg Real.pi_pos.le fun _ _ => sq_nonneg _
  have h2 : ∫ θ in (0 : ℝ)..Real.pi, g θ ^ 2 ≤ ∫ _ in (0 : ℝ)..Real.pi, M ^ 2 :=
    intervalIntegral.integral_mono_on Real.pi_pos.le ((hg.continuous.pow 2).intervalIntegrable _ _) intervalIntegrable_const
      fun θ _ => sq_le_sq' (by linarith [(abs_le.1 (h θ)).1]) (abs_le.1 (h θ)).2
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h2
  linarith

lemma PerLip.angForm_parallelogram {f g : ℝ → ℝ} (hf : PerLip f) (hg : PerLip g) :
    angForm (fun θ => (f θ + g θ) / 2) + angForm (fun θ => (g θ - f θ) / 2) = (angForm f + angForm g) / 2 := by
  have h1 : PerLip fun θ => (f θ + g θ) / 2 := by simpa [div_eq_inv_mul] using (hf.add hg).const_mul 2⁻¹
  have h2 : PerLip fun θ => (g θ - f θ) / 2 := by simpa [div_eq_inv_mul] using (hg.sub hf).const_mul 2⁻¹
  have i : ∀ {h : ℝ → ℝ}, PerLip h → IntervalIntegrable (fun θ => h θ ^ 2 - deriv h θ ^ 2) volume 0 Real.pi := fun hh =>
    ((hh.continuous.pow 2).intervalIntegrable _ _).sub (hh.ii_deriv_sq _ _)
  unfold angForm
  rw [← intervalIntegral.integral_add (i h1) (i h2), ← intervalIntegral.integral_add (i hf) (i hg), ← intervalIntegral.integral_div]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [hf.ae_diff, hg.ae_diff] with θ a b _
  have d1 : deriv (fun θ => (f θ + g θ) / 2) θ = _ := ((a.hasDerivAt.add b.hasDerivAt).div_const 2).deriv
  have d2 : deriv (fun θ => (g θ - f θ) / 2) θ = _ := ((b.hasDerivAt.sub a.hasDerivAt).div_const 2).deriv
  rw [d1, d2]; ring

lemma IsBody.angForm_exp (hK : IsBody K) (a : ℝ) :
    angForm (fun t : ℝ => Real.exp (logSupp K (t : Dir) + a)) = Real.exp a ^ 2 * (volume K).toReal := by
  rw [← hK.angForm_supp, ← PerLip.angForm_mul]; congr 1; funext t
  rw [Real.exp_add, hK.exp_logSupp, mul_comm]

lemma wulff_id_add (f : Dir → ℝ) (a : ℝ) : wulff id (fun θ => f θ + a) = Real.exp a • wulff id f := by rw [smul_wulff]

lemma abs_exp_sub_one_le_mul (x : ℝ) : |Real.exp x - 1| ≤ |x| * Real.exp |x| := by
  have h1 := Real.add_one_le_exp x
  have h2 := Real.add_one_le_exp (-x)
  have h3 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
  have h5 := Real.exp_pos x
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (by linarith)]; nlinarith
  · rw [abs_of_nonpos h, abs_of_nonpos (by linarith [Real.exp_le_one_iff.2 h])]
    have : 1 ≤ Real.exp (-x) := Real.one_le_exp (by linarith)
    nlinarith

set_option maxHeartbeats 1000000 in
-- many explicit estimates in one place
/-- **The derivative distance is controlled by the deficit of the area and half the oscillation.** -/
theorem exists_shapeDist_sq_le (hBM : ∀ q ∈ Icc (1 : ℝ) 3, LogBrunnMinkowski q) (hk : 0 < k) :
    ∃ C > 0, ∀ {K L : Set Plane}, IsBody K → IsBody L → Round k K → Round k L →
      shapeDist K L ^ 2 ≤ C * (deficit areaFun K L + logDist K L ^ 2) := by
  have hp := Real.pi_pos
  set l := -Real.log k with hl
  set b := l ^ 2 + 2 * l with hb
  refine ⟨k⁻¹ ^ 6 * (8 * Real.pi * (2 * Real.exp b + (1 + k⁻¹ ^ 2) * Real.exp (2 * l) ^ 2)), by positivity, fun {K L} hK hL rK rL => ?_⟩
  have H := logFunctional_logChord (ExpLaw.single expOne) hBM
  have δl := logDist_le_log hK hL hk rK rL
  have Dδ : deficit areaFun K L ≤ logDist K L := H.deficit_le hK hL
  have D0 : 0 ≤ deficit areaFun K L := H.deficit_nonneg hK hL
  have δ0 := hK.logDist_nonneg hL
  have key : ∀ θ, |logSupp L θ - logSupp K θ + (areaFun K - areaFun L)| ≤ 2 * logDist K L := H.abs_add_le hK hL
  set δ := logDist K L with hδ
  have hW := isBody_wulff_id (continuous_interp hK.continuous_logSupp hL.continuous_logSupp (1 / 2))
  have eD : deficit areaFun K L = areaFun (wulff id (interp (logSupp K) (logSupp L) (1 / 2))) - (areaFun K + areaFun L) / 2 := rfl
  set D := deficit areaFun K L with hD
  set W := wulff id (interp (logSupp K) (logSupp L) (1 / 2)) with hWd
  set c := areaFun K - areaFun L with hc
  obtain ⟨i, -, hi, -, -⟩ := exists_extreme hK.continuous_logSupp
  set m := logSupp K i with hm
  have l0 : 0 ≤ l := δ0.trans δl
  have LF : DirLip fun θ => logSupp K θ + -m := hK.dirLip_logSupp.add_const _
  have LG : DirLip fun θ => logSupp L θ + (c - m) := hL.dirLip_logSupp.add_const _
  set F : ℝ → ℝ := fun t => logSupp K (t : Dir) + -m with hF
  set G : ℝ → ℝ := fun t => logSupp L (t : Dir) + (c - m) with hG
  have F0 : ∀ t, F t ≤ 0 := fun t => by simp only [hF]; linarith [hi t]
  have F1 : ∀ t, Real.log k ≤ F t := fun t => by simp only [hF]; linarith [rK.log_le hK hk i t]
  have FG : ∀ t, |G t - F t| ≤ 2 * δ := fun t => by
    simp only [hF, hG]; convert key t using 2; ring
  have pF : PerLip F := LF
  have pG : PerLip G := LG
  have eF : ∀ t, k ≤ Real.exp (F t) := fun t => by rw [← Real.log_le_iff_le_exp hk]; exact F1 t
  have eF1 : ∀ t, Real.exp (F t) ≤ 1 := fun t => Real.exp_le_one_iff.2 (F0 t)
  have eG : ∀ t, k ^ 3 ≤ Real.exp (G t) := fun t => by
    rw [← Real.log_le_iff_le_exp (by positivity), Real.log_pow]; push_cast
    linarith [F1 t, (abs_le.1 (FG t)).1]
  -- the areas
  set A := Real.exp (-m) ^ 2 * (volume K).toReal with hA
  have aF : angForm (fun t => Real.exp (F t)) = A := hK.angForm_exp _
  have aG : angForm (fun t => Real.exp (G t)) = A := by
    have h1 : angForm (fun t => Real.exp (G t)) = _ := hL.angForm_exp (c - m)
    rw [h1, hA, volume_eq_exp hK, volume_eq_exp hL, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul, mul_left_comm, mul_left_comm (Real.exp _),
      ← Real.exp_add, ← Real.exp_add]
    congr 2; rw [hc]; push_cast; ring
  have Api : A ≤ Real.pi := by
    rw [← aF]
    have := pF.exp.angForm_le (M := 1) fun t => by rw [abs_of_pos (Real.exp_pos _)]; exact eF1 t
    linarith
  -- the midpoint
  have pM : PerLip fun t => (Real.exp (F t) + Real.exp (G t)) / 2 := by simpa [div_eq_inv_mul] using (pF.exp.add pG.exp).const_mul 2⁻¹
  have posM : ∀ t, 0 < (Real.exp (F t) + Real.exp (G t)) / 2 := fun t => by positivity
  set h0 : Dir → ℝ := fun θ => Real.log ((Real.exp (logSupp K θ + -m) + Real.exp (logSupp L θ + (c - m))) / 2) with hh0
  have pl : DirLip h0 := pM.log (m := k / 2) (by positivity) fun t => by
    have := eF t; have := Real.exp_pos (G t); linarith
  have aM : angForm (fun t => (Real.exp (F t) + Real.exp (G t)) / 2) ≤ A * Real.exp (δ ^ 2 + 2 * D) := by
    have h1 := angForm_exp_le pl
    have h2 : (fun t : ℝ => Real.exp (h0 (t : Dir))) = fun t => (Real.exp (F t) + Real.exp (G t)) / 2 := by
      funext t; simp only [hh0]; exact Real.exp_log (posM t)
    rw [h2] at h1
    refine h1.trans ?_
    have h3 : wulff id h0 ⊆ Real.exp (c / 2 - m + δ ^ 2 / 2) • W := by
      rw [hWd, ← wulff_id_add]
      refine wulff_mono fun θ => ?_
      obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
      have h4 : (Real.exp (F t) + Real.exp (G t)) / 2 = Real.exp ((F t + G t) / 2) * Real.cosh ((G t - F t) / 2) := by
        rw [Real.cosh_eq, mul_div_assoc', mul_add, ← Real.exp_add, ← Real.exp_add, add_comm]; congr 3 <;> ring
      have h5 : Real.cosh ((G t - F t) / 2) ≤ Real.exp (δ ^ 2 / 2) := by
        refine (Real.cosh_le_exp_half_sq _).trans (Real.exp_le_exp.2 ?_)
        have := abs_le.1 (FG t)
        have : ((G t - F t) / 2) ^ 2 ≤ δ ^ 2 := sq_le_sq' (by linarith [this.1]) (by linarith [this.2])
        linarith
      have h6 : (Real.exp (F t) + Real.exp (G t)) / 2 ≤ Real.exp ((F t + G t) / 2 + δ ^ 2 / 2) := by
        rw [h4, Real.exp_add]; exact mul_le_mul_of_nonneg_left h5 (Real.exp_pos _).le
      have h7 : h0 (t : Dir) ≤ (F t + G t) / 2 + δ ^ 2 / 2 := (Real.log_le_iff_le_exp (posM t)).2 h6
      refine h7.trans (le_of_eq ?_)
      simp only [hF, hG]; unfold interp; change _ = (1 - 1 / 2) * logSupp K (t : Dir) + 1 / 2 * logSupp L (t : Dir) + _; ring
    refine (ENNReal.toReal_mono (hW.exp_smul _).volume_ne_top (measure_mono h3)).trans (le_of_eq ?_)
    rw [toReal_volume_smul, hA, volume_eq_exp hK, volume_eq_exp hW, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul, mul_left_comm,
      mul_left_comm (Real.exp _), ← Real.exp_add, ← Real.exp_add, mul_assoc, ← Real.exp_add]
    congr 2; rw [eD, hc]; push_cast; ring
  -- the difference
  set v : ℝ → ℝ := fun t => (Real.exp (G t) - Real.exp (F t)) / 2 with hv
  have pv : PerLip v := by simpa [div_eq_inv_mul, hv] using (pG.exp.sub pF.exp).const_mul 2⁻¹
  have bv : ∀ t, |v t| ≤ δ * Real.exp (2 * l) := fun t => by
    have e : v t = Real.exp (F t) * (Real.exp (G t - F t) - 1) / 2 := by
      rw [mul_sub, ← Real.exp_add]; simp [hv]
    rw [e, abs_div, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (two_pos : (0 : ℝ) < 2)]
    have h1 := abs_exp_sub_one_le_mul (G t - F t)
    have h2 : |G t - F t| * Real.exp |G t - F t| ≤ 2 * δ * Real.exp (2 * l) :=
      mul_le_mul (FG t) (Real.exp_le_exp.2 ((FG t).trans (by linarith))) (Real.exp_pos _).le (by linarith)
    have h3 := mul_le_mul (eF1 t) (h1.trans h2) (abs_nonneg _) zero_le_one
    linarith
  set S0 := ∫ θ in (0 : ℝ)..Real.pi, v θ ^ 2 with hS0
  set S1 := ∫ θ in (0 : ℝ)..Real.pi, deriv v θ ^ 2 with hS1
  have s0 : S0 ≤ Real.pi * (δ ^ 2 * Real.exp (2 * l) ^ 2) := by
    have h2 : S0 ≤ ∫ _ in (0 : ℝ)..Real.pi, (δ * Real.exp (2 * l)) ^ 2 :=
      intervalIntegral.integral_mono_on hp.le ((pv.continuous.pow 2).intervalIntegrable _ _) intervalIntegrable_const
        fun θ _ => sq_le_sq' (by linarith [(abs_le.1 (bv θ)).1]) (abs_le.1 (bv θ)).2
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_pow] at h2
    exact h2
  have s1 : S1 ≤ S0 + Real.pi * (δ ^ 2 + 2 * D) * Real.exp b := by
    have h1 := pF.exp.angForm_parallelogram pG.exp
    rw [aF, aG] at h1
    have h2 : angForm v = S0 - S1 := pv.angForm_eq
    have h2' : angForm (fun θ => (Real.exp (G θ) - Real.exp (F θ)) / 2) = S0 - S1 := h2
    rw [h2'] at h1
    have h3 : Real.exp (δ ^ 2 + 2 * D) - 1 ≤ (δ ^ 2 + 2 * D) * Real.exp b := by
      have x0 : 0 ≤ δ ^ 2 + 2 * D := by positivity
      have := (le_abs_self _).trans (abs_exp_sub_one_le_mul (δ ^ 2 + 2 * D))
      rw [abs_of_nonneg x0] at this
      refine this.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) x0)
      have : δ ^ 2 ≤ l ^ 2 := pow_le_pow_left₀ δ0 δl 2
      rw [hb]; linarith
    have A0 : 0 ≤ A := by positivity
    have h4 : A * (Real.exp (δ ^ 2 + 2 * D) - 1) ≤ Real.pi * ((δ ^ 2 + 2 * D) * Real.exp b) :=
      mul_le_mul Api h3 (by linarith [Real.one_le_exp (show 0 ≤ δ ^ 2 + 2 * D by positivity)]) hp.le
    linarith
  -- pointwise
  have pt : ∀ᵐ θ : ℝ, k ^ 6 * deriv (fun t : ℝ => logSupp L (t : Dir) - logSupp K (t : Dir)) θ ^ 2 ≤
      8 * deriv v θ ^ 2 + 8 * k⁻¹ ^ 2 * v θ ^ 2 := by
    filter_upwards [PerLip.ae_diff hK.dirLip_logSupp, PerLip.ae_diff hL.dirLip_logSupp] with θ d1 d2
    have q1 := hK.abs_deriv_logSupp_le hk rK d1
    set p := deriv (fun t : ℝ => logSupp K (t : Dir)) θ with hp'
    set q := deriv (fun t : ℝ => logSupp L (t : Dir)) θ with hq'
    have e1 : deriv (fun t : ℝ => logSupp L (t : Dir) - logSupp K (t : Dir)) θ = q - p := (d2.hasDerivAt.sub d1.hasDerivAt).deriv
    have e2 : deriv v θ = _ := (((d2.hasDerivAt.add_const (c - m)).exp.sub (d1.hasDerivAt.add_const (-m)).exp).div_const 2).deriv
    have e3 : Real.exp (G θ) * (q - p) = 2 * deriv v θ - 2 * p * v θ := by rw [e2]; simp only [hv, hF, hG]; ring
    rw [e1]
    have h1 : k ^ 3 * |q - p| ≤ 2 * |deriv v θ| + 2 * (k⁻¹ * |v θ|) := by
      have h2 := mul_le_mul_of_nonneg_right (eG θ) (abs_nonneg (q - p))
      have h3 : Real.exp (G θ) * |q - p| = |2 * deriv v θ - 2 * p * v θ| := by rw [← e3, abs_mul, abs_of_pos (Real.exp_pos _)]
      have h4 := abs_sub (2 * deriv v θ) (2 * p * v θ)
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)] at h4
      have h5 := mul_le_mul_of_nonneg_right q1 (abs_nonneg (v θ))
      rw [h3] at h2
      linarith
    have h2 := pow_le_pow_left₀ (by positivity) h1 2
    have h3 : (2 * |deriv v θ| + 2 * (k⁻¹ * |v θ|)) ^ 2 ≤ 8 * |deriv v θ| ^ 2 + 8 * (k⁻¹ * |v θ|) ^ 2 := by
      nlinarith [sq_nonneg (|deriv v θ| - k⁻¹ * |v θ|)]
    rw [mul_pow, sq_abs] at h2
    rw [mul_pow, sq_abs, sq_abs] at h3
    calc _ = (k ^ 3) ^ 2 * (q - p) ^ 2 := by ring
      _ ≤ _ := h2.trans h3
      _ = _ := by ring
  have i2 : IntervalIntegrable (fun θ => v θ ^ 2) volume 0 Real.pi := (pv.continuous.pow 2).intervalIntegrable _ _
  have fin : k ^ 6 * shapeDist K L ^ 2 ≤ 8 * S1 + 8 * k⁻¹ ^ 2 * S0 := by
    rw [shapeDist_sq, slopeSq, hS0, hS1, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add ((pv.ii_deriv_sq _ _).const_mul _)
        (i2.const_mul _)]
    refine intervalIntegral.integral_mono_ae hp.le ((PerLip.ii_deriv_sq (dirLip_sub hK hL) _ _).const_mul _)
      (((pv.ii_deriv_sq _ _).const_mul _).add (i2.const_mul _)) pt
  have hh : shapeDist K L ^ 2 = k⁻¹ ^ 6 * (k ^ 6 * shapeDist K L ^ 2) := by field_simp
  rw [hh, mul_assoc]
  refine mul_le_mul_of_nonneg_left (fin.trans ?_) (by positivity)
  have t1 := mul_le_mul_of_nonneg_left s0 (show 0 ≤ 8 * (1 + k⁻¹ ^ 2) by positivity)
  have t2 : 0 ≤ Real.pi * D * ((1 + k⁻¹ ^ 2) * Real.exp (2 * l) ^ 2) := by positivity
  have t3 : 0 ≤ Real.pi * δ ^ 2 * Real.exp b := by positivity
  nlinarith

/-- The pointwise estimate for a symmetric perturbation of the logarithm. -/
lemma pair_form_ge {F x p q N : ℝ} (hF : F ≤ 0) (hx : |x| ≤ 2) (hN : 1 ≤ N) (hp : |p| ≤ N) :
    2 * (Real.exp F ^ 2 - (Real.exp F * p) ^ 2) - 8 * Real.exp 4 * N ^ 2 * (x ^ 2 + q ^ 2) ≤
      (Real.exp (F + x) ^ 2 - (Real.exp (F + x) * (p + q)) ^ 2) + (Real.exp (F - x) ^ 2 - (Real.exp (F - x) * (p - q)) ^ 2) := by
  set Q := Real.exp 4 with hQ
  have Q1 : 1 ≤ Q := Real.one_le_exp (by norm_num)
  set X := Real.exp (2 * x) with hX
  set Y := Real.exp (-(2 * x)) with hY
  have XY : X * Y = 1 := by rw [hX, hY, ← Real.exp_add]; simp
  have X0 : 0 < X := Real.exp_pos _
  have Y0 : 0 < Y := Real.exp_pos _
  have hx' := abs_le.1 hx
  have XQ : X ≤ Q := Real.exp_le_exp.2 (by linarith [hx'.2])
  have YQ : Y ≤ Q := Real.exp_le_exp.2 (by linarith [hx'.1])
  have eX : Real.exp (F + x) ^ 2 = Real.exp F ^ 2 * X := by
    rw [hX, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_add]; congr 1; push_cast; ring
  have eY : Real.exp (F - x) ^ 2 = Real.exp F ^ 2 * Y := by
    rw [hY, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_add]; congr 1; push_cast; ring
  -- the sum and the difference of the two exponentials
  have a1 : |X - 1| ≤ 2 * |x| * Q := by
    have h := abs_exp_sub_one_le_mul (2 * x)
    rw [abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)] at h
    exact h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (by positivity))
  have a2 : |Y - 1| ≤ 2 * |x| * Q := by
    have h := abs_exp_sub_one_le_mul (-(2 * x))
    rw [abs_neg, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)] at h
    exact h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (by positivity))
  have a3 : |X - Y| ≤ 4 * |x| * Q := by
    have := abs_sub (X - 1) (Y - 1)
    rw [show X - 1 - (Y - 1) = X - Y by ring] at this; linarith
  have a4 : 0 ≤ X + Y - 2 := by nlinarith [sq_nonneg (X - Y), sq_nonneg (X - 1), sq_nonneg (Y - 1)]
  have a5 : X + Y - 2 ≤ 4 * x ^ 2 * Q := by
    set z := Real.exp x with hz
    set w := Real.exp (-x) with hw
    have zw : z * w = 1 := by rw [hz, hw, ← Real.exp_add]; simp
    have ez : X = z ^ 2 := by rw [hX, hz, ← Real.exp_natCast_mul]; push_cast; rfl
    have ew : Y = w ^ 2 := by rw [hY, hw, ← Real.exp_natCast_mul]; congr 1; push_cast; ring
    have h1 : |z - w| ≤ 2 * |x| * Real.exp |x| := by
      have h1 := abs_exp_sub_one_le_mul x
      have h2 := abs_exp_sub_one_le_mul (-x)
      rw [abs_neg] at h2
      have := abs_sub (z - 1) (w - 1)
      rw [show z - 1 - (w - 1) = z - w by ring] at this; linarith
    have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    have h3 : Real.exp |x| ^ 2 ≤ Q := by
      rw [← Real.exp_natCast_mul]; exact Real.exp_le_exp.2 (by push_cast; linarith)
    rw [sq_abs, mul_pow, mul_pow, sq_abs] at h2
    have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 4 * x ^ 2 by positivity)
    rw [ez, ew]; nlinarith
  have e0 : 0 < Real.exp F ^ 2 := by positivity
  have e1 : Real.exp F ^ 2 ≤ 1 := pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.2 hF)
  have b1 : (X + Y - 2) * p ^ 2 ≤ 4 * x ^ 2 * Q * N ^ 2 := by
    have : p ^ 2 ≤ N ^ 2 := by rw [← sq_abs p]; exact pow_le_pow_left₀ (abs_nonneg _) hp 2
    exact mul_le_mul a5 this (sq_nonneg _) (by positivity)
  have b2 : (X + Y) * q ^ 2 ≤ 2 * Q * q ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have b3 : 2 * (X - Y) * (p * q) ≤ 4 * Q * N * (x ^ 2 + q ^ 2) := by
    have h1 : (X - Y) * (p * q) ≤ |X - Y| * (|p| * |q|) := by rw [← abs_mul, ← abs_mul]; exact le_abs_self _
    have h2 : |X - Y| * (|p| * |q|) ≤ 4 * |x| * Q * (N * |q|) :=
      mul_le_mul a3 (mul_le_mul_of_nonneg_right hp (abs_nonneg _)) (by positivity) (by positivity)
    have h3 : 2 * (|x| * |q|) ≤ x ^ 2 + q ^ 2 := by nlinarith [sq_nonneg (|x| - |q|), sq_abs x, sq_abs q]
    have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 4 * Q * N by positivity)
    nlinarith
  have b4 : 4 * x ^ 2 * Q * N ^ 2 + 2 * Q * q ^ 2 + 4 * Q * N * (x ^ 2 + q ^ 2) ≤ 8 * Q * N ^ 2 * (x ^ 2 + q ^ 2) := by
    have n1 : N ≤ N ^ 2 := by nlinarith
    have n2 := mul_le_mul_of_nonneg_left n1 (show 0 ≤ 4 * Q * (x ^ 2 + q ^ 2) by positivity)
    have n3 := mul_le_mul_of_nonneg_left (show 1 ≤ N ^ 2 by nlinarith) (show 0 ≤ 4 * Q * q ^ 2 by positivity)
    have n4 : 0 ≤ Q * q ^ 2 := by positivity
    linarith
  rw [mul_pow, mul_pow, mul_pow, eX, eY]
  have fin : Real.exp F ^ 2 * (2 * (1 - p ^ 2) - (X * (1 - (p + q) ^ 2) + Y * (1 - (p - q) ^ 2))) ≤ 8 * Q * N ^ 2 * (x ^ 2 + q ^ 2) := by
    have h : 2 * (1 - p ^ 2) - (X * (1 - (p + q) ^ 2) + Y * (1 - (p - q) ^ 2)) ≤ 8 * Q * N ^ 2 * (x ^ 2 + q ^ 2) := by nlinarith
    calc _ ≤ Real.exp F ^ 2 * (8 * Q * N ^ 2 * (x ^ 2 + q ^ 2)) := mul_le_mul_of_nonneg_left h e0.le
      _ ≤ 1 * (8 * Q * N ^ 2 * (x ^ 2 + q ^ 2)) := mul_le_mul_of_nonneg_right e1 (by positivity)
      _ = _ := one_mul _
  linarith

end InverseConstants
