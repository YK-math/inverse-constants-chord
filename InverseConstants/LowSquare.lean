/-
Copyright (c) 2026 YK-math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: YK-math
-/
module

public import InverseConstants.LowFull

/-!
# The second difference of the energy of the square for the lower end

The second difference of the energy of the square along the stretching flow is bounded above by the coefficient of the lower
end, up to errors which are small with the exponent and the time.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace InverseConstants

variable {e a b t H : ℝ}

lemma dirMeas_univ : dirMeas univ = ENNReal.ofReal Real.pi := by
  rw [dirMeas, Measure.restrict_apply_univ, Real.volume_Ioo]; congr 1; ring

instance : IsFiniteMeasure dirMeas := ⟨by rw [dirMeas_univ]; exact ENNReal.ofReal_lt_top⟩

/-- The mean of the ratio for a rectangle. -/
lemma integral_angRatio_zero (hH : 0 < H) : ∫ ω, Real.exp (-|angRatio H 0 ω|) ∂dirMeas = Real.pi * dMinus H := by
  have hp := Real.pi_pos
  set G : ℝ → ℝ := fun ω => Real.exp (-|angRatio H 0 ω|) with hG
  have mG : Measurable G := by have := measurable_angRatio H 0; simp only [hG]; fun_prop
  have bG : ∀ ω, ‖G ω‖ ≤ 1 := fun ω => by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact Real.exp_le_one_iff.2 (by linarith [abs_nonneg (angRatio H 0 ω)])
  have ev : ∀ ω, G (-ω) = G ω := fun ω => by simp only [hG, angRatio, Real.tan_neg, add_zero, abs_neg]
  have ii : ∀ x y, IntervalIntegrable G volume x y := fun x y => by
    refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun mG.aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    simpa using bG ω
  have h1 : ∫ ω, G ω ∂dirMeas = 2 * ∫ ω in Ioo 0 (Real.pi / 2), G ω := by
    have h2 : ∫ ω in (-(Real.pi / 2))..0, G ω = ∫ ω in (0 : ℝ)..(Real.pi / 2), G ω := by
      have := intervalIntegral.integral_comp_neg (a := -(Real.pi / 2)) (b := 0) G
      simp only [ev, neg_neg, neg_zero] at this
      exact this
    rw [dirMeas, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith),
      ← intervalIntegral.integral_add_adjacent_intervals (ii _ 0) (ii 0 _), h2, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith)]; ring
  have h3 : ∫ ω in Ioo 0 (Real.pi / 2), G ω = baseInt (Real.log H) := by
    rw [← range_angle, integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ (fun u _ => (hasDerivAt_angle u).hasDerivWithinAt)
      angle_injective.injOn, setIntegral_univ, baseInt]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    have h4 : angRatio H 0 (angle u) = Real.log H + u := by
      rw [angRatio, angle, Real.tan_arctan, add_zero, abs_of_pos (Real.exp_pos _), Real.log_div hH.ne' (Real.exp_pos _).ne', Real.log_exp]; ring
    simp only [hG]
    rw [h4, abs_neg, abs_of_pos (inv_pos.2 (two_cosh_pos u)), smul_eq_mul, inv_mul_eq_div]
  have h5 := dMinus_exp (Real.log H)
  rw [Real.exp_log hH] at h5
  rw [h1, h3, h5]; field_simp

lemma dMinus_le_one (hH : 0 < H) : dMinus H ≤ 1 := by
  have hp := Real.pi_pos
  have h1 : ∫ ω, Real.exp (-|angRatio H 0 ω|) ∂dirMeas ≤ Real.pi := by
    have h2 := norm_integral_le_of_norm_le_const (μ := dirMeas) (f := fun ω => Real.exp (-|angRatio H 0 ω|)) (C := 1) (ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact Real.exp_le_one_iff.2 (by linarith [abs_nonneg (angRatio H 0 ω)]))
    rw [Measure.real, dirMeas_univ, ENNReal.toReal_ofReal hp.le, one_mul] at h2
    exact (le_abs_self _).trans h2
  rw [integral_angRatio_zero hH] at h1
  exact le_of_mul_le_mul_left (by linarith) hp

/-- The exponential profile. -/
noncomputable def lowPsi (e v : ℝ) : ℝ := Real.exp (-((1 + e / 2) * |v|))

lemma continuous_lowPsi (e : ℝ) : Continuous (lowPsi e) := by unfold lowPsi; fun_prop

lemma lowPsi_nonneg (e v : ℝ) : 0 ≤ lowPsi e v := (Real.exp_pos _).le

lemma lowPsi_le_one (he : 0 < e) (v : ℝ) : lowPsi e v ≤ 1 :=
  Real.exp_le_one_iff.2 (by have := mul_nonneg (by linarith : 0 ≤ 1 + e / 2) (abs_nonneg v); linarith)

lemma lowPsi_ge (he : 0 < e) (v : ℝ) : Real.exp (-|v|) - e / 2 ≤ lowPsi e v := by
  have h0 := abs_nonneg v
  have h1 : lowPsi e v = Real.exp (-|v|) * Real.exp (-(e / 2 * |v|)) := by rw [lowPsi, ← Real.exp_add]; congr 1; ring
  have h2 := Real.add_one_le_exp (-(e / 2 * |v|))
  have h3 : Real.exp (-|v|) * |v| ≤ 1 := by
    have := Real.add_one_le_exp |v|
    have h4 : Real.exp (-|v|) * Real.exp |v| = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos (-|v|)]
  rw [h1]
  nlinarith [Real.exp_pos (-|v|), mul_le_mul_of_nonneg_left h2 (Real.exp_pos (-|v|)).le]

lemma integrable_lowPsi (he : 0 < e) (p k : ℝ) : Integrable (fun ω => lowPsi e (angRatio p k ω)) dirMeas :=
  Integrable.of_bound ((continuous_lowPsi e).measurable.comp (measurable_angRatio p k)).aestronglyMeasurable 1 (ae_of_all _ fun ω => by
    rw [Real.norm_of_nonneg (lowPsi_nonneg _ _)]; exact lowPsi_le_one he _)

/-- The rectangle is extremal. -/
lemma integral_lowPsi_ge (he : 0 < e) (ha : 0 < a) (hab : 1 + b ^ 2 ≤ a ^ 2) (hH : a ≤ H) :
    Real.pi * (dMinus H - e / 2) ≤ ∫ ω, lowPsi e (angRatio a b ω) ∂dirMeas := by
  have hH0 := ha.trans_le hH
  have h1 := lintegral_angRatio_le (Ψ := lowPsi e) (continuous_lowPsi e) (fun v => by rw [lowPsi, abs_neg]; rfl) (fun u hu v hv huv => by
      have hu' : (0 : ℝ) ≤ u := hu
      unfold lowPsi
      rw [abs_of_nonneg hu', abs_of_nonneg (hu'.trans huv)]
      exact Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left huv (by linarith)))) (lowPsi_nonneg e) ha hab hH
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_lowPsi he _ _) (ae_of_all _ fun _ => lowPsi_nonneg _ _),
    ← ofReal_integral_eq_lintegral_ofReal (integrable_lowPsi he _ _) (ae_of_all _ fun _ => lowPsi_nonneg _ _)] at h1
  have h2 := (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ => lowPsi_nonneg _ _)).1 h1
  refine le_trans ?_ h2
  have i1 : Integrable (fun ω => Real.exp (-|angRatio H 0 ω|)) dirMeas := by
    refine Integrable.of_bound (by have := measurable_angRatio H 0; fun_prop) 1 (ae_of_all _ fun ω => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact Real.exp_le_one_iff.2 (by linarith [abs_nonneg (angRatio H 0 ω)])
  have i2 : Integrable (fun _ : ℝ => e / 2) dirMeas := integrable_const _
  have h3 := integral_mono (i1.sub i2) (integrable_lowPsi he H 0) fun ω => lowPsi_ge he (angRatio H 0 ω)
  simp only [Pi.sub_apply] at h3
  rw [integral_sub i1 i2, integral_angRatio_zero hH0, integral_const, Measure.real, dirMeas_univ, ENNReal.toReal_ofReal Real.pi_pos.le,
    smul_eq_mul] at h3
  linarith

lemma integral_lowPsi_le (he : 0 < e) (p k : ℝ) : ∫ ω, lowPsi e (angRatio p k ω) ∂dirMeas ≤ Real.pi := by
  have h2 := norm_integral_le_of_norm_le_const (μ := dirMeas) (f := fun ω => lowPsi e (angRatio p k ω)) (C := 1) (ae_of_all _ fun ω => by
    rw [Real.norm_of_nonneg (lowPsi_nonneg _ _)]; exact lowPsi_le_one he _)
  rw [Measure.real, dirMeas_univ, ENNReal.toReal_ofReal Real.pi_pos.le, one_mul] at h2
  exact (le_abs_self _).trans h2

lemma lowProf_nonneg (he : 0 < e) {v : ℝ} (hv : 0 ≤ v) : 0 ≤ lowProf e v := by
  rw [lowProf_eq]
  refine mul_nonneg (Real.exp_pos _).le (sub_nonneg.2 ?_)
  have h1 : Real.exp (-v) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ e * (e + 1))]

lemma lowProf_le (he : 0 < e) (v : ℝ) : lowProf e v ≤ Real.exp (-(e / 2 * v)) * (1 / (e * (e + 1))) := by
  rw [lowProf_eq]
  refine mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (Real.exp_pos _).le

/-- The bounds of the factor in one direction. -/
lemma lowN_bounds (he : 0 < e) (he1 : e ≤ 1) (ha : 0 < a) (hab : 1 + b ^ 2 ≤ a ^ 2) :
    ∀ᵐ ω ∂dirMeas, 1 ≤ lowN e a b ω ∧ lowN e a b ω * Real.exp (-(e / 2 * |angRatio a b ω|)) ≤ 2 * (a + |b| + 1) := by
  refine ae_restrict_of_ae ?_
  filter_upwards [ae_dir_ne (P := 1) (Q := 0) (by norm_num), ae_dir_ne (P := b) (Q := 1) (by positivity)] with ω h1 h2
  have h1' : 0 < |Real.cos ω| := abs_pos.2 (by simpa using h1)
  have h2' : 0 < |Real.sin ω + b * Real.cos ω| := abs_pos.2 fun h => h2 (by linarith)
  have hP : 0 < lowP a b ω := div_pos h2' ha
  have hsc := Real.sin_sq_add_cos_sq ω
  have hP1 : lowP a b ω ≤ 1 := by
    rw [lowP, div_le_one ha]
    refine abs_le_of_sq_le_sq ?_ ha.le
    nlinarith [sq_nonneg (Real.cos ω - b * Real.sin ω)]
  have hQ1 := Real.abs_cos_le_one ω
  have e4 : angRatio a b ω = Real.log (|Real.cos ω| / lowP a b ω) := by
    have hc : Real.cos ω ≠ 0 := abs_pos.1 h1'
    rw [angRatio, lowP, Real.tan_eq_sin_div_cos, show Real.sin ω / Real.cos ω + b = (Real.sin ω + b * Real.cos ω) / Real.cos ω by field_simp, abs_div]
    congr 1; field_simp
  have hL : 1 ≤ (a + |b| + 1) * max (lowP a b ω) |Real.cos ω| := by
    have k1 : |Real.sin ω| ≤ a * lowP a b ω + |b| * |Real.cos ω| := by
      have : a * lowP a b ω = |Real.sin ω + b * Real.cos ω| := by rw [lowP]; field_simp
      rw [this, ← abs_mul]
      have := abs_sub_abs_le_abs_sub (Real.sin ω) (-(b * Real.cos ω))
      rw [abs_neg, sub_neg_eq_add] at this; linarith
    have k2 : 1 ≤ |Real.sin ω| + |Real.cos ω| := by
      nlinarith [sq_abs (Real.sin ω), sq_abs (Real.cos ω), abs_nonneg (Real.sin ω), abs_nonneg (Real.cos ω), Real.abs_sin_le_one ω]
    have k3 := le_max_left (lowP a b ω) |Real.cos ω|
    have k4 := le_max_right (lowP a b ω) |Real.cos ω|
    nlinarith [mul_le_mul_of_nonneg_left k3 ha.le, mul_le_mul_of_nonneg_left k4 (abs_nonneg b)]
  set P := lowP a b ω
  set Q := |Real.cos ω|
  constructor
  · refine Real.one_le_rpow ?_ (by linarith)
    rw [le_div_iff₀ (by positivity)]; nlinarith
  · have key : ∀ P Q : ℝ, 0 < P → P ≤ Q → (4 / (P * Q)) ^ (e / 2) * Real.exp (-(e / 2 * |Real.log (Q / P)|)) = (2 / Q) ^ e := fun P Q hP hPQ => by
      have hQ := hP.trans_le hPQ
      rw [abs_of_nonneg (Real.log_nonneg (by rw [le_div_iff₀ hP]; linarith))]
      have h2 : Real.exp (-(e / 2 * Real.log (Q / P))) = (P / Q) ^ (e / 2) := by
        rw [Real.rpow_def_of_pos (div_pos hP hQ), show P / Q = (Q / P)⁻¹ by rw [inv_div], Real.log_inv]; congr 1; ring
      rw [h2, ← Real.mul_rpow (by positivity) (by positivity), show 4 / (P * Q) * (P / Q) = (2 / Q) ^ (2 : ℝ) by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; push_cast; field_simp; norm_num,
        ← Real.rpow_mul (by positivity)]
      congr 1; ring
    have fin : ∀ X : ℝ, 0 < X → X ≤ 1 → 1 ≤ (a + |b| + 1) * X → (2 / X) ^ e ≤ 2 * (a + |b| + 1) := fun X hX hX1 h => by
      have k1 : 1 ≤ 2 / X := by rw [le_div_iff₀ hX]; linarith
      refine (Real.rpow_le_rpow_of_exponent_le k1 he1).trans ?_
      rw [Real.rpow_one, div_le_iff₀ hX]; linarith
    rw [e4, lowN]
    rcases le_total P Q with h | h
    · rw [max_eq_right h] at hL
      rw [key P Q hP h]; exact fin Q h1' hQ1 hL
    · rw [max_eq_left h] at hL
      have := key Q P h1' h
      rw [mul_comm Q P, show P / Q = (Q / P)⁻¹ by rw [inv_div], Real.log_inv, abs_neg] at this
      rw [this]; exact fin P hP hP1 hL

lemma measurable_lowN (e a b : ℝ) : Measurable (lowN e a b) := by unfold lowN lowP; fun_prop

/-- The density in one direction is bounded. -/
lemma lowDen_bound (he : 0 < e) (he1 : e ≤ 1) (ha : 0 < a) (hab : 1 + b ^ 2 ≤ a ^ 2) (t : ℝ) :
    Integrable (fun ω => 8 * lowN e a b ω * lowProf e |angRatio a b ω + 2 * t|) dirMeas := by
  have mr := measurable_angRatio a b
  have mN := measurable_lowN e a b
  refine Integrable.of_bound (by unfold lowProf; fun_prop) (8 * (2 * (a + |b| + 1)) * Real.exp (e * |t|) * (1 / (e * (e + 1)))) ?_
  filter_upwards [lowN_bounds he he1 ha hab] with ω h
  set N := lowN e a b ω
  set v := angRatio a b ω
  have hN : 0 < N := by linarith [h.1]
  have hp := lowProf_nonneg he (abs_nonneg (v + 2 * t))
  rw [Real.norm_of_nonneg (by positivity)]
  have h1 := lowProf_le he |v + 2 * t|
  have h2 : Real.exp (-(e / 2 * |v + 2 * t|)) ≤ Real.exp (e * |t|) * Real.exp (-(e / 2 * |v|)) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h3 := abs_sub_abs_le_abs_sub v (-(2 * t))
    rw [abs_neg, sub_neg_eq_add, abs_mul, abs_two] at h3
    nlinarith
  have hc : 0 < 1 / (e * (e + 1)) := by positivity
  calc 8 * N * lowProf e |v + 2 * t| ≤ 8 * N * (Real.exp (e * |t|) * Real.exp (-(e / 2 * |v|)) * (1 / (e * (e + 1)))) := by
        refine mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_right h2 hc.le)) (by positivity)
    _ = 8 * (N * Real.exp (-(e / 2 * |v|))) * Real.exp (e * |t|) * (1 / (e * (e + 1))) := by ring
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le) hc.le
      exact mul_le_mul_of_nonneg_left h.2 (by norm_num)

/-- The energy of the square as a real integral. -/
lemma lowEn_real (he : 0 < e) (he1 : e ≤ 1) (ha : 0 < a) (hab : 1 + b ^ 2 ≤ a ^ 2) (t : ℝ) :
    lowEn e a b t ≠ ∞ ∧ (lowEn e a b t).toReal = 1 / a * ∫ ω, 8 * lowN e a b ω * lowProf e |angRatio a b ω + 2 * t| ∂dirMeas := by
  have i := lowDen_bound he he1 ha hab t
  have nn : 0 ≤ᵐ[dirMeas] fun ω => 8 * lowN e a b ω * lowProf e |angRatio a b ω + 2 * t| := by
    filter_upwards [lowN_bounds he he1 ha hab] with ω h
    have := lowProf_nonneg he (abs_nonneg (angRatio a b ω + 2 * t))
    have : 0 ≤ lowN e a b ω := by linarith [h.1]
    show (0 : ℝ) ≤ _
    positivity
  rw [lowEn_eq he ha b t, ← ofReal_integral_eq_lintegral_ofReal i nn, ← ENNReal.ofReal_mul (by positivity)]
  exact ⟨ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (mul_nonneg (by positivity) (integral_nonneg_of_ae nn))⟩

/-- **The second difference of the energy of the square.** -/
theorem lowEn_second (he : 0 < e) (he1 : e ≤ 1) (ha : 0 < a) (hab : 1 + b ^ 2 ≤ a ^ 2) (hH : a ≤ H) (ht0 : 0 ≤ t) (ht : t ≤ 1 / 8) :
    (lowEn e a b t).toReal + (lowEn e a b (-t)).toReal - 2 * (lowEn e a b 0).toReal ≤
      8 * Real.pi / a * t ^ 2 * (-(2 * dMinus H) + 4 * e + 6 * t + 4 * (a + |b| + 1) * e) := by
  have hpi := Real.pi_pos
  have i1 := lowDen_bound he he1 ha hab t
  have i2 := lowDen_bound he he1 ha hab (-t)
  have i3 := lowDen_bound he he1 ha hab 0
  rw [(lowEn_real he he1 ha hab t).2, (lowEn_real he he1 ha hab (-t)).2, (lowEn_real he he1 ha hab 0).2]
  set K := 2 * (a + |b| + 1) with hK
  have hK0 : 0 < K := by positivity
  set c := (2 + e) * Real.exp (-((1 + e / 2) * (2 * t))) with hc
  set I := ∫ ω, lowPsi e (angRatio a b ω) ∂dirMeas with hI
  have i4 := integrable_lowPsi he a b
  have i5 : Integrable (fun _ : ℝ => 8 * t ^ 2 / (e + 1) * (e * Real.exp (e / 2 * (2 * t)) * K)) dirMeas := integrable_const _
  have h1 := integral_mono_ae (((i1.add i2).sub (i3.const_mul 2)).add (i4.const_mul (8 * t ^ 2 / (e + 1) * c))) i5 (by
    filter_upwards [lowN_bounds he he1 ha hab] with ω h
    simp only [Pi.add_apply, Pi.sub_apply]
    set N := lowN e a b ω
    set v := angRatio a b ω
    have h2 := lowProf_second (e := e) (δ := 2 * t) (v := v) he (by linarith)
    rw [mul_zero, add_zero, show v + 2 * -t = v - 2 * t by ring]
    have hN : 0 ≤ N := by linarith [h.1]
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 8 * N)
    have h4 : Real.exp (-((1 + e / 2) * (|v| + 2 * t))) = Real.exp (-((1 + e / 2) * (2 * t))) * lowPsi e v := by
      rw [lowPsi, ← Real.exp_add]; congr 1; ring
    rw [h4] at h3
    have hX : 0 ≤ c * lowPsi e v := mul_nonneg (by positivity) (lowPsi_nonneg _ _)
    have h5 : c * lowPsi e v ≤ N * (c * lowPsi e v) := le_mul_of_one_le_left hX h.1
    have h6 : e * Real.exp (e / 2 * (2 * t)) * (N * Real.exp (-(e / 2 * |v|))) ≤ e * Real.exp (e / 2 * (2 * t)) * K :=
      mul_le_mul_of_nonneg_left h.2 (by positivity)
    have hT : 0 ≤ 8 * t ^ 2 / (e + 1) := by positivity
    have h7 := mul_le_mul_of_nonneg_left h5 hT
    have h8 := mul_le_mul_of_nonneg_left h6 hT
    have h9 : 8 * N * ((e * (Real.exp (e / 2 * (2 * t)) * Real.exp (-(e / 2 * |v|))) - (2 + e) * (Real.exp (-((1 + e / 2) * (2 * t))) * lowPsi e v)) / (4 * (e + 1)) * (2 * t) ^ 2) =
        8 * t ^ 2 / (e + 1) * (e * Real.exp (e / 2 * (2 * t)) * (N * Real.exp (-(e / 2 * |v|)))) - 8 * t ^ 2 / (e + 1) * (N * (c * lowPsi e v)) := by
      rw [hc]; field_simp; ring
    rw [h9] at h3
    linarith)
  simp only [Pi.add_apply, Pi.sub_apply] at h1
  have i12 := i1.add i2
  have i123 := i12.sub (i3.const_mul 2)
  have s1 := integral_add i123 (i4.const_mul (8 * t ^ 2 / (e + 1) * c))
  have s2 := integral_sub i12 (i3.const_mul 2)
  have s3 := integral_add i1 i2
  simp only [Pi.add_apply, Pi.sub_apply] at s1 s2 s3
  rw [s1, s2, s3, integral_const_mul, integral_const_mul, integral_const, Measure.real, dirMeas_univ, ENNReal.toReal_ofReal hpi.le, smul_eq_mul] at h1
  have hI1 := integral_lowPsi_ge he ha hab hH
  have hI2 := integral_lowPsi_le he a b
  have hI0 : 0 ≤ I := integral_nonneg fun _ => lowPsi_nonneg _ _
  rw [← hI] at h1 hI1 hI2
  -- the constants
  have c1 : (2 * (1 - e - 3 * t)) * (e + 1) ≤ c := by
    have := Real.add_one_le_exp (-((1 + e / 2) * (2 * t)))
    rw [hc]
    nlinarith [mul_le_mul_of_nonneg_left this (by linarith : 0 ≤ 2 + e), mul_nonneg he.le ht0, sq_nonneg e]
  have c2 : e * Real.exp (e / 2 * (2 * t)) * K ≤ 2 * K * e := by
    have : Real.exp (e / 2 * (2 * t)) ≤ 2 := by
      have k0 : e / 2 * (2 * t) ≤ 1 / 8 := by nlinarith
      have k1 := Real.exp_bound_div_one_sub_of_interval (x := e / 2 * (2 * t)) (by positivity) (by linarith)
      exact k1.trans (by rw [div_le_iff₀ (by linarith)]; linarith)
    nlinarith [mul_pos he hK0]
  have c3 : 8 * t ^ 2 / (e + 1) * (e * Real.exp (e / 2 * (2 * t)) * K) ≤ 8 * t ^ 2 * (2 * K * e) := by
    refine mul_le_mul (div_le_self (by positivity) (by linarith)) c2 (by positivity) (by positivity)
  have c4 : 8 * t ^ 2 * (2 * (1 - e - 3 * t)) * I ≤ 8 * t ^ 2 / (e + 1) * c * I := by
    refine mul_le_mul_of_nonneg_right ?_ hI0
    rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left c1 (by positivity : 0 ≤ 8 * t ^ 2)]
  have c5 : 2 * Real.pi * (dMinus H - e / 2 - (e + 3 * t)) ≤ 2 * (1 - e - 3 * t) * I := by
    nlinarith [mul_le_mul_of_nonneg_left hI2 (by linarith : 0 ≤ e + 3 * t)]
  have c6 := mul_le_mul_of_nonneg_left c5 (by positivity : 0 ≤ 8 * t ^ 2)
  set S1 := ∫ ω, 8 * lowN e a b ω * lowProf e |angRatio a b ω + 2 * t| ∂dirMeas
  set S2 := ∫ ω, 8 * lowN e a b ω * lowProf e |angRatio a b ω + 2 * -t| ∂dirMeas
  set S3 := ∫ ω, 8 * lowN e a b ω * lowProf e |angRatio a b ω + 2 * 0| ∂dirMeas
  have fin : S1 + S2 - 2 * S3 ≤ 8 * Real.pi * t ^ 2 * (-(2 * dMinus H) + 3 * e + 6 * t + 2 * K * e) := by
    have c3' := mul_le_mul_of_nonneg_left c3 hpi.le
    nlinarith
  have fin2 := mul_le_mul_of_nonneg_left fin (by positivity : 0 ≤ 1 / a)
  have fin3 : 0 ≤ 8 * Real.pi / a * t ^ 2 * e := by positivity
  calc 1 / a * S1 + 1 / a * S2 - 2 * (1 / a * S3) = 1 / a * (S1 + S2 - 2 * S3) := by ring
    _ ≤ _ := fin2
    _ = 8 * Real.pi / a * t ^ 2 * (-(2 * dMinus H) + 3 * e + 6 * t + 2 * K * e) := by ring
    _ ≤ _ := by rw [hK]; nlinarith

end InverseConstants
