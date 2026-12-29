/-
Copyright (c) 2026 YK-math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: YK-math
-/
module

public import InverseConstants.SquareLog

@[expose] public section

/-!
# The logarithmic energy of the square for a Euclidean norm

The logarithm of a Euclidean norm is the average of the logarithms of linear forms over all directions.  With the energy
of the square for a linear form, the second difference of the energy along the stretching flow becomes an integral of
one even decreasing function, and the rectangles are extremal.
-/

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace InverseConstants

lemma ae_dir_ne {P Q : ℝ} (h : 0 < P ^ 2 + Q ^ 2) : ∀ᵐ ω : ℝ, P * Real.cos ω + Q * Real.sin ω ≠ 0 := by
  set z : ℂ := ⟨P, Q⟩ with hz
  have e1 : ‖z‖ * Real.cos z.arg = P := Complex.norm_mul_cos_arg z
  have e2 : ‖z‖ * Real.sin z.arg = Q := Complex.norm_mul_sin_arg z
  have hR : ‖z‖ ≠ 0 := fun h0 => by rw [h0] at e1 e2; rw [← e1, ← e2] at h; norm_num at h
  have hc : (range fun k : ℤ => z.arg + (2 * (k : ℝ) + 1) * Real.pi / 2).Countable := countable_range _
  filter_upwards [hc.ae_notMem volume] with ω hω h0
  have : ‖z‖ * Real.cos (ω - z.arg) = 0 := by rw [Real.cos_sub, ← h0, ← e1, ← e2]; ring
  obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.1 ((mul_eq_zero.1 this).resolve_left hR)
  exact hω ⟨k, by simp only; linarith⟩

/-- The average of the logarithm of a linear form over the directions. -/
theorem lintegral_dir {P Q M : ℝ} (h : 0 < P ^ 2 + Q ^ 2) (hM : Real.log (P ^ 2 + Q ^ 2) / 2 ≤ M) :
    ∫⁻ ω, ENNReal.ofReal (M - Real.log (P * Real.cos ω + Q * Real.sin ω)) ∂dirMeas =
      ENNReal.ofReal (Real.pi * (M - Real.log (P ^ 2 + Q ^ 2) / 2 + Real.log 2)) := by
  have hpi := Real.pi_pos
  set z : ℂ := ⟨P, Q⟩ with hz
  have e1 : ‖z‖ * Real.cos z.arg = P := Complex.norm_mul_cos_arg z
  have e2 : ‖z‖ * Real.sin z.arg = Q := Complex.norm_mul_sin_arg z
  have hR0 : ‖z‖ ≠ 0 := fun h0 => by rw [h0] at e1 e2; rw [← e1, ← e2] at h; norm_num at h
  have hR : 0 < ‖z‖ := lt_of_le_of_ne (norm_nonneg _) hR0.symm
  have eR : P ^ 2 + Q ^ 2 = ‖z‖ ^ 2 := by
    rw [← e1, ← e2]; linear_combination ‖z‖ ^ 2 * Real.sin_sq_add_cos_sq z.arg
  have lR : Real.log (P ^ 2 + Q ^ 2) / 2 = Real.log ‖z‖ := by rw [eR, Real.log_pow]; push_cast; ring
  rw [lR] at hM ⊢
  set c := Real.pi / 2 - z.arg with hc
  have form : ∀ ω, P * Real.cos ω + Q * Real.sin ω = ‖z‖ * Real.sin (ω + c) := fun ω => by
    rw [hc, show ω + (Real.pi / 2 - z.arg) = (ω - z.arg) + Real.pi / 2 by ring, Real.sin_add_pi_div_two, Real.cos_sub, ← e1, ← e2]
    ring
  have ii : IntervalIntegrable (fun ω => Real.log (Real.sin (ω + c))) volume (-(Real.pi / 2)) (Real.pi / 2) := by
    have := (intervalIntegrable_log_sin (a := -(Real.pi / 2) + c) (b := Real.pi / 2 + c)).comp_add_right c
    simpa only [add_sub_cancel_right, Function.comp_def] using this
  have iv : ∫ ω in (-(Real.pi / 2))..(Real.pi / 2), Real.log (Real.sin (ω + c)) = -Real.log 2 * Real.pi := by
    rw [intervalIntegral.integral_comp_add_right (fun ω => Real.log (Real.sin ω)) c, ← integral_log_sin_zero_pi]
    have hp : Function.Periodic (fun ω => Real.log (Real.sin ω)) Real.pi := fun ω => by
      simp only [Real.sin_add_pi, Real.log_neg_eq_log]
    have := hp.intervalIntegral_add_eq (-(Real.pi / 2) + c) 0
    rwa [show -(Real.pi / 2) + c + Real.pi = Real.pi / 2 + c by ring, zero_add] at this
  have hle : -(Real.pi / 2) ≤ Real.pi / 2 := by linarith
  have ci : IntervalIntegrable (fun _ : ℝ => M - Real.log ‖z‖) volume (-(Real.pi / 2)) (Real.pi / 2) := intervalIntegrable_const
  have i2 : IntegrableOn (fun ω => M - Real.log ‖z‖ - Real.log (Real.sin (ω + c))) (Ioo (-(Real.pi / 2)) (Real.pi / 2)) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hle).1 (ci.sub ii)).mono_set Ioo_subset_Ioc_self
  have e : ∫ ω, (M - Real.log ‖z‖ - Real.log (Real.sin (ω + c))) ∂dirMeas = Real.pi * (M - Real.log ‖z‖ + Real.log 2) := by
    rw [dirMeas, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hle, intervalIntegral.integral_sub ci ii, iv,
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [← e, ofReal_integral_eq_lintegral_ofReal (μ := dirMeas) i2]
  · refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae (ae_dir_ne h)] with ω hω
    rw [form] at hω ⊢
    rw [Real.log_mul hR0 (right_ne_zero_of_mul hω)]
    congr 1; ring
  · refine Eventually.of_forall fun ω => ?_
    have : Real.log (Real.sin (ω + c)) ≤ 0 := by
      rw [← Real.log_abs]; exact Real.log_nonpos (abs_nonneg _) (Real.abs_sin_le_one _)
    simp only [Pi.zero_apply]; linarith

/-- The square of the Euclidean norm with a triangular matrix. -/
def qf (a b c : ℝ) (v : Plane) : ℝ := (a * v 0 + b * v 1) ^ 2 + (c * v 1) ^ 2

lemma continuous_qf (a b c : ℝ) : Continuous (qf a b c) := by unfold qf; fun_prop

lemma qf_pos {a b c : ℝ} (ha : a ≠ 0) (hc : c ≠ 0) {v : Plane} (hv : v ≠ 0) : 0 < qf a b c v := by
  unfold qf
  rcases eq_or_ne (v 1) 0 with h | h
  · have h0 : v 0 ≠ 0 := fun h0 => hv (by ext i; fin_cases i <;> simpa)
    rw [h]; have : 0 < (a * v 0) ^ 2 := by positivity
    simpa using this
  · have : 0 < (c * v 1) ^ 2 := by positivity
    positivity

/-- The energy of the square for the logarithm of the norm. -/
noncomputable def sqEnergy (a b c M : ℝ) : ℝ≥0∞ :=
  ∫⁻ x in unitSq, ∫⁻ y in unitSq, ENNReal.ofReal (Real.pi * (M - Real.log (qf a b c (x - y)) / 2 + Real.log 2))

lemma log_le_of_abs {x M : ℝ} (hM : 0 ≤ M) (h : |x| ≤ Real.exp M) : Real.log x ≤ M := by
  rcases eq_or_ne x 0 with rfl | hx
  · simpa using hM
  · rw [← Real.log_abs, ← Real.log_exp M]; exact Real.log_le_log (abs_pos.2 hx) h

lemma form_abs_le {a b c s t : ℝ} (ha : 0 < a) (hc : 0 < c) (hs : |s| ≤ 2) (ht : |t| ≤ 2) :
    |a * s + b * t| + |c * t| ≤ 2 * (a + |b| + c) := by
  have h1 : |a * s| ≤ a * 2 := by rw [abs_mul, abs_of_pos ha]; gcongr
  have h2 : |b * t| ≤ |b| * 2 := by rw [abs_mul]; gcongr
  have h3 : |c * t| ≤ c * 2 := by rw [abs_mul, abs_of_pos hc]; gcongr
  linarith [abs_add_le (a * s) (b * t)]

/-- **The energy of the square for a norm is the average of the energies of the linear forms.** -/
theorem sqEnergy_eq {a b c M : ℝ} (ha : 0 < a) (hc : 0 < c) (hM0 : 0 ≤ M) (hM : 2 * (a + |b| + c) ≤ Real.exp M) :
    sqEnergy a b c M =
      ∫⁻ ω, ENNReal.ofReal (16 * M - formEnergy (a * Real.cos ω) (b * Real.cos ω + c * Real.sin ω)) ∂dirMeas ∧
    ∀ᵐ ω ∂dirMeas, a * Real.cos ω ≠ 0 ∧ b * Real.cos ω + c * Real.sin ω ≠ 0 ∧
      formEnergy (a * Real.cos ω) (b * Real.cos ω + c * Real.sin ω) ≤ 16 * M := by
  have dir_le : ∀ P Q ω : ℝ, |P * Real.cos ω + Q * Real.sin ω| ≤ |P| + |Q| := fun P Q ω => by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)) (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _))
  have form : ∀ s t ω : ℝ, a * Real.cos ω * s + (b * Real.cos ω + c * Real.sin ω) * t =
      (a * s + b * t) * Real.cos ω + c * t * Real.sin ω := fun s t ω => by ring
  have hbd : ∀ ω : ℝ, ∀ s ∈ Icc (-2 : ℝ) 2, ∀ t ∈ Icc (-2 : ℝ) 2,
      Real.log (a * Real.cos ω * s + (b * Real.cos ω + c * Real.sin ω) * t) ≤ M := fun ω s hs t ht => by
    rw [form]
    exact log_le_of_abs hM0 ((dir_le _ _ _).trans ((form_abs_le ha hc (abs_le.2 hs) (abs_le.2 ht)).trans hM))
  have hae : ∀ᵐ ω ∂dirMeas, a * Real.cos ω ≠ 0 ∧ b * Real.cos ω + c * Real.sin ω ≠ 0 := by
    filter_upwards [ae_restrict_of_ae (ae_dir_ne (P := b) (Q := c) (by positivity)), ae_restrict_mem measurableSet_Ioo] with ω h1 h2
    exact ⟨mul_ne_zero ha.ne' (Real.cos_pos_of_mem_Ioo h2).ne', h1⟩
  refine ⟨?_, by filter_upwards [hae] with ω h using ⟨h.1, h.2, (lintegral_form h.1 h.2 (hbd ω)).2⟩⟩
  have hsub : ∀ x ∈ unitSq, ∀ y ∈ unitSq, |x 0 - y 0| ≤ 2 ∧ |x 1 - y 1| ≤ 2 := fun x hx y hy =>
    ⟨by linarith [abs_sub (x 0) (y 0), hx.1, hy.1], by linarith [abs_sub (x 1) (y 1), hx.2, hy.2]⟩
  have s1 : sqEnergy a b c M = ∫⁻ x in unitSq, ∫⁻ y in unitSq, ∫⁻ ω, ENNReal.ofReal
      (M - Real.log (a * Real.cos ω * (x 0 - y 0) + (b * Real.cos ω + c * Real.sin ω) * (x 1 - y 1))) ∂dirMeas := by
    refine setLIntegral_congr_fun isClosed_unitSq.measurableSet fun x hx => ?_
    refine setLIntegral_congr_fun_ae isClosed_unitSq.measurableSet ?_
    filter_upwards [(countable_singleton x).ae_notMem volume] with y hy hys
    have hv : x - y ≠ 0 := sub_ne_zero.2 fun h => hy h.symm
    have hq := qf_pos (b := b) ha.ne' hc.ne' hv
    have hb := form_abs_le (b := b) ha hc (hsub x hx y hys).1 (hsub x hx y hys).2
    simp only [form]
    symm
    refine lintegral_dir (P := a * (x 0 - y 0) + b * (x 1 - y 1)) (Q := c * (x 1 - y 1)) (M := M) hq ?_
    have l := Real.log_le_log hq (show qf a b c (x - y) ≤ Real.exp M ^ 2 from by
      have := hb.trans hM
      calc qf a b c (x - y) = |a * (x 0 - y 0) + b * (x 1 - y 1)| ^ 2 + |c * (x 1 - y 1)| ^ 2 := by rw [sq_abs, sq_abs]; rfl
        _ ≤ (|a * (x 0 - y 0) + b * (x 1 - y 1)| + |c * (x 1 - y 1)|) ^ 2 := by
            nlinarith [mul_nonneg (abs_nonneg (a * (x 0 - y 0) + b * (x 1 - y 1))) (abs_nonneg (c * (x 1 - y 1)))]
        _ ≤ _ := by gcongr)
    rw [Real.log_pow, Real.log_exp] at l
    push_cast at l
    have l' : Real.log ((a * (x 0 - y 0) + b * (x 1 - y 1)) ^ 2 + (c * (x 1 - y 1)) ^ 2) ≤ 2 * M := l
    linarith
  have : SFinite dirMeas := by unfold dirMeas; infer_instance
  have ml := Real.measurable_log
  rw [s1, show (∫⁻ x in unitSq, ∫⁻ y in unitSq, ∫⁻ ω, ENNReal.ofReal
      (M - Real.log (a * Real.cos ω * (x 0 - y 0) + (b * Real.cos ω + c * Real.sin ω) * (x 1 - y 1))) ∂dirMeas) =
      ∫⁻ x in unitSq, ∫⁻ ω, (∫⁻ y in unitSq, ENNReal.ofReal
      (M - Real.log (a * Real.cos ω * (x 0 - y 0) + (b * Real.cos ω + c * Real.sin ω) * (x 1 - y 1)))) ∂dirMeas from
      lintegral_congr fun x => lintegral_lintegral_swap (by unfold Function.uncurry; exact Measurable.aemeasurable (by fun_prop)),
    lintegral_lintegral_swap (Measurable.aemeasurable (Measurable.lintegral_prod_right' (f := fun p : (Plane × ℝ) × Plane =>
      ENNReal.ofReal (M - Real.log (a * Real.cos p.1.2 * (p.1.1 0 - p.2 0) + (b * Real.cos p.1.2 + c * Real.sin p.1.2) * (p.1.1 1 - p.2 1))))
      (by fun_prop)))]
  refine lintegral_congr_ae ?_
  filter_upwards [hae] with ω h
  exact (lintegral_form h.1 h.2 (hbd ω)).1

/-- **The second difference of the energy along the stretching flow.** -/
theorem sqEnergy_diff {a b c M t : ℝ} (ha : 0 < a) (hc : 0 < c) (ht : 0 ≤ t) (hM0 : 0 ≤ M)
    (hM : 2 * (a + |b| + c) * Real.exp t ≤ Real.exp M) :
    sqEnergy (a * Real.exp t) (b * Real.exp (-t)) (c * Real.exp (-t)) M +
      sqEnergy (a * Real.exp (-t)) (b * Real.exp t) (c * Real.exp t) M +
      16 * ∫⁻ ω, ENNReal.ofReal (gdiff (2 * t) (angRatio (a / c) (b / c) ω)) ∂dirMeas = 2 * sqEnergy a b c M := by
  have hE := Real.exp_pos t
  have hE' := Real.exp_pos (-t)
  have h1 : (1 : ℝ) ≤ Real.exp t := Real.one_le_exp ht
  have h2 : Real.exp (-t) ≤ Real.exp t := Real.exp_le_exp.2 (by linarith)
  have hb := abs_nonneg b
  obtain ⟨p1, q1⟩ := sqEnergy_eq (a := a * Real.exp t) (b := b * Real.exp (-t)) (c := c * Real.exp (-t)) (M := M) (by positivity)
    (by positivity) hM0 (by rw [abs_mul, abs_of_pos hE']; refine le_trans ?_ hM; nlinarith [mul_le_mul_of_nonneg_left h2 hb, mul_le_mul_of_nonneg_left h2 hc.le])
  obtain ⟨p2, q2⟩ := sqEnergy_eq (a := a * Real.exp (-t)) (b := b * Real.exp t) (c := c * Real.exp t) (M := M) (by positivity)
    (by positivity) hM0 (by rw [abs_mul, abs_of_pos hE]; refine le_trans ?_ hM; nlinarith [mul_le_mul_of_nonneg_left h2 ha.le])
  obtain ⟨p3, q3⟩ := sqEnergy_eq (b := b) ha hc hM0 (by refine le_trans ?_ hM; nlinarith)
  rw [p1, p2, p3]
  have mf : ∀ a b c : ℝ, Measurable fun ω : ℝ => ENNReal.ofReal (16 * M - formEnergy (a * Real.cos ω) (b * Real.cos ω + c * Real.sin ω)) :=
    fun a b c => by have ml := Real.measurable_log; unfold formEnergy lg₄; fun_prop
  have mg : Measurable fun ω => ENNReal.ofReal (gdiff (2 * t) (angRatio (a / c) (b / c) ω)) :=
    ((continuous_gdiff _).measurable.comp (measurable_angRatio _ _)).ennreal_ofReal
  have m12 : ∀ a b c a' b' c' : ℝ, Measurable fun ω : ℝ => ENNReal.ofReal (16 * M - formEnergy (a * Real.cos ω) (b * Real.cos ω + c * Real.sin ω)) +
      ENNReal.ofReal (16 * M - formEnergy (a' * Real.cos ω) (b' * Real.cos ω + c' * Real.sin ω)) :=
    fun a b c a' b' c' => (mf a b c).add (mf a' b' c')
  rw [← lintegral_add_left (mf _ _ _), ← lintegral_const_mul _ mg, ← lintegral_add_left (m12 _ _ _ _ _ _), ← lintegral_const_mul _ (mf _ _ _)]
  refine lintegral_congr_ae ?_
  filter_upwards [q1, q2, q3, ae_restrict_mem measurableSet_Ioo] with ω r1 r2 r3 hω
  have hcos := Real.cos_pos_of_mem_Ioo hω
  have hg := gdiff_nonneg (h := 2 * t) (by linarith) (angRatio (a / c) (b / c) ω)
  rw [show (16 : ℝ≥0∞) = ENNReal.ofReal 16 by norm_num, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by linarith [r1.2.2]) (by linarith [r2.2.2]),
    ← ENNReal.ofReal_add (by linarith [r1.2.2, r2.2.2]) (by positivity)]
  congr 1
  set X := a * Real.cos ω
  set Y := b * Real.cos ω + c * Real.sin ω with hY
  have x1 : a * Real.exp t * Real.cos ω = X * Real.exp t := by ring
  have y1 : b * Real.exp (-t) * Real.cos ω + c * Real.exp (-t) * Real.sin ω = Y * Real.exp (-t) := by ring
  have x2 : a * Real.exp (-t) * Real.cos ω = X * Real.exp (-t) := by ring
  have y2 : b * Real.exp t * Real.cos ω + c * Real.exp t * Real.sin ω = Y * Real.exp t := by ring
  have hEE : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
  have hX := r3.1
  have hY0 := r3.2.1
  have hr : angRatio (a / c) (b / c) ω = Real.log |X / Y| := by
    unfold angRatio
    rw [← abs_of_pos (show 0 < a / c by positivity), ← abs_div]
    congr 2
    rw [Real.tan_eq_sin_div_cos, div_add_div _ _ hcos.ne' hc.ne', div_div_div_eq, hY]
    have hne : Real.sin ω * c + Real.cos ω * b ≠ 0 := by intro h; apply hY0; rw [hY]; linarith
    rw [div_eq_div_iff (by positivity) hY0]
    simp only [X, hY]; ring
  have r1' : Real.log |X * Real.exp t / (Y * Real.exp (-t))| = angRatio (a / c) (b / c) ω + 2 * t := by
    rw [hr, show X * Real.exp t / (Y * Real.exp (-t)) = X / Y * Real.exp (2 * t) by
      rw [mul_div_mul_comm, ← Real.exp_sub]; congr 2; ring, abs_mul, abs_of_pos (Real.exp_pos (2 * t)),
      Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
  have r2' : Real.log |X * Real.exp (-t) / (Y * Real.exp t)| = angRatio (a / c) (b / c) ω - 2 * t := by
    rw [hr, show X * Real.exp (-t) / (Y * Real.exp t) = X / Y * Real.exp (-(2 * t)) by
      rw [mul_div_mul_comm, ← Real.exp_sub]; congr 2; ring, abs_mul, abs_of_pos (Real.exp_pos (-(2 * t))),
      Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]; ring
  rw [x1, y1, x2, y2, formEnergy_eq (by positivity) (by positivity), formEnergy_eq (by positivity) (by positivity), formEnergy_eq hX hY0, r1', r2', ← hr,
    show X * Real.exp t * (Y * Real.exp (-t)) = X * Y by linear_combination (X * Y) * hEE,
    show X * Real.exp (-t) * (Y * Real.exp t) = X * Y by linear_combination (X * Y) * hEE]
  unfold gdiff
  ring

end InverseConstants
