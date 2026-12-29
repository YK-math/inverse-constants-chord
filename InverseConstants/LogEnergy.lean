/-
Copyright (c) 2026 YK-math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: YK-math
-/
module

public import InverseConstants.NormForm

@[expose] public section

/-!
# The second difference of the truncated kernels

The second difference of the truncated logarithm over the square is minus the average of one even function of the
directions.  The second difference of the small powers is at most that of the logarithm up to a small error.
-/

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace InverseConstants

variable {a b c m M D t : ℝ} {v w : Plane}

lemma norm_le_of_unitSq (hv : v ∈ unitSq) : ‖v‖ ≤ 2 := norm_le_two_of_coord hv

lemma volume_unitSq : volume unitSq = ENNReal.ofReal 4 := by
  have h := lintegral_unitSq (F := fun _ _ => 1) measurable_const
  simp only [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter, one_mul, Real.volume_Icc] at h
  rw [h, ← ENNReal.ofReal_mul (by norm_num)]; norm_num

lemma measurableSet_unitSq : MeasurableSet unitSq := isClosed_unitSq.measurableSet

/-- The logarithmic kernel. -/
noncomputable def logKer (D a b c : ℝ) : Plane → ℝ := trKer (logProf D) D a b c

lemma Ker.abs_le {f : Plane → ℝ} {C : ℝ} (K : Ker f C) (v : Plane) : |f v| ≤ C * ‖v‖ ^ ((5 / 2 : ℝ) - 3) := by
  rw [abs_of_nonneg (K.nonneg v)]; exact K.le v

lemma lintegral_ofReal_add {f : Plane → ℝ} {k : ℝ} (hk : 0 ≤ k) (hf : IntegrableOn f unitSq) (h0 : ∀ v, 0 ≤ f v) :
    ∫⁻ y in unitSq, ENNReal.ofReal (k + f y) = ENNReal.ofReal (4 * k + ∫ y in unitSq, f y) := by
  have hfin : volume unitSq ≠ ⊤ := by rw [volume_unitSq]; exact ENNReal.ofReal_ne_top
  have : IsFiniteMeasure (volume.restrict unitSq) := ⟨by rw [Measure.restrict_apply_univ]; exact hfin.lt_top⟩
  have e : ∫ y in unitSq, (k + f y) = 4 * k + ∫ y in unitSq, f y := by
    rw [integral_add (integrable_const k) hf, setIntegral_const, measureReal_def, volume_unitSq, ENNReal.toReal_ofReal (by norm_num), smul_eq_mul]
  have i : Integrable (fun y => k + f y) (volume.restrict unitSq) := (integrable_const k).add hf
  rw [← e, ofReal_integral_eq_lintegral_ofReal i]
  exact Eventually.of_forall fun y => add_nonneg hk (h0 y)

/-- The energy of the square in terms of the truncated kernel. -/
lemma sqEnergy_ker (F : Frm a b c m M) (hD : 1 ≤ D) (hDM : 4 * M ≤ D) :
    sqEnergy a b c (Real.log D) = ENNReal.ofReal (16 * (Real.pi * Real.log 2) + Real.pi * dbl (logKer D a b c) unitSq) := by
  have hD0 : 0 < D := by linarith
  have K := ker_trKer (prof_log hD0) F
  have hC := kerConst_nonneg (k := 2 * √D) (by positivity) F
  have hpi := Real.pi_pos
  have hl : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have h4 : ∀ y ∈ unitSq, ‖y‖ ≤ 4 := fun y hy => (norm_le_of_unitSq hy).trans (by norm_num)
  have pot0 : ∀ x, 0 ≤ pot (logKer D a b c) unitSq x := fun x => integral_nonneg fun y => K.nonneg _
  have s1 : ∀ x ∈ unitSq, ∫⁻ y in unitSq, ENNReal.ofReal (Real.pi * (Real.log D - Real.log (qf a b c (x - y)) / 2 + Real.log 2)) =
      ENNReal.ofReal (4 * (Real.pi * Real.log 2) + Real.pi * pot (logKer D a b c) unitSq x) := fun x hx => by
    have i := (integrableOn_pot K.meas K.abs_le measurableSet_unitSq h4 (h4 x hx)).const_mul Real.pi
    rw [pot, ← integral_const_mul]
    rw [← lintegral_ofReal_add (f := fun y => Real.pi * logKer D a b c (x - y)) (by positivity) i fun y => mul_nonneg hpi.le (K.nonneg _)]
    refine setLIntegral_congr_fun_ae measurableSet_unitSq ?_
    filter_upwards [(countable_singleton x).ae_notMem volume] with y hy hys
    have hv : x - y ≠ 0 := sub_ne_zero.2 fun h => hy h.symm
    have hn : ‖x - y‖ ≤ 4 := (norm_sub_le _ _).trans (by linarith [norm_le_of_unitSq hx, norm_le_of_unitSq hys])
    have : nrm a b c (x - y) ≤ D := (F.up _).trans ((mul_le_mul_of_nonneg_left hn F.hM.le).trans (by linarith))
    rw [logKer, trKer_of_ne _ _ _ _ _ hv, min_eq_left this, logProf, log_nrm]
    congr 1; ring
  have i2 := (integrableOn_pot' K.meas K.abs_le hC measurableSet_unitSq h4 measurableSet_unitSq h4).const_mul Real.pi
  rw [sqEnergy, setLIntegral_congr_fun measurableSet_unitSq s1, dbl, ← integral_const_mul,
    lintegral_ofReal_add (f := fun x => Real.pi * pot (logKer D a b c) unitSq x) (by positivity) i2 fun x => mul_nonneg hpi.le (pot0 x)]
  congr 1; ring

lemma Frm.coef_le (F : Frm a b c m M) : a + |b| + c ≤ 3 * M := by
  have h1 := F.up !₂[1, 0]
  have h2 := F.up !₂[0, 1]
  have n1 : ‖(!₂[1, 0] : Plane)‖ = 1 := by simp [EuclideanSpace.norm_eq]
  have n2 : ‖(!₂[0, 1] : Plane)‖ = 1 := by simp [EuclideanSpace.norm_eq]
  rw [n1, mul_one, nrm] at h1
  rw [n2, mul_one, nrm] at h2
  have q1 : qf a b c !₂[1, 0] = a ^ 2 := by simp [qf]
  have q2 : qf a b c !₂[0, 1] = b ^ 2 + c ^ 2 := by simp [qf]
  rw [q1, Real.sqrt_sq F.ha.le] at h1
  rw [q2] at h2
  have h3 : |b| ≤ √(b ^ 2 + c ^ 2) := Real.abs_le_sqrt (by nlinarith [sq_nonneg c])
  have h4 : c ≤ √(b ^ 2 + c ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg b])
  linarith

/-- The average over the directions. -/
noncomputable def dirInt (p k t : ℝ) : ℝ≥0∞ := ∫⁻ ω, ENNReal.ofReal (gdiff (2 * t) (angRatio p k ω)) ∂dirMeas

/-- The second difference of a function along the stretch. -/
noncomputable def sdiff (f : Plane → ℝ) (t : ℝ) (v : Plane) : ℝ := f (stretch t v) + f (stretch (-t) v) - 2 * f v

lemma dbl_sdiff {f : Plane → ℝ} {C : ℝ} (K : Ker f C) (hC : 0 ≤ C) (ht : |t| ≤ 1 / 8) {A : Set Plane} (hA : MeasurableSet A)
    (hA4 : ∀ y ∈ A, ‖y‖ ≤ 4) :
    dbl (sdiff f t) A = dbl (fun v => f (stretch t v)) A + dbl (fun v => f (stretch (-t) v)) A - 2 * dbl f A := by
  have bd : ∀ t, |t| ≤ 1 / 8 → ∀ v, |f (stretch t v)| ≤ 2 * C * ‖v‖ ^ ((5 / 2 : ℝ) - 3) := fun t ht v => by
    have h1 := K.abs_stretch_sub_le hC ht v
    have h2 := K.abs_le v
    have h3 : |f (stretch t v)| ≤ |f (stretch t v) - f v| + |f v| := by
      have := abs_add_le (f (stretch t v) - f v) (f v); rwa [sub_add_cancel] at this
    have h4 : 0 ≤ ‖v‖ ^ ((5 / 2 : ℝ) - 3) := Real.rpow_nonneg (norm_nonneg _) _
    have h5 : 8 * C * |t| * ‖v‖ ^ ((5 / 2 : ℝ) - 3) ≤ C * ‖v‖ ^ ((5 / 2 : ℝ) - 3) := by
      refine mul_le_mul_of_nonneg_right ?_ h4; nlinarith
    linarith
  have b1 := bd t ht
  have b2 := bd (-t) (by rwa [abs_neg])
  have ms : ∀ t, Measurable fun v => f (stretch t v) := fun t => K.meas.comp (continuous_stretch t).measurable
  have b3 : ∀ v, |(-2) * f v| ≤ 2 * C * ‖v‖ ^ ((5 / 2 : ℝ) - 3) := fun v => by
    rw [abs_mul]; have := K.abs_le v; norm_num; linarith
  have b12 : ∀ v, |f (stretch t v) + f (stretch (-t) v)| ≤ 4 * C * ‖v‖ ^ ((5 / 2 : ℝ) - 3) := fun v => by
    linarith [abs_add_le (f (stretch t v)) (f (stretch (-t) v)), b1 v, b2 v]
  have e : sdiff f t = fun v => (f (stretch t v) + f (stretch (-t) v)) + (-2) * f v := by funext v; unfold sdiff; ring
  have e2 : dbl (fun v => (-2) * f v) A = (-2) * dbl f A := by
    unfold dbl pot; simp only [integral_const_mul]
  have m12 : Measurable fun v => f (stretch t v) + f (stretch (-t) v) := (ms t).add (ms (-t))
  rw [e, dbl_add m12 b12 (by positivity) (K.meas.const_mul _) b3 (by positivity) hA hA4,
    dbl_add (ms t) b1 (by positivity) (ms (-t)) b2 (by positivity) hA hA4, e2]
  ring

/-- **The second difference of the truncated logarithm over the square.** -/
theorem dbl_log_square (F : Frm a b c m M) (ht0 : 0 ≤ t) (ht : t ≤ 1 / 8) (hD : 1 ≤ D) (hDM : 16 * M ≤ D) :
    dirInt (a / c) (b / c) t ≠ ⊤ ∧
      Real.pi * dbl (sdiff (logKer D a b c) t) unitSq = -(16 * (dirInt (a / c) (b / c) t).toReal) := by
  have hD0 : 0 < D := by linarith
  have hM := F.hM
  have K := ker_trKer (prof_log hD0) F
  have hC := kerConst_nonneg (k := 2 * √D) (by positivity) F
  have h4 : ∀ y ∈ unitSq, ‖y‖ ≤ 4 := fun y hy => (norm_le_of_unitSq hy).trans (by norm_num)
  have hat : |t| = t := abs_of_nonneg ht0
  have hE2 : Real.exp t ≤ 2 := by
    have := (abs_le.1 (abs_exp_sub_one_le (t := t) (by rw [hat]; linarith))).2
    rw [hat] at this; linarith
  have hE0 := Real.exp_pos t
  have F1 := F.stretch t
  have F2 := F.stretch (-t)
  rw [abs_neg] at F2
  rw [neg_neg] at F2
  rw [hat] at F1 F2
  have hMe : 4 * (M * Real.exp t) ≤ D := by nlinarith
  have h0 := sqEnergy_ker F hD (by linarith)
  have h1 := sqEnergy_ker F1 hD hMe
  have h2 := sqEnergy_ker F2 hD hMe
  have hd := sqEnergy_diff (M := Real.log D) (b := b) F.ha F.hc ht0 (Real.log_nonneg hD)
    (by rw [Real.exp_log hD0]; have := F.coef_le; nlinarith [abs_nonneg b, F.ha, F.hc])
  rw [h0, h1, h2] at hd
  have e1 : dbl (logKer D (a * Real.exp t) (b * Real.exp (-t)) (c * Real.exp (-t))) unitSq = dbl (fun v => logKer D a b c (stretch t v)) unitSq := by
    congr 1; funext v; exact (trKer_stretch _ _ _ _ _ t v).symm
  have e2 : dbl (logKer D (a * Real.exp (-t)) (b * Real.exp t) (c * Real.exp t)) unitSq = dbl (fun v => logKer D a b c (stretch (-t) v)) unitSq := by
    congr 1; funext v; have := (trKer_stretch (logProf D) D a b c (-t) v).symm; rwa [neg_neg] at this
  rw [e1, e2] at hd
  have hs := dbl_sdiff (t := t) K hC (by rw [hat]; exact ht) measurableSet_unitSq h4
  have nn : ∀ g : Plane → ℝ, (∀ v, 0 ≤ g v) → 0 ≤ dbl g unitSq := fun g hg => integral_nonneg fun x => integral_nonneg fun y => hg _
  have n0 := nn (logKer D a b c) K.nonneg
  have n1 := nn (fun v => logKer D a b c (stretch t v)) fun v => K.nonneg _
  have n2 := nn (fun v => logKer D a b c (stretch (-t) v)) fun v => K.nonneg _
  have hpi := Real.pi_pos
  have hl : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have fin : dirInt (a / c) (b / c) t ≠ ⊤ := fun h => by
    unfold dirInt at h
    rw [h, ENNReal.mul_top (by norm_num), add_top] at hd
    exact ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top hd.symm
  refine ⟨fin, ?_⟩
  have hr := congrArg ENNReal.toReal hd
  rw [show (∫⁻ ω, ENNReal.ofReal (gdiff (2 * t) (angRatio (a / c) (b / c) ω)) ∂dirMeas) = dirInt (a / c) (b / c) t from rfl,
    ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩) (ENNReal.mul_ne_top (by norm_num) fin),
    ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)] at hr
  norm_num at hr
  have hs' : dbl (sdiff (logKer D a b c) t) unitSq = _ := hs
  rw [hs']
  change _ = 2 * (16 * (Real.pi * Real.log 2) + Real.pi * dbl (logKer D a b c) unitSq) at hr
  change Real.pi * (dbl (fun v => logKer D a b c (stretch t v)) unitSq + dbl (fun v => logKer D a b c (stretch (-t) v)) unitSq - 2 * dbl (logKer D a b c) unitSq) = _
  linarith

end InverseConstants
