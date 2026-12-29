/-
Copyright (c) 2026 YK-math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: YK-math
-/
module

public import InverseConstants.LineDouble

@[expose] public section

/-!
# The logarithmic change of the double integrals of linear forms

When the domain changes by `ε`, the logarithmic changes of the double integrals of the kernels of two linear forms differ by at most
a multiple of `β * ε`, and by less when the forms are close.
-/

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace InverseConstants

variable {A P Q : Set Plane} {β a b u ε v : ℝ}

/-- The profile of a linear form as a kernel. -/
noncomputable def formKer (β a b : ℝ) (v : Plane) : ℝ := linePh β (lineForm a b v)

lemma measurable_formKer (β a b : ℝ) : Measurable (formKer β a b) := (measurable_linePh β).comp (measurable_lineForm a b)

/-- The bound for the integrals of the profiles. -/
noncomputable def formConst : ℝ≥0∞ := 2 ^ 20 * lineConst

lemma formConst_lt_top : formConst < ∞ := ENNReal.mul_lt_top (by norm_num) lineConst_lt_top

lemma kerBd_formKer (hβ : 0 < β) (hβ1 : β ≤ 1 / 8) (h : IsUnitForm a b) : KerBd (formKer β a b) formConst where
  meas := measurable_formKer β a b
  fin := formConst_lt_top
  le := by
    have h1 : ∫⁻ v in Metric.closedBall (0 : Plane) 8, ‖formKer β a b v‖ₑ ≤
        ∫⁻ v in Metric.closedBall (0 : Plane) 8, 2 ^ 13 * ENNReal.ofReal (|lineForm a b v| ^ (-(7 / 8) : ℝ)) := by
      refine setLIntegral_mono' Metric.isClosed_closedBall.measurableSet fun v hv => ?_
      rw [← ofReal_norm, Real.norm_eq_abs]
      refine (ENNReal.ofReal_le_ofReal (abs_linePh_le hβ hβ1 (h.abs_le (mem_closedBall_zero_iff.1 hv)))).trans ?_
      rw [ENNReal.ofReal_mul (by norm_num)]; norm_num
    refine h1.trans ?_
    rw [lintegral_const_mul' _ _ (by norm_num)]
    refine (mul_le_mul_right (lintegral_lineForm_le h) _).trans ?_
    rw [formConst, ← mul_assoc]; gcongr; norm_num

/-- The weight of the direction of a linear form. -/
noncomputable def lineW (u : ℝ) : ℝ := (min 1 |u|) ^ (3 / 4 : ℝ)

lemma lineW_nonneg (u : ℝ) : 0 ≤ lineW u := by unfold lineW; positivity

lemma lineW_le_one (u : ℝ) : lineW u ≤ 1 := Real.rpow_le_one (by positivity) (min_le_left _ _) (by norm_num)

lemma ae_lineForm_ne (h : IsUnitForm a b) : ∀ᵐ v : Plane, lineForm a b v ≠ 0 := by
  set f : Plane →ₗ[ℝ] ℝ := a • (EuclideanSpace.proj 0 : Plane →L[ℝ] ℝ).toLinearMap + b • (EuclideanSpace.proj 1 : Plane →L[ℝ] ℝ).toLinearMap with hf
  have h := Measure.addHaar_submodule (volume : Measure Plane) (LinearMap.ker f) (fun h' => by
    rcases h.2.2 with rfl | rfl
    · have : (!₂[1, 0] : Plane) ∈ LinearMap.ker f := h' ▸ Submodule.mem_top
      rw [LinearMap.mem_ker] at this
      simp [hf] at this
    · have : (!₂[0, 1] : Plane) ∈ LinearMap.ker f := h' ▸ Submodule.mem_top
      rw [LinearMap.mem_ker] at this
      simp [hf] at this)
  rw [ae_iff]
  convert h using 2
  ext v; simp [hf, lineForm]

lemma kerBd_sub (hβ : 0 < β) (hβ1 : β ≤ 1 / 8) (hu : |u| ≤ 1) :
    KerBd (fun v => formKer β 1 u v - formKer β 1 0 v) (formConst * ENNReal.ofReal (lineW u)) where
  meas := (measurable_formKer β 1 u).sub (measurable_formKer β 1 0)
  fin := ENNReal.mul_lt_top formConst_lt_top ENNReal.ofReal_lt_top
  le := by
    have f1 : IsUnitForm 1 u := ⟨by simp, hu, Or.inl rfl⟩
    have f0 : IsUnitForm 1 0 := ⟨by simp, by simp, Or.inl rfl⟩
    have w0 := lineW_nonneg u
    have h1 : ∫⁻ v in Metric.closedBall (0 : Plane) 8, ‖formKer β 1 u v - formKer β 1 0 v‖ₑ ≤
        ∫⁻ v in Metric.closedBall (0 : Plane) 8, ENNReal.ofReal (2 ^ 8 * lineW u) *
          (ENNReal.ofReal (|lineForm 1 u v| ^ (-(7 / 8) : ℝ)) + ENNReal.ofReal (|lineForm 1 0 v| ^ (-(7 / 8) : ℝ))) := by
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem Metric.isClosed_closedBall.measurableSet, ae_restrict_of_ae (ae_lineForm_ne f1),
        ae_restrict_of_ae (ae_lineForm_ne f0)] with v hv n1 n0
      have hv := mem_closedBall_zero_iff.1 hv
      rw [← ofReal_norm, Real.norm_eq_abs, ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ((abs_linePh_sub_le hβ hβ1 n1 n0 (f1.abs_le hv) (f0.abs_le hv)).trans ?_)
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have e : lineForm 1 u v - lineForm 1 0 v = u * v 1 := by simp only [lineForm]; ring
      have h2 : |u * v 1| ^ (3 / 4 : ℝ) ≤ 8 * lineW u := by
        rw [lineW, min_eq_right hu, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _), mul_comm]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        calc |v 1| ^ (3 / 4 : ℝ) ≤ 8 ^ (3 / 4 : ℝ) := Real.rpow_le_rpow (abs_nonneg _) ((abs_coord_le v 1).trans hv) (by norm_num)
          _ ≤ 8 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 8 := Real.rpow_one _
      rw [e]; linarith
    refine h1.trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left ((measurable_lineForm 1 u).abs.pow_const _).ennreal_ofReal]
    calc _ ≤ ENNReal.ofReal (2 ^ 8 * lineW u) * (16 * lineConst + 16 * lineConst) := by
          gcongr
          exacts [lintegral_lineForm_le f1, lintegral_lineForm_le f0]
      _ = (2 ^ 8 * 32) * lineConst * ENNReal.ofReal (lineW u) := by
          rw [ENNReal.ofReal_mul (by norm_num)]; norm_num; ring
      _ ≤ _ := by rw [formConst]; gcongr; norm_num

lemma kerBd_sub' (hβ : 0 < β) (hβ1 : β ≤ 1 / 8) (h : IsUnitForm a b) :
    KerBd (fun v => formKer β a b v - formKer β 1 0 v) (2 * formConst) where
  meas := (measurable_formKer β a b).sub (measurable_formKer β 1 0)
  fin := ENNReal.mul_lt_top (by norm_num) formConst_lt_top
  le := by
    have f0 : IsUnitForm 1 0 := ⟨by simp, by simp, Or.inl rfl⟩
    calc _ ≤ ∫⁻ v in Metric.closedBall (0 : Plane) 8, (‖formKer β a b v‖ₑ + ‖formKer β 1 0 v‖ₑ) := lintegral_mono fun v => eNorm_sub_le
      _ ≤ _ := by
        rw [lintegral_add_left (measurable_formKer β a b).eNorm, two_mul]
        exact add_le_add (kerBd_formKer hβ hβ1 h).le (kerBd_formKer hβ hβ1 f0).le

/-- The double integral of the kernel of a linear form in terms of the profile. -/
noncomputable def formEn (β a b : ℝ) (A : Set Plane) : ℝ := volume.real A ^ 2 + β * dbi (formKer β a b) A

lemma one_add_formKer_ge (hβ : 0 < β) (hβ1 : β ≤ 1 / 8) (h : IsUnitForm a b) {v : Plane} (hv : ‖v‖ ≤ 8) :
    1 / 2 ≤ 1 + β * formKer β a b v := by
  by_cases h0 : lineForm a b v = 0
  · rw [formKer, h0, linePh, ite_eq_left rfl]; norm_num
  rw [formKer, one_add_mul_linePh hβ.ne' h0]
  calc (1 / 2 : ℝ) ≤ 16 ^ (-(1 / 8) : ℝ) := by
        have h1 : ((1 / 2 : ℝ)) ^ 8 ≤ ((16 : ℝ) ^ (-(1 / 8) : ℝ)) ^ 8 := by
          rw [← Real.rpow_natCast (16 ^ (-(1 / 8) : ℝ)), ← Real.rpow_mul (by norm_num)]; norm_num
        exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h1
    _ ≤ 16 ^ (-β) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    _ ≤ _ := Real.rpow_le_rpow_of_nonpos (abs_pos.2 h0) (h.abs_le hv) (by linarith)

lemma formEn_eq (hβ : 0 < β) (hβ1 : β ≤ 1 / 8) (h : IsUnitForm a b) (hA : MeasurableSet A) (hA4 : ∀ y ∈ A, ‖y‖ ≤ 4) :
    volume.real A ^ 2 / 2 ≤ formEn β a b A ∧
      ∫⁻ x in A, ∫⁻ y in A, ENNReal.ofReal (|lineForm a b (x - y)| ^ (-β)) = ENNReal.ofReal (formEn β a b A) := by
  have H := kerBd_formKer hβ hβ1 h
  have fA := volume_lt_top hA4
  have fAA : volume (A ×ˢ A) ≠ ∞ := by rw [Measure.volume_eq_prod, Measure.prod_prod]; exact (ENNReal.mul_lt_top fA fA).ne
  have i1 : IntegrableOn (fun _ : Plane × Plane => (1 : ℝ)) (A ×ˢ A) := integrableOn_const fAA
  have i2 := (H.integrableOn hA hA4).const_mul β
  have i3 : IntegrableOn (fun p : Plane × Plane => 1 + β * formKer β a b (p.1 - p.2)) (A ×ˢ A) := i1.add i2
  have e : ∫ p in A ×ˢ A, (1 + β * formKer β a b (p.1 - p.2)) = formEn β a b A := by
    rw [integral_add i1 i2, integral_const_mul, formEn, ← dbi_one]; rfl
  have ge : ∀ p ∈ A ×ˢ A, 1 / 2 ≤ 1 + β * formKer β a b (p.1 - p.2) := fun p hp =>
    one_add_formKer_ge hβ hβ1 h (mem_closedBall_zero_iff.1 (sub_mem_eight (hA4 _ hp.1) (hA4 _ hp.2)))
  have mA := hA.prod hA
  constructor
  · rw [← e, ← dbi_one, dbi, div_eq_mul_one_div, ← integral_mul_const]
    exact setIntegral_mono_on (i1.mul_const _) i3 mA fun p hp => by simpa using ge p hp
  · have m : Measurable fun p : Plane × Plane => ENNReal.ofReal (1 + β * formKer β a b (p.1 - p.2)) :=
      ((H.measurable_pair.const_mul β).const_add 1).ennreal_ofReal
    rw [← e, ofReal_integral_eq_lintegral_ofReal i3 (by
      filter_upwards [ae_restrict_mem mA] with p hp using le_trans (by norm_num) (ge p hp)), Measure.volume_eq_prod, ← Measure.prod_restrict,
      lintegral_prod _ m.aemeasurable]
    refine lintegral_congr fun x => lintegral_congr_ae ?_
    have := (Measure.measurePreserving_sub_left (volume : Measure Plane) x).quasiMeasurePreserving.ae (ae_lineForm_ne h)
    filter_upwards [ae_restrict_of_ae this] with y hy
    rw [formKer, one_add_mul_linePh hβ.ne' hy]

/-- The comparison of the changes of two double integrals. -/
lemma abs_log_sub_le {w0 wt f0 ft g0 gt M K c d : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1) (hd : 0 ≤ d) (hc : 0 < c)
    (hw : |w0| ≤ M) (hf : |f0| ≤ M) (hwt : |wt - w0| ≤ M * ε) (hft : |ft - f0| ≤ M * ε) (hM : 0 ≤ M) (hε : 0 ≤ ε)
    (h0 : |g0 - f0| ≤ K * d) (ht : |(gt - ft) - (g0 - f0)| ≤ K * d * ε) (hK : 0 ≤ K)
    (l1 : c ≤ w0 + β * f0) (l2 : c ≤ wt + β * ft) (l3 : c ≤ w0 + β * g0) (l4 : c ≤ wt + β * gt) :
    |Real.log (wt + β * gt) - Real.log (w0 + β * g0) - (Real.log (wt + β * ft) - Real.log (w0 + β * f0))| ≤ 4 * M * K / c ^ 2 * β * d * ε := by
  have p1 := hc.trans_le l1
  have p2 := hc.trans_le l2
  have p3 := hc.trans_le l3
  have p4 := hc.trans_le l4
  set X := (wt + β * gt) * (w0 + β * f0) with hX
  set Y := (wt + β * ft) * (w0 + β * g0) with hY
  have x1 : c ^ 2 ≤ X := by rw [sq]; exact mul_le_mul l4 l1 hc.le p4.le
  have y1 : c ^ 2 ≤ Y := by rw [sq]; exact mul_le_mul l2 l3 hc.le p2.le
  have c2 : 0 < c ^ 2 := by positivity
  have e : Real.log (wt + β * gt) - Real.log (w0 + β * g0) - (Real.log (wt + β * ft) - Real.log (w0 + β * f0)) = Real.log X - Real.log Y := by
    rw [hX, hY, Real.log_mul p4.ne' p1.ne', Real.log_mul p2.ne' p3.ne']; ring
  have dXY : |X - Y| ≤ 4 * M * K * β * d * ε := by
    have e1 : X - Y = β * (((gt - ft) - (g0 - f0)) * (w0 + β * f0) - (g0 - f0) * ((wt - w0) + β * (ft - f0))) := by rw [hX, hY]; ring
    have a1 : |w0 + β * f0| ≤ 2 * M := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_pos hβ]; nlinarith [abs_nonneg f0]
    have a2 : |(wt - w0) + β * (ft - f0)| ≤ 2 * (M * ε) := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_pos hβ]; nlinarith [abs_nonneg (ft - f0)]
    rw [e1, abs_mul, abs_of_pos hβ]
    have : |((gt - ft) - (g0 - f0)) * (w0 + β * f0) - (g0 - f0) * ((wt - w0) + β * (ft - f0))| ≤ K * d * ε * (2 * M) + K * d * (2 * (M * ε)) := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul]
      gcongr
    calc _ ≤ β * (K * d * ε * (2 * M) + K * d * (2 * (M * ε))) := by gcongr
      _ = _ := by ring
  have key : ∀ {X Y : ℝ}, c ^ 2 ≤ X → c ^ 2 ≤ Y → Real.log X - Real.log Y ≤ |X - Y| / c ^ 2 := fun {X Y} hx hy => by
    have hY := c2.trans_le hy
    have hX := c2.trans_le hx
    rw [← Real.log_div hX.ne' hY.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos hX hY)).trans ?_
    rw [div_sub_one hY.ne']
    calc (X - Y) / Y ≤ |X - Y| / Y := by gcongr; exact le_abs_self _
      _ ≤ _ := by gcongr
  rw [e]
  have fin : |Real.log X - Real.log Y| ≤ |X - Y| / c ^ 2 := by
    rw [abs_le]
    have := key y1 x1
    rw [abs_sub_comm] at this
    exact ⟨by linarith, key x1 y1⟩
  refine fin.trans ?_
  calc _ ≤ 4 * M * K * β * d * ε / c ^ 2 := by gcongr
    _ = _ := by ring

end InverseConstants
