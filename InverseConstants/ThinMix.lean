/-
Copyright (c) 2026 YK-math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: YK-math
-/
module

public import InverseConstants.LineRatio
public import InverseConstants.MixLog

@[expose] public section

/-!
# The mixtures of the double integrals

The integrals of the mixture which represents an elliptic kernel, the dilates of a polygon and the bound for the weights.
-/

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace InverseConstants

variable {ι : Type} [Fintype ι] {w : ι → Dir} {c z : ι → ℝ} {A : Set Plane} {β y t v : ℝ}

/-- The integral of the mixture. -/
lemma mix_integral (hβ : 0 < β) (hβ1 : β ≤ 1 / 8) (hy : 0 < y) (hA : MeasurableSet A) (hA4 : ∀ y ∈ A, ‖y‖ ≤ 4) (hv : 0 < v)
    (hvA : v ≤ volume.real A) :
    Integrable (fun u => mixDen β y u * (lineEn β u A).toReal) ∧
      ∫ u, mixDen β y u * (lineEn β u A).toReal = (mixMass β).toReal * (linEn β (shear 0 y hy.ne') A).toReal ∧
      0 < (linEn β (shear 0 y hy.ne') A).toReal := by
  have B := lineEn_bounds hβ hβ1 hA hA4 hv hvA
  have p : ∀ u, 0 < mixDen β y u := fun u => by unfold mixDen; positivity
  have m : Measurable fun u => mixDen β y u * (lineEn β u A).toReal := (measurable_mixDen β y).mul (measurable_lineEn β A).ennreal_toReal
  have n : ∀ u, 0 < mixDen β y u * (lineEn β u A).toReal := fun u => mul_pos (p u) (ENNReal.toReal_pos (B u).1.ne' (B u).2.1.ne)
  have e : ∀ u, ENNReal.ofReal (mixDen β y u * (lineEn β u A).toReal) = ENNReal.ofReal (mixDen β y u) * lineEn β u A := fun u => by
    rw [ENNReal.ofReal_mul (p u).le, ENNReal.ofReal_toReal (B u).2.1.ne]
  have L : ∫⁻ u, ENNReal.ofReal (mixDen β y u * (lineEn β u A).toReal) = mixMass β * linEn β (shear 0 y hy.ne') A := by
    simp only [e]; exact lintegral_lineEn hy β A
  have f1 : linEn β (shear 0 y hy.ne') A < ∞ := (linEn_shear_le hy.ne' hβ.le).trans_lt (B 0).2.1
  have f2 : mixMass β < ∞ := mixMass_lt_top (by linarith)
  have pos : 0 < mixMass β * linEn β (shear 0 y hy.ne') A := by
    rw [← L, lintegral_pos_iff_support m.ennreal_ofReal]
    have : Function.support (fun u => ENNReal.ofReal (mixDen β y u * (lineEn β u A).toReal)) = univ :=
      eq_univ_of_forall fun u => (ENNReal.ofReal_pos.2 (n u)).ne'
    rw [this]; simp
  refine ⟨⟨m.aestronglyMeasurable, ?_⟩, ?_, ENNReal.toReal_pos (pos_of_mul_pos_right pos zero_le).ne' f1.ne⟩
  · rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun u => (n u).le), L]
    exact ENNReal.mul_lt_top f2 f1
  · rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun u => (n u).le) m.aestronglyMeasurable, L, ENNReal.toReal_mul]

/-- The lower bound for the double integral of an elliptic kernel. -/
lemma linEn_ge (hβ : 0 < β) (hβ1 : β ≤ 1 / 8) (hy : 0 < y) (hy1 : y ≤ 1) (hA : MeasurableSet A) (hA4 : ∀ y ∈ A, ‖y‖ ≤ 4)
    (hf : linEn β (shear 0 y hy.ne') A < ∞) :
    (1 - 3 * β) * volume.real A ^ 2 ≤ (linEn β (shear 0 y hy.ne') A).toReal := by
  have h8 : 1 - 3 * β ≤ (8 : ℝ) ^ (-β) := by
    have h1 := Real.add_one_le_exp (Real.log 8 * -β)
    rw [Real.rpow_def_of_pos (by norm_num)]
    have h2 : Real.log 8 ≤ 3 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; have := Real.log_two_lt_d9; norm_num; linarith
    nlinarith
  have h1 : ENNReal.ofReal (8 ^ (-β)) * volume A * volume A ≤ linEn β (shear 0 y hy.ne') A := by
    rw [linEn, ← setLIntegral_const, ← setLIntegral_const]
    refine setLIntegral_mono' hA fun x hx => lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem hA, ae_restrict_of_ae (ae_form_ne 0 x)] with y' hy' h0
    have n8 : ‖x - y'‖ ≤ 8 := mem_closedBall_zero_iff.1 (sub_mem_eight (hA4 x hx) (hA4 y' hy'))
    rw [zero_mul, add_zero] at h0
    refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos ?_ ?_ (by linarith))
    · rw [norm_shear, zero_mul, add_zero]; positivity
    · refine le_trans ?_ n8
      rw [norm_shear, zero_mul, add_zero, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs]
      refine Real.sqrt_le_sqrt (add_le_add le_rfl ?_)
      rw [mul_pow]; exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hy.le hy1)
  have h2 := ENNReal.toReal_mono hf.ne h1
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h2
  refine le_trans ?_ h2
  rw [mul_assoc, sq]
  exact mul_le_mul_of_nonneg_right h8 (by positivity)

/-- The constant of the weights. -/
noncomputable def wFun (x : ℝ) : ℝ := if x ≤ 1 then x ^ (-(1 / 2) : ℝ) else x ^ (-(15 / 8) : ℝ)

lemma integrable_wFun : Integrable fun u : ℝ => wFun |u| := by
  suffices h : IntegrableOn wFun (Ioi 0) by
    have h1 : IntegrableOn (fun u : ℝ => wFun |u|) (Ioi 0) := h.congr_fun (fun x hx => by simp only [abs_of_pos (mem_Ioi.1 hx)]) measurableSet_Ioi
    have h2 : IntegrableOn (fun u : ℝ => wFun |u|) (Iio 0) := by
      have := ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
        (Homeomorph.neg ℝ).measurableEmbedding (f := fun u : ℝ => wFun |u|) (s := Ioi 0)).2 h1
      refine (this.congr_fun (fun x _ => by simp) (measurable_neg measurableSet_Ioi)).mono_set fun x hx => ?_
      simpa using hx
    have h3 := h2.union ((integrableOn_Ici_iff_integrableOn_Ioi).2 h1)
    rwa [Iio_union_Ici, integrableOn_univ] at h3
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine IntegrableOn.union ?_ ?_
  · have h := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (r := -(1 / 2)) (by norm_num) : IntervalIntegrable (fun x : ℝ => x ^ (-(1 / 2) : ℝ)) volume 0 1)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at h
    exact h.congr_fun (fun x hx => by simp only [wFun, ite_eq_left hx.2]) measurableSet_Ioc
  · exact (integrableOn_Ioi_rpow_of_lt (a := -(15 / 8)) (by norm_num) one_pos).congr_fun
      (fun x hx => by simp only [wFun, ite_eq_right (not_le.2 hx)]) measurableSet_Ioi

lemma mixDen_mul_le (hβ : 0 < β) (hβ1 : β ≤ 1 / 8) (hy : 0 < y) {u : ℝ} (hu : u ≠ 0) :
    mixDen β y u * lineW u ^ 2 ≤ y ^ (1 - β) * wFun |u| := by
  have u0 := abs_pos.2 hu
  have h1 : (u ^ 2 + y ^ 2) ^ (-((2 - β) / 2)) ≤ |u| ^ (-(2 - β)) := by
    calc _ ≤ (u ^ 2) ^ (-((2 - β) / 2)) := Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [sq_nonneg y]) (by linarith)
      _ = _ := by rw [← sq_abs, ← Real.rpow_natCast, ← Real.rpow_mul u0.le]; congr 1; push_cast; ring
  have w0 := lineW_nonneg u
  rw [mixDen, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right h1 (sq_nonneg _)).trans ?_) (by positivity)
  unfold wFun lineW
  split_ifs with h
  · rw [min_eq_right h, ← Real.rpow_natCast (|u| ^ (3 / 4 : ℝ)), ← Real.rpow_mul u0.le, ← Real.rpow_add u0]
    exact Real.rpow_le_rpow_of_exponent_ge u0 h (by push_cast; linarith)
  · rw [min_eq_left (not_le.1 h).le, Real.one_rpow, one_pow, mul_one]
    exact Real.rpow_le_rpow_of_exponent_le (not_le.1 h).le (by linarith)

/-- The constant of the weights. -/
noncomputable def wConst : ℝ := ∫ u : ℝ, wFun |u|

lemma wFun_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ wFun x := by unfold wFun; split_ifs <;> positivity

lemma wConst_nonneg : 0 ≤ wConst := integral_nonneg fun _ => wFun_nonneg (abs_nonneg _)

/-- The weighted integral of the mixture. -/
lemma mix_weight (hβ : 0 < β) (hβ1 : β ≤ 1 / 8) (hy : 0 < y) (hA : MeasurableSet A) (hA4 : ∀ y ∈ A, ‖y‖ ≤ 4) (hv : 0 < v)
    (hvA : v ≤ volume.real A) :
    Integrable (fun u => mixDen β y u * (lineEn β u A).toReal * lineW u ^ 2) ∧
      ∫ u, mixDen β y u * (lineEn β u A).toReal * lineW u ^ 2 ≤ 2 * lineM * wConst * y ^ (1 - β) := by
  have B := lineEn_bounds hβ hβ1 hA hA4 hv hvA
  have H := (mix_integral hβ hβ1 hy hA hA4 hv hvA).1
  have mw : Measurable lineW := by unfold lineW; fun_prop
  have p := mixDen_nonneg (β := β) hy
  have i : Integrable (fun u => mixDen β y u * (lineEn β u A).toReal * lineW u ^ 2) := by
    refine H.mono' (H.aestronglyMeasurable.mul (mw.pow_const 2).aestronglyMeasurable) (ae_of_all _ fun u => ?_)
    have w0 := lineW_nonneg u
    have h1 : 0 ≤ mixDen β y u * (lineEn β u A).toReal := mul_nonneg (p u) ENNReal.toReal_nonneg
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right h1 (pow_le_one₀ w0 (lineW_le_one u))
  refine ⟨i, ?_⟩
  have e : 2 * lineM * wConst * y ^ (1 - β) = ∫ u : ℝ, 2 * lineM * (y ^ (1 - β) * wFun |u|) := by
    rw [integral_const_mul, integral_const_mul, wConst]; ring
  rw [e]
  refine integral_mono_ae i ((integrable_wFun.const_mul _).const_mul _) ?_
  have : ∀ᵐ u : ℝ, u ≠ 0 := by rw [ae_iff]; simp
  filter_upwards [this] with u hu
  have h1 := mixDen_mul_le hβ hβ1 hy hu
  have h2 := (B u).2.2.1
  have h3 : 0 ≤ mixDen β y u * lineW u ^ 2 := mul_nonneg (p u) (sq_nonneg _)
  calc _ = (lineEn β u A).toReal * (mixDen β y u * lineW u ^ 2) := by ring
    _ ≤ 2 * lineM * (mixDen β y u * lineW u ^ 2) := mul_le_mul_of_nonneg_right h2 h3
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by have := lineM_nonneg; positivity)

omit [Fintype ι] in
lemma dil_wulff (r : ℝ) : dil (wulff w c) r = wulff w fun i => c i + r := by
  rw [← smul_wulff]; ext x
  rw [mem_smul_set_iff_inv_smul_mem₀ (Real.exp_pos r).ne', ← Real.exp_neg]; rfl

omit [Fintype ι] in
lemma sand_line {c' : ι → ℝ} (h : ∀ i, |c' i - c i| ≤ t) : Sand (wulff w c) (wulff w c') t where
  meas := isClosed_wulff.measurableSet
  lower := by rw [dil_wulff]; exact wulff_mono fun i => by have := (abs_le.1 (h i)).1; linarith
  upper := by rw [dil_wulff]; exact wulff_mono fun i => by have := (abs_le.1 (h i)).2; linarith

lemma volume_dil (r : ℝ) : volume.real (dil A r) = Real.exp (2 * r) * volume.real A := by
  have := setIntegral_dil (K := A) (fun _ => (1 : ℝ)) r
  simpa using this

end InverseConstants
