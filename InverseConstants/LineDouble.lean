/-
Copyright (c) 2026 YK-math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: YK-math
-/
module

public import InverseConstants.LineProfile
public import InverseConstants.KernelPert

@[expose] public section

/-!
# Double integrals of integrable kernels

The double integral of a kernel changes by at most a multiple of `ε` when the domain moves between the dilates by the factors
`exp (-ε)` and `exp ε`. Only the integral of the kernel over a disk enters.
-/

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace InverseConstants

variable {k k' : Plane → ℝ} {A B L P Q : Set Plane} {ε : ℝ} {m m' : ℝ≥0∞}

/-- The double integral of a kernel. -/
noncomputable def dbi (k : Plane → ℝ) (A : Set Plane) : ℝ := ∫ p in A ×ˢ A, k (p.1 - p.2)

/-- The kernel is measurable and its integral over the disk of radius `8` is at most `m`. -/
structure KerBd (k : Plane → ℝ) (m : ℝ≥0∞) : Prop where
  meas : Measurable k
  le : ∫⁻ v in Metric.closedBall 0 8, ‖k v‖ₑ ≤ m
  fin : m < ∞

lemma sub_mem_eight {x y : Plane} (hx : ‖x‖ ≤ 4) (hy : ‖y‖ ≤ 4) : x - y ∈ Metric.closedBall (0 : Plane) 8 := by
  rw [mem_closedBall_zero_iff]; exact (norm_sub_le _ _).trans (by linarith)

lemma lintegral_sub_left_le {f : Plane → ℝ≥0∞} (hf : Measurable f) (hA4 : ∀ y ∈ A, ‖y‖ ≤ 4) {x : Plane} (hx : ‖x‖ ≤ 4) :
    ∫⁻ y in A, f (x - y) ≤ ∫⁻ v in Metric.closedBall 0 8, f v := by
  rw [← (Measure.measurePreserving_sub_left (volume : Measure Plane) x).setLIntegral_comp_preimage Metric.isClosed_closedBall.measurableSet hf]
  exact lintegral_mono_set fun y hy => sub_mem_eight hx (hA4 y hy)

lemma lintegral_sub_right_le {f : Plane → ℝ≥0∞} (hf : Measurable f) (hA4 : ∀ y ∈ A, ‖y‖ ≤ 4) {x : Plane} (hx : ‖x‖ ≤ 4) :
    ∫⁻ y in A, f (y - x) ≤ ∫⁻ v in Metric.closedBall 0 8, f v := by
  rw [← (measurePreserving_sub_right (volume : Measure Plane) x).setLIntegral_comp_preimage Metric.isClosed_closedBall.measurableSet hf]
  exact lintegral_mono_set fun y hy => sub_mem_eight (hA4 y hy) hx

namespace KerBd

variable (H : KerBd k m)
include H

lemma measurable_pair : Measurable fun p : Plane × Plane => k (p.1 - p.2) := H.meas.comp (by fun_prop)

lemma lintegral_le (hB4 : ∀ y ∈ B, ‖y‖ ≤ 4) (hL : MeasurableSet L) (hL4 : ∀ y ∈ L, ‖y‖ ≤ 4) :
    ∫⁻ p in L ×ˢ B, ‖k (p.1 - p.2)‖ₑ ≤ m * volume L ∧ ∫⁻ p in B ×ˢ L, ‖k (p.1 - p.2)‖ₑ ≤ m * volume L := by
  have mm := H.measurable_pair.eNorm
  constructor
  · rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _ mm.aemeasurable, ← setLIntegral_const]
    exact setLIntegral_mono' hL fun x hx => (lintegral_sub_left_le H.meas.eNorm hB4 (hL4 x hx)).trans H.le
  · rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod_symm _ mm.aemeasurable, ← setLIntegral_const]
    exact setLIntegral_mono' hL fun x hx => (lintegral_sub_right_le H.meas.eNorm hB4 (hL4 x hx)).trans H.le

lemma integrableOn (hA : MeasurableSet A) (hA4 : ∀ y ∈ A, ‖y‖ ≤ 4) : IntegrableOn (fun p : Plane × Plane => k (p.1 - p.2)) (A ×ˢ A) :=
  ⟨H.measurable_pair.aestronglyMeasurable, lt_of_le_of_lt (H.lintegral_le hA4 hA hA4).1 (ENNReal.mul_lt_top H.fin (volume_lt_top hA4))⟩

lemma abs_dbi_le (hA : MeasurableSet A) (hA4 : ∀ y ∈ A, ‖y‖ ≤ 4) : |dbi k A| ≤ m.toReal * ballVol := by
  have h1 := (H.lintegral_le hA4 hA hA4).1
  have h2 : |dbi k A| ≤ (∫⁻ p in A ×ˢ A, ‖k (p.1 - p.2)‖ₑ).toReal := by
    have := norm_integral_le_lintegral_norm (μ := volume.restrict (A ×ˢ A)) fun p : Plane × Plane => k (p.1 - p.2)
    simp only [ofReal_norm] at this
    rwa [Real.norm_eq_abs] at this
  refine h2.trans ((ENNReal.toReal_mono (ENNReal.mul_ne_top H.fin.ne (volume_lt_top hA4).ne) h1).trans ?_)
  rw [ENNReal.toReal_mul]
  exact mul_le_mul_of_nonneg_left (real_volume_le hA4) ENNReal.toReal_nonneg

/-- **The double integral is Lipschitz under perturbations of the domain.** -/
theorem abs_dbi_sub_le (hP : MeasurableSet P) (hP2 : ∀ y ∈ P, ‖y‖ ≤ 2) (hs : dil P (-ε) ⊆ dil P ε) (hε : 0 ≤ ε) (hε1 : ε ≤ 5 / 8)
    (HQ : Sand P Q ε) (HP : Sand P P ε) : |dbi k Q - dbi k P| ≤ 18 * m.toReal * ballVol * ε := by
  set B := dil P ε with hB
  set L := layer P ε with hL
  have n1 : ∀ y ∈ B, ‖y‖ ≤ 4 := fun y => norm_le_of_dil hP2 hε1
  have mB : MeasurableSet B := measurableSet_dil hP ε
  have mL : MeasurableSet L := mB.diff (measurableSet_dil hP (-ε))
  have nL : ∀ y ∈ L, ‖y‖ ≤ 4 := fun y hy => n1 y hy.1
  have iB := H.integrableOn mB n1
  have cover : ∀ {X Y : Set Plane}, Sand P X ε → Sand P Y ε → (X ×ˢ X) \ (Y ×ˢ Y) ⊆ (L ×ˢ B) ∪ (B ×ˢ L) := by
    rintro X Y HX HY ⟨x, y⟩ ⟨⟨hx, hy⟩, h⟩
    by_cases h1 : x ∈ Y
    · exact Or.inr ⟨HX.upper hx, HX.upper hy, fun h2 => h ⟨h1, HY.lower h2⟩⟩
    · exact Or.inl ⟨⟨HX.upper hx, fun h2 => h1 (HY.lower h2)⟩, HX.upper hy⟩
  have hSB : (L ×ˢ B) ∪ (B ×ˢ L) ⊆ B ×ˢ B :=
    union_subset (prod_mono (fun x hx => hx.1) subset_rfl) (prod_mono subset_rfl fun x hx => hx.1)
  have mS : MeasurableSet ((L ×ˢ B) ∪ (B ×ˢ L)) := (mL.prod mB).union (mB.prod mL)
  set S := (L ×ˢ B) ∪ (B ×ˢ L) with hS
  have mQ := HQ.meas.prod HQ.meas
  have mP := hP.prod hP
  have gQ := iB.mono_set (prod_mono HQ.upper HQ.upper)
  have gP := iB.mono_set (prod_mono HP.upper HP.upper)
  have gS := iB.mono_set hSB
  have h1 : |dbi k Q - dbi k P| ≤ ∫ p in S, |k (p.1 - p.2)| := by
    rw [dbi, dbi, ← integral_indicator mQ, ← integral_indicator mP, ← integral_indicator mS,
      ← integral_sub ((integrable_indicator_iff mQ).2 gQ) ((integrable_indicator_iff mP).2 gP)]
    refine abs_integral_le_integral_abs.trans (integral_mono
      (((integrable_indicator_iff mQ).2 gQ).sub ((integrable_indicator_iff mP).2 gP)).abs ((integrable_indicator_iff mS).2 gS.abs) fun y => ?_)
    by_cases a : y ∈ Q ×ˢ Q <;> by_cases b : y ∈ P ×ˢ P
    · simpa only [indicator_of_mem a, indicator_of_mem b, sub_self, abs_zero] using indicator_nonneg (fun _ _ => abs_nonneg _) y
    · simp only [indicator_of_mem a, indicator_of_notMem b, sub_zero, indicator_of_mem (cover HQ HP ⟨a, b⟩), le_refl]
    · simp only [indicator_of_mem b, indicator_of_notMem a, zero_sub, abs_neg, indicator_of_mem (cover HP HQ ⟨b, a⟩), le_refl]
    · simpa only [indicator_of_notMem a, indicator_of_notMem b, sub_self, abs_zero] using indicator_nonneg (fun _ _ => abs_nonneg _) y
  have h2 := H.lintegral_le n1 mL nL
  have h3 : ∫⁻ p in S, ‖k (p.1 - p.2)‖ₑ ≤ 2 * (m * volume L) := by
    rw [two_mul]; exact (lintegral_union_le _ _ _).trans (add_le_add h2.1 h2.2)
  have fL := volume_lt_top nL
  have h4 : ∫ p in S, |k (p.1 - p.2)| = (∫⁻ p in S, ‖k (p.1 - p.2)‖ₑ).toReal := by
    rw [← integral_norm_eq_lintegral_eNorm gS.aestronglyMeasurable]; rfl
  have h5 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.mul_ne_top H.fin.ne fL.ne)) h3
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofNat] at h5
  have h6 := volume_layer_le hP hP2 hs hε hε1
  have h7 : 0 ≤ m.toReal := ENNReal.toReal_nonneg
  rw [h4] at h1
  calc _ ≤ 2 * (m.toReal * (volume L).toReal) := h1.trans h5
    _ ≤ 2 * (m.toReal * (9 * ballVol * ε)) := by gcongr
    _ = _ := by ring

end KerBd

lemma dbi_sub (H : KerBd k m) (H' : KerBd k' m') (hA : MeasurableSet A) (hA4 : ∀ y ∈ A, ‖y‖ ≤ 4) :
    dbi (fun v => k v - k' v) A = dbi k A - dbi k' A := integral_sub (H.integrableOn hA hA4) (H'.integrableOn hA hA4)

lemma dbi_one (A : Set Plane) : dbi (fun _ => 1) A = volume.real A ^ 2 := by
  rw [dbi, setIntegral_const, smul_eq_mul, mul_one, Measure.real, Measure.volume_eq_prod, Measure.prod_prod, ENNReal.toReal_mul, sq]; rfl

end InverseConstants
