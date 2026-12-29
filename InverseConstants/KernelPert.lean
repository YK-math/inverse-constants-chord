/-
Copyright (c) 2026 YK-math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: YK-math
-/
module

public import InverseConstants.KernelLayer

@[expose] public section

/-!
# Double integrals of singular kernels over nearby bodies

For a kernel with a weak singularity, the double integral over a body between two dilates of `P` is compared with the
double integral over `P`, up to the square of the thickness of the layer.
-/

open Set Filter Topology MeasureTheory
open scoped ENNReal Pointwise

namespace InverseConstants

/-- An even nonnegative kernel with a singularity of order at most one half. -/
structure Ker (f : Plane → ℝ) (C : ℝ) : Prop where
  meas : Measurable f
  nonneg : ∀ v, 0 ≤ f v
  even : ∀ v, f (-v) = f v
  le : ∀ v, f v ≤ C * ‖v‖ ^ ((5 / 2 : ℝ) - 3)
  diff : ∀ v w, |f v - f w| ≤ C * ‖v - w‖ * (‖v‖ ^ ((3 / 2 : ℝ) - 3) + ‖w‖ ^ ((3 / 2 : ℝ) - 3))

/-- The potential of a set. -/
noncomputable def pot (h : Plane → ℝ) (A : Set Plane) (x : Plane) : ℝ := ∫ y in A, h (x - y)

/-- The body `Q` lies between the dilates of `P` by the factors `exp (-ε)` and `exp ε`. -/
structure Sand (P Q : Set Plane) (ε : ℝ) : Prop where
  meas : MeasurableSet Q
  lower : dil P (-ε) ⊆ Q
  upper : Q ⊆ dil P ε

/-- The layer between the two dilates. -/
def layer (P : Set Plane) (ε : ℝ) : Set Plane := dil P ε \ dil P (-ε)

/-- The volume of the disk of radius `4`. -/
noncomputable def ballVol : ℝ := (volume (Metric.closedBall (0 : Plane) 4)).toReal

variable {f h : Plane → ℝ} {C c ε : ℝ} {P Q A B S : Set Plane} {x : Plane}

lemma ballVol_nonneg : 0 ≤ ballVol := ENNReal.toReal_nonneg

lemma real_volume_le (hA4 : ∀ y ∈ A, ‖y‖ ≤ 4) : (volume A).toReal ≤ ballVol :=
  ENNReal.toReal_mono (measure_closedBall_lt_top).ne (measure_mono fun y hy => mem_closedBall_zero_iff.2 (hA4 y hy))

lemma volume_lt_top (hA4 : ∀ y ∈ A, ‖y‖ ≤ 4) : volume A < ∞ :=
  (measure_mono fun y hy => mem_closedBall_zero_iff.2 (hA4 y hy)).trans_lt (measure_closedBall_lt_top (x := (0 : Plane)) (r := 4))

/-- A kernel bounded by the model singularity is integrable. -/
lemma integrableOn_pot (hm : Measurable h) (hh : ∀ v, |h v| ≤ c * ‖v‖ ^ ((5 / 2 : ℝ) - 3)) (hA : MeasurableSet A)
    (hA4 : ∀ y ∈ A, ‖y‖ ≤ 4) (hx : ‖x‖ ≤ 4) : IntegrableOn (fun y => h (x - y)) A := by
  refine Integrable.mono' ((integrableOn_kernel (q := 5 / 2) (by norm_num) hA hA4 hx).1.const_mul c)
    (hm.comp (measurable_const.sub measurable_id)).aestronglyMeasurable (ae_of_all _ fun y => ?_)
  exact hh _

lemma abs_pot_le (hm : Measurable h) (hh : ∀ v, |h v| ≤ c * ‖v‖ ^ ((5 / 2 : ℝ) - 3)) (hc : 0 ≤ c) (hA : MeasurableSet A)
    (hA4 : ∀ y ∈ A, ‖y‖ ≤ 4) (hx : ‖x‖ ≤ 4) : |pot h A x| ≤ c * ballInt (5 / 2) := by
  obtain ⟨i, hi⟩ := integrableOn_kernel (q := 5 / 2) (by norm_num) hA hA4 hx
  refine (abs_integral_le_integral_abs).trans ?_
  calc _ ≤ ∫ y in A, c * ‖x - y‖ ^ ((5 / 2 : ℝ) - 3) := by
        exact integral_mono (integrableOn_pot hm hh hA hA4 hx).abs (i.const_mul c) fun y => hh _
    _ ≤ _ := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hi hc

lemma measurable_pot (hm : Measurable h) (A : Set Plane) : Measurable (pot h A) := by
  have : StronglyMeasurable (Function.uncurry fun x y : Plane => h (x - y)) :=
    (hm.comp (measurable_fst.sub measurable_snd)).stronglyMeasurable
  exact (this.integral_prod_right (ν := volume.restrict A)).measurable

lemma integrableOn_pot' (hm : Measurable h) (hh : ∀ v, |h v| ≤ c * ‖v‖ ^ ((5 / 2 : ℝ) - 3)) (hc : 0 ≤ c) (hA : MeasurableSet A)
    (hA4 : ∀ y ∈ A, ‖y‖ ≤ 4) (hB : MeasurableSet B) (hB4 : ∀ y ∈ B, ‖y‖ ≤ 4) : IntegrableOn (pot h A) B := by
  refine IntegrableOn.of_bound (volume_lt_top hB4) (measurable_pot hm A).aestronglyMeasurable (c * ballInt (5 / 2)) ?_
  filter_upwards [ae_restrict_mem hB] with y hy using abs_pot_le hm hh hc hA hA4 (hB4 y hy)

/-- Integrals over two sets differ at most by the integral over a set containing the symmetric difference. -/
lemma abs_setIntegral_sub_le {g : Plane → ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B) (hS : MeasurableSet S)
    (hAB : A \ B ⊆ S) (hBA : B \ A ⊆ S) (gA : IntegrableOn g A) (gB : IntegrableOn g B) (gS : IntegrableOn g S) :
    |(∫ y in A, g y) - ∫ y in B, g y| ≤ ∫ y in S, |g y| := by
  rw [← integral_indicator hA, ← integral_indicator hB, ← integral_indicator hS,
    ← integral_sub ((integrable_indicator_iff hA).2 gA) ((integrable_indicator_iff hB).2 gB)]
  refine abs_integral_le_integral_abs.trans (integral_mono
    (((integrable_indicator_iff hA).2 gA).sub ((integrable_indicator_iff hB).2 gB)).abs ((integrable_indicator_iff hS).2 gS.abs) fun y => ?_)
  by_cases a : y ∈ A <;> by_cases b : y ∈ B
  · simpa [a, b] using indicator_nonneg (fun _ _ => abs_nonneg _) y
  · simp [a, b, hAB ⟨a, b⟩]
  · simp [a, b, hBA ⟨b, a⟩]
  · simpa [a, b] using indicator_nonneg (fun _ _ => abs_nonneg _) y

/-- The constant of the thin layer. -/
noncomputable def layerConst : ℝ := 9 * ballInt (5 / 2) + 64 * ballInt (3 / 2)

lemma layerConst_nonneg : 0 ≤ layerConst := by
  have := ballInt_nonneg (5 / 2)
  have := ballInt_nonneg (3 / 2)
  unfold layerConst; positivity

section layers

variable (hP : MeasurableSet P) (hP2 : ∀ y ∈ P, ‖y‖ ≤ 2) (hs : dil P (-ε) ⊆ dil P ε) (hε : 0 ≤ ε) (hε1 : ε ≤ 5 / 8)
include hP hP2 hs hε hε1

lemma layer_pot_le (hm : Measurable h) (hh : ∀ v, |h v| ≤ c * ‖v‖ ^ ((5 / 2 : ℝ) - 3)) (hc : 0 ≤ c) (hx : ‖x‖ ≤ 4) :
    ∫ y in layer P ε, |h (x - y)| ≤ c * layerConst * ε := by
  have n1 : ∀ y ∈ dil P ε, ‖y‖ ≤ 4 := fun y => norm_le_of_dil hP2 hε1
  have m1 := measurableSet_dil hP ε
  have m2 := measurableSet_dil hP (-ε)
  have i := (integrableOn_kernel (q := 5 / 2) (by norm_num) m1 n1 hx).1
  have hl := layer_le hP hP2 hx hε hε1
  rw [← setIntegral_sdiff m2 i hs] at hl
  have i2 : IntegrableOn (fun y => ‖x - y‖ ^ ((5 / 2 : ℝ) - 3)) (layer P ε) := i.mono_set sdiff_subset
  calc _ ≤ ∫ y in layer P ε, c * ‖x - y‖ ^ ((5 / 2 : ℝ) - 3) :=
        integral_mono ((integrableOn_pot hm hh m1 n1 hx).mono_set sdiff_subset).abs (i2.const_mul c) fun y => hh _
    _ ≤ _ := by rw [integral_const_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left hl hc

lemma volume_layer_le : (volume (layer P ε)).toReal ≤ 9 * ballVol * ε := by
  have n1 : ∀ y ∈ dil P ε, ‖y‖ ≤ 4 := fun y => norm_le_of_dil hP2 hε1
  have h1 := setIntegral_dil (K := P) (fun _ => (1 : ℝ)) ε
  have h2 := setIntegral_dil (K := P) (fun _ => (1 : ℝ)) (-ε)
  simp only [integral_const, smul_eq_mul, mul_one, Measure.real, Measure.restrict_apply_univ] at h1 h2
  have h3 : (volume (layer P ε)).toReal = (volume (dil P ε)).toReal - (volume (dil P (-ε))).toReal := by
    rw [layer, measure_sdiff hs (measurableSet_dil hP _).nullMeasurableSet (volume_lt_top fun y hy => n1 y (hs hy)).ne,
      ENNReal.toReal_sub_of_le (measure_mono hs) (volume_lt_top n1).ne]
  have h4 := real_volume_le (A := P) fun y hy => (hP2 y hy).trans (by norm_num)
  have h5 : 0 ≤ (volume P).toReal := ENNReal.toReal_nonneg
  have hE1 : 1 ≤ Real.exp ε := Real.one_le_exp hε
  have hE2 : Real.exp ε ≤ 1 + 2 * ε := by
    have := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := ε) (by rw [abs_of_nonneg hε]; linarith))).2
    nlinarith
  have hE3 : 1 - ε ≤ Real.exp (-ε) := by linarith [Real.add_one_le_exp (-ε)]
  have s1 : Real.exp (2 * ε) = Real.exp ε ^ 2 := by rw [← Real.exp_natCast_mul]; norm_num
  have s2 : Real.exp (2 * -ε) = Real.exp (-ε) ^ 2 := by rw [← Real.exp_natCast_mul]; norm_num
  have t1 : Real.exp ε ^ 2 - Real.exp (-ε) ^ 2 ≤ 9 * ε := by nlinarith
  rw [h3, h1, h2, s1, s2]
  calc _ = (Real.exp ε ^ 2 - Real.exp (-ε) ^ 2) * (volume P).toReal := by ring
    _ ≤ 9 * ε * (volume P).toReal := mul_le_mul_of_nonneg_right t1 h5
    _ ≤ 9 * ε * ballVol := mul_le_mul_of_nonneg_left h4 (by linarith)
    _ = _ := by ring

variable (HQ : Sand P Q ε) (HP : Sand P P ε)
include HQ HP

lemma abs_pot_sub_le (hm : Measurable h) (hh : ∀ v, |h v| ≤ c * ‖v‖ ^ ((5 / 2 : ℝ) - 3)) (hc : 0 ≤ c) (hx : ‖x‖ ≤ 4) :
    |pot h Q x - pot h P x| ≤ c * layerConst * ε := by
  have n1 : ∀ y ∈ dil P ε, ‖y‖ ≤ 4 := fun y => norm_le_of_dil hP2 hε1
  have i := integrableOn_pot hm hh (measurableSet_dil hP ε) n1 hx
  refine (abs_setIntegral_sub_le (S := layer P ε) HQ.meas hP ((measurableSet_dil hP _).diff (measurableSet_dil hP _))
    (fun y hy => ⟨HQ.upper hy.1, fun h => hy.2 (HP.lower h)⟩) (fun y hy => ⟨HP.upper hy.1, fun h => hy.2 (HQ.lower h)⟩)
    (i.mono_set HQ.upper) (i.mono_set HP.upper) (i.mono_set sdiff_subset)).trans (layer_pot_le hP hP2 hs hε hε1 hm hh hc hx)

lemma abs_integral_sub_le {g : Plane → ℝ} {M : ℝ} (hg : Measurable g) (hM : ∀ x, ‖x‖ ≤ 4 → |g x| ≤ M) (hM0 : 0 ≤ M) :
    |(∫ x in Q, g x) - ∫ x in P, g x| ≤ M * (9 * ballVol * ε) := by
  have n1 : ∀ y ∈ dil P ε, ‖y‖ ≤ 4 := fun y => norm_le_of_dil hP2 hε1
  have mS : MeasurableSet (layer P ε) := (measurableSet_dil hP _).diff (measurableSet_dil hP _)
  have i : IntegrableOn g (dil P ε) := IntegrableOn.of_bound (volume_lt_top n1) hg.aestronglyMeasurable M (by
    filter_upwards [ae_restrict_mem (measurableSet_dil hP ε)] with y hy using hM y (n1 y hy))
  refine (abs_setIntegral_sub_le (S := layer P ε) HQ.meas hP mS
    (fun y hy => ⟨HQ.upper hy.1, fun h => hy.2 (HP.lower h)⟩) (fun y hy => ⟨HP.upper hy.1, fun h => hy.2 (HQ.lower h)⟩)
    (i.mono_set HQ.upper) (i.mono_set HP.upper) (i.mono_set sdiff_subset)).trans ?_
  have nS : ∀ y ∈ layer P ε, ‖y‖ ≤ 4 := fun y hy => n1 y hy.1
  have fin : volume (layer P ε) ≠ ∞ := (volume_lt_top nS).ne
  calc _ ≤ ∫ y in layer P ε, M := setIntegral_mono_on (i.mono_set sdiff_subset).abs (integrableOn_const fin) mS fun y hy => hM y (n1 y hy.1)
    _ = M * (volume (layer P ε)).toReal := by rw [setIntegral_const, smul_eq_mul, mul_comm]; rfl
    _ ≤ _ := mul_le_mul_of_nonneg_left (volume_layer_le hP hP2 hs hε hε1) hM0

/-- **The error of the double integral for a small kernel.** -/
theorem abs_double_sub_le (hm : Measurable h) (hh : ∀ v, |h v| ≤ c * ‖v‖ ^ ((5 / 2 : ℝ) - 3)) (hc : 0 ≤ c) :
    |(∫ x in Q, pot h Q x) - ∫ x in P, pot h P x| ≤ c * (ballVol * (layerConst + 9 * ballInt (5 / 2))) * ε := by
  have n1 : ∀ y ∈ dil P ε, ‖y‖ ≤ 4 := fun y => norm_le_of_dil hP2 hε1
  have nQ : ∀ y ∈ Q, ‖y‖ ≤ 4 := fun y hy => n1 y (HQ.upper hy)
  have nP : ∀ y ∈ P, ‖y‖ ≤ 4 := fun y hy => n1 y (HP.upper hy)
  have J := ballInt_nonneg (5 / 2)
  have h1 := abs_integral_sub_le hP hP2 hs hε hε1 HQ HP (measurable_pot hm P)
    (fun x hx => abs_pot_le hm hh hc hP nP hx) (by positivity)
  have h2 : |(∫ x in Q, pot h Q x) - ∫ x in Q, pot h P x| ≤ ballVol * (c * layerConst * ε) := by
    rw [← integral_sub (integrableOn_pot' hm hh hc HQ.meas nQ HQ.meas nQ) (integrableOn_pot' hm hh hc hP nP HQ.meas nQ)]
    have h0 : 0 ≤ c * layerConst * ε := mul_nonneg (mul_nonneg hc layerConst_nonneg) hε
    have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Q) (f := fun x => pot h Q x - pot h P x) (volume_lt_top nQ)
      fun x hx => abs_pot_sub_le hP hP2 hs hε hε1 HQ HP hm hh hc (nQ x hx)
    refine this.trans ?_
    rw [mul_comm]; exact mul_le_mul_of_nonneg_right (real_volume_le nQ) h0
  calc _ ≤ |(∫ x in Q, pot h Q x) - ∫ x in Q, pot h P x| + |(∫ x in Q, pot h P x) - ∫ x in P, pot h P x| := abs_sub_le _ _ _
    _ ≤ _ := by linarith

/-- **The double integral over a nearby body** in terms of the potential of `P`. -/
theorem double_le (H : Ker f C) (hC : 0 ≤ C) :
    ∫ x in Q, pot f Q x ≤ 2 * (∫ x in Q, pot f P x) - (∫ x in P, pot f P x) + C * layerConst * (9 * ballVol) * ε ^ 2 := by
  have hh : ∀ v, |f v| ≤ C * ‖v‖ ^ ((5 / 2 : ℝ) - 3) := fun v => by rw [abs_of_nonneg (H.nonneg v)]; exact H.le v
  have n1 : ∀ y ∈ dil P ε, ‖y‖ ≤ 4 := fun y => norm_le_of_dil hP2 hε1
  have nQ : ∀ y ∈ Q, ‖y‖ ≤ 4 := fun y hy => n1 y (HQ.upper hy)
  have nP : ∀ y ∈ P, ‖y‖ ≤ 4 := fun y hy => n1 y (HP.upper hy)
  have h0 : 0 ≤ C * layerConst * ε := mul_nonneg (mul_nonneg hC layerConst_nonneg) hε
  have h1 := abs_integral_sub_le hP hP2 hs hε hε1 HQ HP (g := fun x => pot f Q x - pot f P x) ((measurable_pot H.meas Q).sub (measurable_pot H.meas P))
    (fun x hx => abs_pot_sub_le hP hP2 hs hε hε1 HQ HP H.meas hh hC hx) h0
  rw [integral_sub (integrableOn_pot' H.meas hh hC HQ.meas nQ HQ.meas nQ) (integrableOn_pot' H.meas hh hC hP nP HQ.meas nQ),
    integral_sub (integrableOn_pot' H.meas hh hC HQ.meas nQ hP nP) (integrableOn_pot' H.meas hh hC hP nP hP nP)] at h1
  have sym : ∫ x in P, pot f Q x = ∫ x in Q, pot f P x := by
    unfold pot
    rw [integral_integral_swap]
    · refine integral_congr_ae (ae_of_all _ fun x => integral_congr_ae (ae_of_all _ fun y => ?_))
      change f (y - x) = f (x - y)
      rw [← H.even, neg_sub]
    · have hm2 : Measurable (Function.uncurry fun x y : Plane => f (x - y)) := H.meas.comp (measurable_fst.sub measurable_snd)
      rw [integrable_prod_iff hm2.aestronglyMeasurable]
      refine ⟨?_, ?_⟩
      · filter_upwards [ae_restrict_mem hP] with x hx using integrableOn_pot H.meas hh HQ.meas nQ (nP x hx)
      · refine (integrableOn_pot' H.meas hh hC HQ.meas nQ hP nP).congr (ae_of_all _ fun x => ?_)
        exact integral_congr_ae (ae_of_all _ fun y => (abs_of_nonneg (H.nonneg _)).symm)
  rw [sym] at h1
  have := (abs_le.1 h1).2
  nlinarith

end layers

end InverseConstants
