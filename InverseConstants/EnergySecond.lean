/-
Copyright (c) 2026 YK-math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: YK-math
-/
module

public import InverseConstants.LogCompare

@[expose] public section

/-!
# The second difference of the energy of a body close to a square
-/

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace InverseConstants

variable {a b c m M D t β s C : ℝ} {v w : Plane} {ι : Type} [Fintype ι] {p q y : ι → ℝ}

lemma dil_unitSq_mono {r r' : ℝ} (h : r ≤ r') : dil unitSq r ⊆ dil unitSq r' := fun x hx => by
  have e : ∀ r i, |(Real.exp (-r) • x) i| = Real.exp (-r) * |x i| := fun r i => by
    rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
  have h1 : Real.exp (-r') ≤ Real.exp (-r) := Real.exp_le_exp.2 (by linarith)
  have hx' : |(Real.exp (-r) • x) 0| ≤ 1 ∧ |(Real.exp (-r) • x) 1| ≤ 1 := hx
  show |(Real.exp (-r') • x) 0| ≤ 1 ∧ |(Real.exp (-r') • x) 1| ≤ 1
  rw [e, e] at hx' ⊢
  exact ⟨(mul_le_mul_of_nonneg_right h1 (abs_nonneg _)).trans hx'.1, (mul_le_mul_of_nonneg_right h1 (abs_nonneg _)).trans hx'.2⟩

lemma sand_unitSq_self {ε : ℝ} (hε : 0 ≤ ε) : Sand unitSq unitSq ε where
  meas := measurableSet_unitSq
  lower := (dil_unitSq_mono (neg_nonpos.2 hε)).trans (dil_zero _).subset
  upper := (dil_zero unitSq).symm.subset.trans (dil_unitSq_mono hε)

omit [Fintype ι] in
lemma Near.cell_subset (H : Near p q y s) : pcell p q (fun _ => 1) ⊆ unitSq := fun x hx => by
  obtain ⟨i, hi, hi', -⟩ := H.first
  obtain ⟨j, hj, hj', -⟩ := H.second
  have h1 := hx i
  have h2 := hx j
  rw [hi, hi', one_mul, zero_mul, add_zero] at h1
  rw [hj, hj', one_mul, zero_mul, zero_add] at h2
  exact ⟨h1, h2⟩

omit [Fintype ι] in
lemma Near.sand_unitSq (H : Near p q y s) : Sand unitSq (pcell p q fun _ => 1) (8 * s) where
  meas := (isClosed_cell p q _).measurableSet
  lower x hx k := by
    have hx' : |(Real.exp (- -(8 * s)) • x) 0| ≤ 1 ∧ |(Real.exp (- -(8 * s)) • x) 1| ≤ 1 := hx
    have hE := Real.exp_pos (8 * s)
    have e : ∀ i, |(Real.exp (- -(8 * s)) • x) i| = Real.exp (8 * s) * |x i| := fun i => by
      rw [neg_neg, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hE]
    rw [e, e] at hx'
    have h1 : 1 + 8 * s ≤ Real.exp (8 * s) := by linarith [Real.add_one_le_exp (8 * s)]
    have h2 : |p k * x 0 + q k * x 1| ≤ |p k| * |x 0| + |q k| * |x 1| := by rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
    have h3 := mul_le_mul_of_nonneg_left hx'.1 (abs_nonneg (p k))
    have h4 := mul_le_mul_of_nonneg_left hx'.2 (abs_nonneg (q k))
    have h5 := H.sum_le k
    have h6 := mul_le_mul_of_nonneg_left h2 hE.le
    show |p k * x 0 + q k * x 1| ≤ 1
    refine le_of_mul_le_mul_left ?_ hE
    linarith
  upper := H.cell_subset.trans ((dil_zero unitSq).symm.subset.trans (dil_unitSq_mono (by linarith [H.pos])))

lemma measurable_sdiff {f : Plane → ℝ} (hf : Measurable f) (t : ℝ) : Measurable (sdiff f t) := by
  unfold sdiff
  exact ((hf.comp (continuous_stretch t).measurable).add (hf.comp (continuous_stretch (-t)).measurable)).sub (hf.const_mul 2)

lemma dbl_congr {f g : Plane → ℝ} {A : Set Plane} (hA : MeasurableSet A) (hA4 : ∀ y ∈ A, ‖y‖ ≤ 4) (h : ∀ v, ‖v‖ ≤ 8 → f v = g v) :
    dbl f A = dbl g A :=
  setIntegral_congr_fun hA fun x hx => setIntegral_congr_fun hA fun y hy => h _ (sub_mem_ball (hA4 x hx) (hA4 y hy))

lemma dbl_mono {f g : Plane → ℝ} {A : Set Plane} {k k' : ℝ} (hA : MeasurableSet A) (hA4 : ∀ y ∈ A, ‖y‖ ≤ 4) (mf : Measurable f) (mg : Measurable g)
    (hk : 0 ≤ k) (hk' : 0 ≤ k') (hf : ∀ v, |f v| ≤ k * ‖v‖ ^ ((5 / 2 : ℝ) - 3)) (hg : ∀ v, |g v| ≤ k' * ‖v‖ ^ ((5 / 2 : ℝ) - 3)) (h : ∀ v, f v ≤ g v) :
    dbl f A ≤ dbl g A :=
  setIntegral_mono_on (integrableOn_pot' mf hf hk hA hA4 hA hA4) (integrableOn_pot' mg hg hk' hA hA4 hA hA4) hA fun x hx =>
    setIntegral_mono_on (integrableOn_pot mf hf hA hA4 (hA4 x hx)) (integrableOn_pot mg hg hA hA4 (hA4 x hx)) hA fun _ _ => h _

lemma abs_dbl_le {f : Plane → ℝ} {A : Set Plane} {k : ℝ} (hA : MeasurableSet A) (hA4 : ∀ y ∈ A, ‖y‖ ≤ 4) (mf : Measurable f)
    (hk : 0 ≤ k) (hf : ∀ v, |f v| ≤ k * ‖v‖ ^ ((5 / 2 : ℝ) - 3)) : |dbl f A| ≤ k * ballInt (5 / 2) * ballVol := by
  have h := norm_setIntegral_le_of_norm_le_const (volume_lt_top hA4) (f := pot f A) (C := k * ballInt (5 / 2)) fun x hx => by
    rw [Real.norm_eq_abs]; exact abs_pot_le mf hf hk hA hA4 (hA4 x hx)
  rw [Real.norm_eq_abs] at h
  exact h.trans (mul_le_mul_of_nonneg_left (real_volume_le hA4) (mul_nonneg hk (ballInt_nonneg _)))

/-- The constant of the energy estimate. -/
noncomputable def energyConst (m M D : ℝ) : ℝ :=
  secConst * kerConst (2 * √D) m M + 8 * (logConst m M * (ballVol * (layerConst + 9 * ballInt (5 / 2)))) + cmpConst m M D * ballInt (5 / 2) * ballVol

lemma logConst_nonneg (_F : Frm a b c m M) : 0 ≤ logConst m M := by unfold logConst; positivity

lemma cmpConst_nonneg (F : Frm a b c m M) (hD : 1 ≤ D) : 0 ≤ cmpConst m M D := by
  have := kerConst_nonneg (k := 2 * √D) (by positivity) F
  have := Real.log_nonneg hD
  unfold cmpConst; positivity

/-- **The second difference of the energy of the truncated power of a body close to a square.** -/
theorem Near.dbl_pow_second (H : Near p q y s) (hs : 64 * s ≤ 5) (F : Frm a b c m M) (hD : 1 ≤ D) (hDM : 16 * M ≤ D) (hβ : 0 < β)
    (hβ1 : β ≤ 1 / 2) (ht0 : 0 ≤ t) (hts : t ≤ s) (h : 16 * (M / m) ^ 2 * t ≤ 1) :
    dbl (powKer β D a b c) (pcell p q fun k => Real.exp (t * y k)) + dbl (powKer β D a b c) (pcell p q fun k => Real.exp (-t * y k)) -
      2 * dbl (powKer β D a b c) (pcell p q fun _ => 1) ≤
      -(16 / Real.pi * (dirInt (a / c) (b / c) t).toReal) + energyConst m M D * (s + β) * t ^ 2 := by
  have hat : |t| = t := abs_of_nonneg ht0
  have h' : 16 * (M / m) ^ 2 * |t| ≤ 1 := by rwa [hat]
  have ht8 : |t| ≤ 1 / 8 := by nlinarith [one_le_pow₀ (n := 2) F.one_le_ratio, abs_nonneg t]
  have hD0 : 0 < D := by linarith
  have hsp := H.pos
  have hC := kerConst_nonneg (k := 2 * √D) (by positivity) F
  have hL := logConst_nonneg F
  have hK := cmpConst_nonneg F hD
  have t2 := sq_nonneg t
  have B0 := ballInt_nonneg (5 / 2)
  have V0 := ballVol_nonneg
  have L0 := layerConst_nonneg
  have S0 := secConst_nonneg
  have Kp := ker_trKer (prof_pow hD hβ hβ1) F
  have Kl := ker_trKer (prof_log hD0) F
  set P := pcell p q fun _ => (1 : ℝ) with hP
  have mP : MeasurableSet P := (isClosed_cell p q _).measurableSet
  have hP2 : ∀ y ∈ P, ‖y‖ ≤ 2 := fun y hy => norm_le_of_unitSq (H.cell_subset hy)
  have hP4 : ∀ y ∈ P, ‖y‖ ≤ 4 := fun y hy => (hP2 y hy).trans (by norm_num)
  have hR2 : ∀ y ∈ unitSq, ‖y‖ ≤ 2 := fun y hy => norm_le_of_unitSq hy
  have hR4 : ∀ y ∈ unitSq, ‖y‖ ≤ 4 := fun y hy => (hR2 y hy).trans (by norm_num)
  have e1 := H.dbl_second (t := t) (by rwa [hat]) Kp hC
  -- the truncated second differences
  set B : Set Plane := Metric.closedBall 0 8 with hB
  have mB : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  set g : Plane → ℝ := B.indicator (sdiff (logKer D a b c) t) with hg
  set f : Plane → ℝ := B.indicator (sdiff (powKer β D a b c) t) with hf
  set r : Plane → ℝ := fun v => β * (cmpConst m M D * t ^ 2) * ‖v‖ ^ ((5 / 2 : ℝ) - 3) with hr
  have z0 : ∀ v : Plane, 0 ≤ ‖v‖ ^ ((5 / 2 : ℝ) - 3) := fun v => Real.rpow_nonneg (norm_nonneg _) _
  have mg : Measurable g := (measurable_sdiff Kl.meas t).indicator mB
  have mf : Measurable f := (measurable_sdiff Kp.meas t).indicator mB
  have mr : Measurable r := by simp only [hr]; fun_prop
  have memB : ∀ v : Plane, v ∈ B ↔ ‖v‖ ≤ 8 := fun v => by rw [hB, mem_closedBall_zero_iff]
  have bg : ∀ v, |g v| ≤ logConst m M * t ^ 2 * ‖v‖ ^ ((5 / 2 : ℝ) - 3) := fun v => by
    by_cases hv : v ∈ B
    · rw [hg, indicator_of_mem hv]; exact abs_sdiff_logKer_le F hDM ((memB v).1 hv) h'
    · rw [hg, indicator_of_notMem hv, abs_zero]; exact mul_nonneg (by positivity) (z0 v)
  have br : ∀ v, |r v| ≤ β * (cmpConst m M D * t ^ 2) * ‖v‖ ^ ((5 / 2 : ℝ) - 3) := fun v => by
    rw [abs_of_nonneg (mul_nonneg (by positivity) (z0 v))]
  have bf : ∀ v, |f v| ≤ 6 * kerConst (2 * √D) m M * ‖v‖ ^ ((5 / 2 : ℝ) - 3) := fun v => by
    by_cases hv : v ∈ B
    · rw [hf, indicator_of_mem hv, sdiff]
      have b1 := Kp.abs_stretch_sub_le hC ht8 v
      have b2 := Kp.abs_stretch_sub_le hC (t := -t) (by rwa [abs_neg]) v
      rw [abs_neg] at b2
      have k1 : 8 * kerConst (2 * √D) m M * |t| * ‖v‖ ^ ((5 / 2 : ℝ) - 3) ≤ kerConst (2 * √D) m M * ‖v‖ ^ ((5 / 2 : ℝ) - 3) :=
        mul_le_mul_of_nonneg_right (by nlinarith) (z0 v)
      have b3 := abs_add_le (powKer β D a b c (stretch t v) - powKer β D a b c v) (powKer β D a b c (stretch (-t) v) - powKer β D a b c v)
      have k2 : 0 ≤ kerConst (2 * √D) m M * ‖v‖ ^ ((5 / 2 : ℝ) - 3) := mul_nonneg hC (z0 v)
      have b1' : |powKer β D a b c (stretch t v) - powKer β D a b c v| ≤ _ := b1
      have b2' : |powKer β D a b c (stretch (-t) v) - powKer β D a b c v| ≤ _ := b2
      rw [show powKer β D a b c (stretch t v) + powKer β D a b c (stretch (-t) v) - 2 * powKer β D a b c v =
        (powKer β D a b c (stretch t v) - powKer β D a b c v) + (powKer β D a b c (stretch (-t) v) - powKer β D a b c v) by ring]
      linarith
    · rw [hf, indicator_of_notMem hv, abs_zero]; exact mul_nonneg (by positivity) (z0 v)
  have hfg : ∀ v, f v ≤ g v + r v := fun v => by
    by_cases hv : v ∈ B
    · rw [hf, hg, indicator_of_mem hv, indicator_of_mem hv]; exact sdiff_powKer_le F hD hDM hβ hβ1 ((memB v).1 hv) h'
    · rw [hf, hg, indicator_of_notMem hv, indicator_of_notMem hv, zero_add]; exact mul_nonneg (by positivity) (z0 v)
  have bgr : ∀ v, |g v + r v| ≤ (logConst m M * t ^ 2 + β * (cmpConst m M D * t ^ 2)) * ‖v‖ ^ ((5 / 2 : ℝ) - 3) := fun v => by
    rw [add_mul]; exact (abs_add_le _ _).trans (add_le_add (bg v) (br v))
  have c1 : dbl (sdiff (powKer β D a b c) t) P = dbl f P := dbl_congr mP hP4 fun v hv => by rw [hf, indicator_of_mem ((memB v).2 hv)]
  have c2 : dbl (sdiff (logKer D a b c) t) unitSq = dbl g unitSq :=
    dbl_congr measurableSet_unitSq hR4 fun v hv => by rw [hg, indicator_of_mem ((memB v).2 hv)]
  have c3 : dbl f P ≤ dbl g P + dbl r P := by
    rw [← dbl_add mg bg (by positivity) mr br (by positivity) mP hP4]
    exact dbl_mono mP hP4 mf (mg.add mr) (by positivity) (by positivity) bf bgr hfg
  have c4 := (abs_le.1 (abs_dbl_le mP hP4 mr (by positivity) br)).2
  have c5 := (abs_le.1 (abs_double_sub_le measurableSet_unitSq hR2 (dil_unitSq_mono (by linarith : -(8 * s) ≤ 8 * s)) (by linarith) (by linarith)
    H.sand_unitSq (sand_unitSq_self (by linarith [H.pos])) mg bg (by positivity))).2
  have c6 := (dbl_log_square F ht0 (by rwa [hat] at ht8) hD hDM).2
  have c5' : dbl g P - dbl g unitSq ≤ logConst m M * t ^ 2 * (ballVol * (layerConst + 9 * ballInt (5 / 2))) * (8 * s) := c5
  have hpi := Real.pi_pos
  have c7 : dbl g unitSq = -(16 / Real.pi * (dirInt (a / c) (b / c) t).toReal) := by
    rw [← c2]; field_simp; linarith
  have e1' : _ ≤ dbl (sdiff (powKer β D a b c) t) P + secConst * kerConst (2 * √D) m M * s * t ^ 2 := e1
  rw [c1] at e1'
  have q1 : 0 ≤ secConst * kerConst (2 * √D) m M * β * t ^ 2 := by positivity
  have q2 : 0 ≤ 8 * (logConst m M * (ballVol * (layerConst + 9 * ballInt (5 / 2)))) * β * t ^ 2 := by positivity
  have q3 : 0 ≤ cmpConst m M D * ballInt (5 / 2) * ballVol * s * t ^ 2 := by positivity
  have fin : energyConst m M D * (s + β) * t ^ 2 =
      (secConst * kerConst (2 * √D) m M * s * t ^ 2 + logConst m M * t ^ 2 * (ballVol * (layerConst + 9 * ballInt (5 / 2))) * (8 * s) +
        β * (cmpConst m M D * t ^ 2) * ballInt (5 / 2) * ballVol) +
      (secConst * kerConst (2 * √D) m M * β * t ^ 2 + 8 * (logConst m M * (ballVol * (layerConst + 9 * ballInt (5 / 2)))) * β * t ^ 2 +
        cmpConst m M D * ballInt (5 / 2) * ballVol * s * t ^ 2) := by unfold energyConst; ring
  rw [fin]
  refine e1'.trans ?_
  linarith

end InverseConstants
