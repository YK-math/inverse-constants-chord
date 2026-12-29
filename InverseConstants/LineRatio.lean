/-
Copyright (c) 2026 YK-math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: YK-math
-/
module

public import InverseConstants.LineLog
public import InverseConstants.LineEnergy

@[expose] public section

/-!
# The logarithmic changes of the double integrals in different directions

The logarithmic change of the double integral of the kernel of the form `(1, u)` differs from that of the form `(1, 0)` by at most
a multiple of `β * lineW u * ε`, where `ε` is the size of the perturbation of the domain.
-/

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace InverseConstants

variable {A P Q : Set Plane} {β a b u ε v : ℝ}

lemma KerBd.mono {k : Plane → ℝ} {m m' : ℝ≥0∞} (H : KerBd k m) (h : m ≤ m') (h' : m' < ∞) : KerBd k m' := ⟨H.meas, H.le.trans h, h'⟩

/-- The normalization of the form `(1, u)`. -/
lemma exists_form (hβ : 0 < β) (hβ1 : β ≤ 1 / 8) (u : ℝ) : ∃ a b r : ℝ, IsUnitForm a b ∧ 0 < r ∧ r ≤ 1 ∧
    KerBd (fun v => formKer β a b v - formKer β 1 0 v) (2 * formConst * ENNReal.ofReal (lineW u)) ∧
    ∀ A, MeasurableSet A → (∀ y ∈ A, ‖y‖ ≤ 4) → lineEn β u A = ENNReal.ofReal (r * formEn β a b A) := by
  have fin : 2 * formConst * ENNReal.ofReal (lineW u) < ∞ :=
    ENNReal.mul_lt_top (ENNReal.mul_lt_top (by norm_num) formConst_lt_top) ENNReal.ofReal_lt_top
  rcases le_total |u| 1 with hu | hu
  · have f : IsUnitForm 1 u := ⟨by simp, hu, Or.inl rfl⟩
    refine ⟨1, u, 1, f, one_pos, le_rfl, (kerBd_sub hβ hβ1 hu).mono ?_ fin, fun A hA hA4 => ?_⟩
    · gcongr; rw [two_mul]; exact le_add_self
    · rw [one_mul, ← (formEn_eq hβ hβ1 f hA hA4).2]
      simp only [lineEn, lineKer, lineForm, one_mul]
  · have u0 : 0 < |u| := by linarith
    have hu0 : u ≠ 0 := abs_pos.1 u0
    have f : IsUnitForm u⁻¹ 1 := ⟨by rw [abs_inv]; exact inv_le_one_of_one_le₀ hu, by simp, Or.inr rfl⟩
    have r0 : 0 < |u| ^ (-β) := Real.rpow_pos_of_pos u0 _
    refine ⟨u⁻¹, 1, |u| ^ (-β), f, r0, Real.rpow_le_one_of_one_le_of_nonpos hu (by linarith), (kerBd_sub' hβ hβ1 f).mono ?_ fin, fun A hA hA4 => ?_⟩
    · rw [lineW, min_eq_left hu, Real.one_rpow, ENNReal.ofReal_one, mul_one]
    · rw [ENNReal.ofReal_mul r0.le, ← (formEn_eq hβ hβ1 f hA hA4).2, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun x => ?_
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun y => ?_
      rw [lineKer, ← ENNReal.ofReal_mul r0.le, ← Real.mul_rpow u0.le (abs_nonneg _), ← abs_mul, lineForm]
      congr 3
      field_simp

/-- The bound for the volume part. -/
noncomputable def oneConst : ℝ≥0∞ := volume (Metric.closedBall (0 : Plane) 8)

lemma kerBd_one : KerBd (fun _ => (1 : ℝ)) oneConst where
  meas := measurable_const
  fin := measure_closedBall_lt_top
  le := by simp [oneConst]

/-- The upper bound for the double integrals. -/
noncomputable def lineM : ℝ := 18 * (oneConst.toReal + formConst.toReal) * ballVol

lemma lineM_nonneg : 0 ≤ lineM := by have := ballVol_nonneg; unfold lineM; positivity

lemma formEn_le (hβ : 0 < β) (hβ1 : β ≤ 1 / 8) (h : IsUnitForm a b) (hA : MeasurableSet A) (hA4 : ∀ y ∈ A, ‖y‖ ≤ 4) :
    |volume.real A ^ 2| ≤ lineM ∧ |dbi (formKer β a b) A| ≤ lineM ∧ formEn β a b A ≤ 2 * lineM := by
  have b0 := ballVol_nonneg
  have o0 : 0 ≤ oneConst.toReal := ENNReal.toReal_nonneg
  have f0 : 0 ≤ formConst.toReal := ENNReal.toReal_nonneg
  have h1 : |volume.real A ^ 2| ≤ lineM := by
    have := kerBd_one.abs_dbi_le hA hA4
    rw [dbi_one] at this
    refine this.trans ?_
    unfold lineM; nlinarith [mul_nonneg o0 b0, mul_nonneg f0 b0]
  have h2 : |dbi (formKer β a b) A| ≤ lineM := by
    refine ((kerBd_formKer hβ hβ1 h).abs_dbi_le hA hA4).trans ?_
    unfold lineM; nlinarith [mul_nonneg o0 b0, mul_nonneg f0 b0]
  refine ⟨h1, h2, ?_⟩
  have h3 := (le_abs_self _).trans h1
  have h4 := (le_abs_self _).trans h2
  have h5 := lineM_nonneg
  unfold formEn; nlinarith

/-- **The double integrals in all directions are bounded, positive and finite.** -/
theorem lineEn_bounds (hβ : 0 < β) (hβ1 : β ≤ 1 / 8) (hA : MeasurableSet A) (hA4 : ∀ y ∈ A, ‖y‖ ≤ 4) (hv : 0 < v) (hvA : v ≤ volume.real A)
    (u : ℝ) : 0 < lineEn β u A ∧ lineEn β u A < ∞ ∧ (lineEn β u A).toReal ≤ 2 * lineM ∧ v ^ 2 / 2 ≤ (lineEn β 0 A).toReal := by
  obtain ⟨a, b, r, f, r0, r1, -, h⟩ := exists_form hβ hβ1 u
  have e := (formEn_eq hβ hβ1 f hA hA4).1
  have l := (formEn_le hβ hβ1 f hA hA4).2.2
  have v2 : v ^ 2 ≤ volume.real A ^ 2 := pow_le_pow_left₀ hv.le hvA 2
  have p : 0 < formEn β a b A := lt_of_lt_of_le (by positivity) ((div_le_div_of_nonneg_right v2 (by norm_num)).trans e)
  refine ⟨by rw [h A hA hA4]; positivity, by rw [h A hA hA4]; exact ENNReal.ofReal_lt_top, ?_, ?_⟩
  · rw [h A hA hA4, ENNReal.toReal_ofReal (by positivity)]
    exact (mul_le_of_le_one_left p.le r1).trans l
  · have f0 : IsUnitForm 1 0 := ⟨by simp, by simp, Or.inl rfl⟩
    have := formEn_eq hβ hβ1 f0 hA hA4
    have e0 : lineEn β 0 A = ENNReal.ofReal (formEn β 1 0 A) := by
      rw [← this.2]; simp only [lineEn, lineKer, lineForm, one_mul]
    rw [e0, ENNReal.toReal_ofReal ((by positivity : (0 : ℝ) ≤ volume.real A ^ 2 / 2).trans this.1)]
    exact (div_le_div_of_nonneg_right v2 (by norm_num)).trans this.1

/-- The constant of the comparison of the directions. -/
noncomputable def lineK (v : ℝ) : ℝ := 4 * lineM * (18 * (2 * formConst).toReal * ballVol) / (v ^ 2 / 2) ^ 2

lemma lineK_nonneg (v : ℝ) : 0 ≤ lineK v := by
  have := lineM_nonneg; have := ballVol_nonneg
  unfold lineK; positivity

/-- **The logarithmic changes of the double integrals in different directions.** -/
theorem abs_lineEn_log_le (hβ : 0 < β) (hβ1 : β ≤ 1 / 8) (hP : MeasurableSet P) (hP2 : ∀ y ∈ P, ‖y‖ ≤ 2) (hs : dil P (-ε) ⊆ dil P ε)
    (hε : 0 ≤ ε) (hε1 : ε ≤ 5 / 8) (HQ : Sand P Q ε) (HP : Sand P P ε) (hv : 0 < v) (hvP : v ≤ volume.real P) (hvQ : v ≤ volume.real Q) (u : ℝ) :
    |Real.log (lineEn β u Q).toReal - Real.log (lineEn β u P).toReal - (Real.log (lineEn β 0 Q).toReal - Real.log (lineEn β 0 P).toReal)| ≤
      lineK v * β * lineW u * ε := by
  have b0 := ballVol_nonneg
  have hP4 : ∀ y ∈ P, ‖y‖ ≤ 4 := fun y hy => (hP2 y hy).trans (by norm_num)
  have hQ4 : ∀ y ∈ Q, ‖y‖ ≤ 4 := fun y hy => norm_le_of_dil hP2 hε1 (HQ.upper hy)
  obtain ⟨a, b, r, f, r0, r1, K, h⟩ := exists_form hβ hβ1 u
  have f0 : IsUnitForm 1 0 := ⟨by simp, by simp, Or.inl rfl⟩
  have low : ∀ {a b : ℝ} {A : Set Plane}, IsUnitForm a b → MeasurableSet A → (∀ y ∈ A, ‖y‖ ≤ 4) → v ≤ volume.real A →
      v ^ 2 / 2 ≤ volume.real A ^ 2 + β * dbi (formKer β a b) A := fun {a b A} f hA hA4 hvA =>
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ hv.le hvA 2) (by norm_num)).trans (formEn_eq hβ hβ1 f hA hA4).1
  have v2 : 0 < v ^ 2 / 2 := by positivity
  have e0 : ∀ {A : Set Plane}, MeasurableSet A → (∀ y ∈ A, ‖y‖ ≤ 4) → v ≤ volume.real A →
      Real.log (lineEn β 0 A).toReal = Real.log (volume.real A ^ 2 + β * dbi (formKer β 1 0) A) := fun {A} hA hA4 hvA => by
    have : lineEn β 0 A = ENNReal.ofReal (formEn β 1 0 A) := by
      rw [← (formEn_eq hβ hβ1 f0 hA hA4).2]; simp only [lineEn, lineKer, lineForm, one_mul]
    rw [this, formEn, ENNReal.toReal_ofReal (v2.le.trans (low f0 hA hA4 hvA))]
  have eu : ∀ {A : Set Plane}, MeasurableSet A → (∀ y ∈ A, ‖y‖ ≤ 4) → v ≤ volume.real A →
      Real.log (lineEn β u A).toReal = Real.log r + Real.log (volume.real A ^ 2 + β * dbi (formKer β a b) A) := fun {A} hA hA4 hvA => by
    have p := v2.trans_le (low f hA hA4 hvA)
    rw [h A hA hA4, formEn, ENNReal.toReal_ofReal (mul_nonneg r0.le p.le), Real.log_mul r0.ne' p.ne']
  rw [e0 hP hP4 hvP, e0 HQ.meas hQ4 hvQ, eu hP hP4 hvP, eu HQ.meas hQ4 hvQ]
  have bP := formEn_le hβ hβ1 f0 hP hP4
  have H0 := kerBd_formKer hβ hβ1 f0
  have H1 := kerBd_formKer hβ hβ1 f
  have o0 : 0 ≤ oneConst.toReal := ENNReal.toReal_nonneg
  have g0 : 0 ≤ formConst.toReal := ENNReal.toReal_nonneg
  have w1 := kerBd_one.abs_dbi_sub_le hP hP2 hs hε hε1 HQ HP
  rw [dbi_one, dbi_one] at w1
  have w2 := H0.abs_dbi_sub_le hP hP2 hs hε hε1 HQ HP
  have tr : (2 * formConst * ENNReal.ofReal (lineW u)).toReal = (2 * formConst).toReal * lineW u := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (lineW_nonneg u)]
  have k1 := K.abs_dbi_le hP hP4
  have k2 := K.abs_dbi_sub_le hP hP2 hs hε hε1 HQ HP
  rw [dbi_sub H1 H0 hP hP4, tr] at k1
  rw [dbi_sub H1 H0 hP hP4, dbi_sub H1 H0 HQ.meas hQ4, tr] at k2
  have q0 : 0 ≤ (2 * formConst).toReal := ENNReal.toReal_nonneg
  have wu := lineW_nonneg u
  have main := abs_log_sub_le (ε := ε) (M := lineM) (K := 18 * (2 * formConst).toReal * ballVol) (d := lineW u) hβ (by linarith) wu v2
    bP.1 bP.2.1
    (w1.trans (by unfold lineM; nlinarith [mul_nonneg (mul_nonneg g0 b0) hε])) (w2.trans (by unfold lineM; nlinarith [mul_nonneg (mul_nonneg o0 b0) hε]))
    lineM_nonneg hε (k1.trans (by nlinarith [mul_nonneg (mul_nonneg q0 b0) wu])) (k2.trans (le_of_eq (by ring))) (by positivity)
    (low f0 hP hP4 hvP) (low f0 HQ.meas hQ4 hvQ) (low f hP hP4 hvP) (low f HQ.meas hQ4 hvQ)
  rw [add_sub_add_left_eq_sub]
  exact main

end InverseConstants
