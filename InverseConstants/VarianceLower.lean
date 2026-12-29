/-
Copyright (c) 2026 YK-math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: YK-math
-/
module

public import InverseConstants.CellWeight

/-!
# The variance of a velocity with small second variation of the area

If the second variation of the logarithm of the area in the direction `z` is small and the half oscillation of `z` is one, the
variance of `z` under the weights of the area is bounded from below.
-/

@[expose] public section

open Set Filter Topology MeasureTheory Matrix

namespace InverseConstants

variable {ι : Type} [Fintype ι] [DecidableEq ι] {u : ι → Dir} {c z : ι → ℝ}

omit [DecidableEq ι] in
/-- The Cauchy–Schwarz inequality for a positive semidefinite matrix. -/
lemma sq_dotProduct_mulVec_le {H : Matrix ι ι ℝ} (hH : H.PosSemidef) (x y : ι → ℝ) :
    (x ⬝ᵥ H *ᵥ y) ^ 2 ≤ (x ⬝ᵥ H *ᵥ x) * (y ⬝ᵥ H *ᵥ y) := by
  have hs : y ⬝ᵥ H *ᵥ x = x ⬝ᵥ H *ᵥ y := by
    have h := hH.1
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at h
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, h, dotProduct_comm]
  have h : ∀ t : ℝ, 0 ≤ (x ⬝ᵥ H *ᵥ x) * (t * t) + (2 * (x ⬝ᵥ H *ᵥ y)) * t + y ⬝ᵥ H *ᵥ y := fun t => by
    have := hH.dotProduct_mulVec_nonneg (t • x + y)
    simp only [star_trivial, mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, hs] at this
    linarith
  have := discrim_le_zero h
  rw [discrim] at this; linarith

omit [DecidableEq ι] in
lemma sq_sum_mul_le {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (x y : ι → ℝ) :
    (∑ i, w i * (x i * y i)) ^ 2 ≤ (∑ i, w i * x i ^ 2) * ∑ i, w i * y i ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => √(w i) * x i) fun i => √(w i) * y i
  have e : ∀ i, √(w i) * x i * (√(w i) * y i) = w i * (x i * y i) := fun i => by
    rw [show √(w i) * x i * (√(w i) * y i) = √(w i) ^ 2 * (x i * y i) by ring, Real.sq_sqrt (hw i)]
  simpa only [e, mul_pow, Real.sq_sqrt (hw _)] using h

/-- The pointwise bound by the variance and the second variation. -/
lemma abs_le_of_variance (hBM : ∀ q ∈ Icc (1 : ℝ) 3, LogBrunnMinkowski q) (hP : IsPolygon u c) (y : ι → ℝ) (k : ι) :
    |y k| ≤ 7 / 2 * √(∑ i, weight areaFun u c i * y i ^ 2) + √(2 * curv areaFun u c y) := by
  have H := logFunctional_logChord (ExpLaw.single expOne) hBM
  choose α hα using fun k => QuotientAddGroup.mk_surjective (u k)
  have hα' : ∀ k, (α k : Dir) = u k := hα
  set w := weight areaFun u c with hw
  have w0 : ∀ i, 0 ≤ w i := H.weight_nonneg hP
  have w1 : ∑ i, w i = 1 := H.sum_weight hP
  set V := ∑ i, w i * y i ^ 2 with hV
  have V0 : 0 ≤ V := Finset.sum_nonneg fun i _ => mul_nonneg (w0 i) (sq_nonneg _)
  set a : ι → ℝ := fun i => areaKer α u c i k with ha
  set M := hess areaFun u c with hM
  have hpsd := H.hess_posSemidef hP
  have b1 := areaKer_balance hBM hP hα' y k
  have b2 := areaKer_balance hBM hP hα' a k
  have s1 : ∑ i, w i * a i = 1 := by
    rw [← sum_areaKer hP hα' k]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have e1 : ∀ v : ι → ℝ, ∑ i, areaKer α u c i k * (hess areaFun u c *ᵥ v) i = a ⬝ᵥ M *ᵥ v := fun v => rfl
  have e2 : ∀ v : ι → ℝ, ∑ i, areaKer α u c i k * weight areaFun u c i * v i = ∑ i, w i * (a i * v i) := fun v =>
    Finset.sum_congr rfl fun i _ => by simp only [ha, hw]; ring
  rw [e1, e2] at b1 b2
  have a0 : a k = 0 := areaKer_self k
  rw [a0, s1] at b2
  have e3 : ∑ i, w i * (a i * a i) = ∑ i, w i * a i ^ 2 := Finset.sum_congr rfl fun i _ => by ring
  rw [e3] at b2
  set A2 := ∑ i, w i * a i ^ 2 with hA2
  have A20 : 0 ≤ A2 := Finset.sum_nonneg fun i _ => mul_nonneg (w0 i) (sq_nonneg _)
  have h1 : 0 ≤ a ⬝ᵥ M *ᵥ a := by simpa using hpsd.dotProduct_mulVec_nonneg a
  have c1 := sq_dotProduct_mulVec_le hpsd a y
  rw [← H.curv_eq hP y] at c1
  have Q0 := H.curv_nonneg hP y
  set Q := curv areaFun u c y with hQ
  have c2 : (a ⬝ᵥ M *ᵥ y) ^ 2 ≤ 2 * Q := c1.trans (mul_le_mul_of_nonneg_right (by linarith) Q0)
  have c3 : (∑ i, w i * (a i * y i)) ^ 2 ≤ 2 * V :=
    (sq_sum_mul_le w0 a y).trans (mul_le_mul_of_nonneg_right (by linarith) V0)
  have c4 : (∑ i, w i * y i) ^ 2 ≤ V := by
    have := sq_sum_mul_le w0 (fun _ => 1) y
    simpa [w1] using this
  have d2 := Real.abs_le_sqrt c2
  have d3 := Real.abs_le_sqrt c3
  have d4 := Real.abs_le_sqrt c4
  rw [Real.sqrt_mul (by norm_num)] at d3
  have r2 : √2 ≤ 3 / 2 := Real.sqrt_le_iff.2 (by norm_num)
  have sV := Real.sqrt_nonneg V
  have d5 : √2 * √V ≤ 3 / 2 * √V := mul_le_mul_of_nonneg_right r2 sV
  rw [abs_le] at d2 d3 d4
  rw [abs_le]
  constructor <;> linarith [d2.1, d2.2, d3.1, d3.2, d4.1, d4.2]

/-- **The lower bound of the variance.** -/
theorem variance_ge (hBM : ∀ q ∈ Icc (1 : ℝ) 3, LogBrunnMinkowski q) (hP : IsPolygon u c) (hz : halfOsc z = 1)
    (hQ : curv areaFun u c z ≤ 1 / 8) (x : ℝ) : 1 / 50 ≤ ∑ i, weight areaFun u c i * (z i - x) ^ 2 := by
  have H := logFunctional_logChord (ExpLaw.single expOne) hBM
  have : Nonempty ι := by
    by_contra hn; rw [not_nonempty_iff] at hn; simp [halfOsc] at hz
  obtain ⟨i, hi⟩ := Finite.exists_max z
  obtain ⟨j, hj⟩ := Finite.exists_min z
  rw [halfOsc_eq_of hi hj] at hz
  have hk : ∃ k, 1 ≤ |z k - x| := by
    by_contra hc
    push Not at hc
    have h1 := (abs_lt.1 (hc i)).2
    have h2 := (abs_lt.1 (hc j)).1
    linarith
  obtain ⟨k, hk⟩ := hk
  have h1 := abs_le_of_variance hBM hP (fun i => z i - x) k
  have e : curv areaFun u c (fun i => z i - x) = curv areaFun u c z := by
    have e1 : (fun i => z i - x) = z - x • fun _ => (1 : ℝ) := by funext i; simp
    have hs := H.hess_symm hP
    have h1z : (fun _ => (1 : ℝ)) ⬝ᵥ hess areaFun u c *ᵥ z = 0 := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hs, H.hess_one hP, zero_dotProduct]
    rw [H.curv_eq hP, H.curv_eq hP, e1, mulVec_sub, mulVec_smul, H.hess_one hP, smul_zero, sub_zero, sub_dotProduct,
      smul_dotProduct, h1z, smul_zero, sub_zero]
  rw [e] at h1
  have h2 : √(2 * curv areaFun u c z) ≤ 1 / 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
  have h3 : 1 / 7 ≤ √(∑ i, weight areaFun u c i * (z i - x) ^ 2) := by
    linarith
  have h4 := Real.le_sqrt' (by norm_num : (0 : ℝ) < 1 / 7) |>.1 h3
  linarith

end InverseConstants
