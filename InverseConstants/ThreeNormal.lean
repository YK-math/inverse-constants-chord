/-
Copyright (c) 2026 YK-math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: YK-math
-/
module


public import InverseConstants.NetPoint

/-!
# Three normals

The polar form is of Lorentzian type. Applied to a combination of three normals the reversed Cauchy inequality gives a lower bound with
the area of the body for minus the polar form of a vector whose widths at the outer normals are small.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal Pointwise

namespace InverseConstants

variable {ι : Type} [Fintype ι] {α x y L : ι → ℝ} {a b p q S V k H σ : ℝ} {i A B : ι}

/-- The reversed Cauchy inequality for the polar form. -/
lemma pol_mul_le (h : 0 < pol α L L) (w : ι → ℝ) : pol α w w * pol α L L ≤ pol α w L ^ 2 := by
  have hp := Real.pi_pos
  have e1 := energy_le (α := α) (x := L)
  have e2 := derivEnergy_nonneg (α := α) (x := L)
  have S0 : ∑ i, L i ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero, zero_div] at e1
    linarith
  set t := -(∑ i, w i) / ∑ i, L i with ht
  have e3 := energy_le (α := α) (x := w + t • L)
  have e4 := derivEnergy_nonneg (α := α) (x := w + t • L)
  have s0 : ∑ i, (w + t • L) i = 0 := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [ht]; field_simp; ring
  rw [s0, zero_pow two_ne_zero, zero_div, pol_self_add_smul] at e3
  have e5 : pol α w w + 2 * t * pol α w L + t ^ 2 * pol α L L ≤ 0 := by linarith
  nlinarith [mul_le_mul_of_nonneg_right e5 h.le, sq_nonneg (pol α w L + t * pol α L L)]

lemma pol_cross_le (h : 0 < pol α L L) (x y : ι → ℝ) :
    (pol α x L * pol α y L - pol α L L * pol α x y) ^ 2 ≤
      (pol α x L ^ 2 - pol α L L * pol α x x) * (pol α y L ^ 2 - pol α L L * pol α y y) := by
  have key : ∀ t : ℝ, 0 ≤ (pol α y L ^ 2 - pol α L L * pol α y y) * (t * t) + (2 * (pol α x L * pol α y L - pol α L L * pol α x y)) * t +
      (pol α x L ^ 2 - pol α L L * pol α x x) := fun t => by
    have h1 := pol_mul_le h (x + t • y)
    rw [pol_self_add_smul, pol_symm (x := x + t • y), pol_add_right, pol_smul_right, pol_symm (x := L) (y := x), pol_symm (x := L) (y := y)] at h1
    linarith
  have := discrim_le_zero key
  unfold discrim at this
  linarith

variable [DecidableEq ι]

lemma pol_single (j : ι) (w : ι → ℝ) : pol α (Pi.single j 1) w = wid α w (α j) := by
  unfold pol
  rw [Finset.sum_eq_single j (fun i _ h => by rw [Pi.single_eq_of_ne h, zero_mul]) (by simp), Pi.single_eq_same, one_mul]

/-- The combination of three normals. -/
noncomputable def tst (i A B : ι) (a b : ℝ) : ι → ℝ := (a • Pi.single A 1 + b • Pi.single B 1) - Pi.single i 1

lemma pol_tst (w : ι → ℝ) : pol α w (tst i A B a b) = a * wid α w (α A) + b * wid α w (α B) - wid α w (α i) := by
  rw [tst, pol_sub_right, pol_add_right, pol_smul_right, pol_smul_right, pol_symm (x := w), pol_symm (x := w), pol_symm (x := w),
    pol_single, pol_single, pol_single]

lemma wid_single (j : ι) (θ : ℝ) : wid α (Pi.single j 1) θ = 2⁻¹ * |Real.sin (α j - θ)| := by
  unfold wid
  rw [Finset.sum_eq_single j (fun i _ h => by rw [Pi.single_eq_of_ne h, zero_mul]) (by simp), Pi.single_eq_same, one_mul]

lemma abs_sin_sub_comm (s t : ℝ) : |Real.sin (s - t)| = |Real.sin (t - s)| := by
  rw [← neg_sub t s, Real.sin_neg, abs_neg]

lemma pol_tst_self (hp : |Real.sin (α i - α A)| = b * S) (hq : |Real.sin (α i - α B)| = a * S) (hS : |Real.sin (α A - α B)| = S) :
    pol α (tst i A B a b) (tst i A B a b) = -(a * b * S) := by
  have w0 : ∀ θ, wid α (tst i A B a b) θ = 2⁻¹ * (a * |Real.sin (α A - θ)| + b * |Real.sin (α B - θ)| - |Real.sin (α i - θ)|) := fun θ => by
    rw [tst, wid_sub, wid_add, wid_smul, wid_smul, wid_single, wid_single, wid_single]; ring
  rw [pol_tst, w0, w0, w0, abs_sin_sub_comm (α A) (α i), abs_sin_sub_comm (α B) (α i), abs_sin_sub_comm (α B) (α A), hp, hq, hS]
  simp only [sub_self, Real.sin_zero, abs_zero]
  ring

/-- The area of a body is at most the area of the parallelogram given by two normals. -/
lemma area_mul_sin_le (h : 0 < pol α L L) (hA : 0 < wid α L (α A)) (hB : 0 < wid α L (α B)) :
    pol α L L * |Real.sin (α A - α B)| ≤ 4 * (wid α L (α A) * wid α L (α B)) := by
  set hA' := wid α L (α A) with e1
  set hB' := wid α L (α B) with e2
  have h1 := pol_mul_le h (hB' • Pi.single A 1 + hA' • Pi.single B 1)
  rw [pol_self_add_smul, pol_smul_left, pol_smul_left, pol_smul_right, pol_symm (x := _ + _) (y := L), pol_add_right, pol_smul_right, pol_smul_right,
    pol_symm (x := L) (y := Pi.single A 1), pol_symm (x := L) (y := Pi.single B 1), pol_single, pol_single, pol_single, pol_single, pol_single, wid_single, wid_single, wid_single, ← e1, ← e2,
    abs_sin_sub_comm (α B) (α A)] at h1
  simp only [sub_self, Real.sin_zero, abs_zero] at h1
  have p : 0 < hA' * hB' := mul_pos hA hB
  refine le_of_mul_le_mul_left ?_ p
  nlinarith

/-- **The lower bound from three normals.** -/
lemma neg_pol_ge_of_tst (h : 0 < pol α L L) (hp : |Real.sin (α i - α A)| = b * S) (hq : |Real.sin (α i - α B)| = a * S)
    (hS : |Real.sin (α A - α B)| = S) (hV : 0 < V) (hV4 : V ≤ 4) (hk : 0 < k) (hH : k ≤ H) (hG : a * b * S * V ≤ H ^ 2)
    (h0 : 0 ≤ σ) (h1 : σ ≤ k)
    (hr : (a * wid α L (α A) + b * wid α L (α B) - wid α L (α i)) ^ 2 / pol α L L ≤ σ ^ 2)
    (hm : H - σ ≤ |(a * wid α x (α A) + b * wid α x (α B) - wid α x (α i)) -
      pol α x L * (a * wid α L (α A) + b * wid α L (α B) - wid α L (α i)) / pol α L L|) :
    V * (1 - 6 * σ / k) - pol α x L ^ 2 / pol α L L ≤ -pol α x x := by
  have C := pol_cross_le h x (tst i A B a b)
  rw [pol_tst_self hp hq hS, pol_symm (x := tst i A B a b), pol_tst, pol_tst] at C
  set W := pol α L L with hW
  set r := a * wid α L (α A) + b * wid α L (α B) - wid α L (α i) with hr'
  set m := a * wid α x (α A) + b * wid α x (α B) - wid α x (α i) with hm'
  set P := pol α x L with hP
  set X := pol α x x with hX
  have H0 : 0 < H := hk.trans_le hH
  have N0 : 0 ≤ P ^ 2 / W - X := by
    rw [sub_nonneg, le_div_iff₀ h]; exact pol_mul_le h x
  have C1 : (m - P * r / W) ^ 2 ≤ (P ^ 2 / W - X) * (r ^ 2 / W + a * b * S) := by
    have e1 : (m - P * r / W) ^ 2 = (P * r - W * m) ^ 2 / W ^ 2 := by field_simp; ring
    have e2 : (P ^ 2 / W - X) * (r ^ 2 / W + a * b * S) = (P ^ 2 - W * X) * (r ^ 2 - W * -(a * b * S)) / W ^ 2 := by field_simp; ring
    rw [e1, e2]
    gcongr
  have C2 : (H - σ) ^ 2 ≤ (m - P * r / W) ^ 2 := by
    rw [← sq_abs (m - P * r / W)]
    exact pow_le_pow_left₀ (by linarith) hm 2
  have C3 : r ^ 2 / W + a * b * S ≤ σ ^ 2 + H ^ 2 / V := by
    refine add_le_add hr ?_
    rwa [le_div_iff₀ hV]
  have C4 : (H - σ) ^ 2 ≤ (P ^ 2 / W - X) * (σ ^ 2 + H ^ 2 / V) := C2.trans (C1.trans (mul_le_mul_of_nonneg_left C3 N0))
  have C5 : V * (1 - 6 * σ / k) * (σ ^ 2 + H ^ 2 / V) ≤ (H - σ) ^ 2 := by
    have s1 : σ ≤ σ / k * H := by rw [div_mul_eq_mul_div, le_div_iff₀ hk]; exact mul_le_mul_of_nonneg_left hH h0
    set s := σ / k with hs
    have s0 : 0 ≤ s := by positivity
    have s2 : s ≤ 1 := by rw [hs, div_le_one hk]; exact h1
    have e : V * (1 - 6 * σ / k) * (σ ^ 2 + H ^ 2 / V) = (1 - 6 * s) * (V * σ ^ 2 + H ^ 2) := by rw [hs]; field_simp
    rw [e]
    have t1 : V * σ ^ 2 ≤ 4 * (s * H ^ 2) := by
      have : σ ^ 2 ≤ (s * H) ^ 2 := pow_le_pow_left₀ h0 s1 2
      have t2 : (s * H) ^ 2 ≤ s * H ^ 2 := by rw [mul_pow]; exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
      exact mul_le_mul hV4 (this.trans t2) (sq_nonneg _) (by norm_num)
    have t3 : H * σ ≤ s * H ^ 2 := by nlinarith
    have t4 : 0 ≤ s * (V * σ ^ 2) := by positivity
    nlinarith [sq_nonneg σ]
  have p0 : 0 < σ ^ 2 + H ^ 2 / V := by positivity
  have := le_of_mul_le_mul_right (C5.trans C4) p0
  linarith

end InverseConstants
