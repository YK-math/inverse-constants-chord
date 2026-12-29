/-
Copyright (c) 2026 YK-math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: YK-math
-/
module

public import InverseConstants.SliceGain
public import InverseConstants.VarianceLower
public import InverseConstants.FourDim

/-!
# The gain at small scales

For a polygon between two disks and a velocity with half oscillation one whose second variation of the area is small, the logarithmic
Brunn–Minkowski inequality for the pair volumes is improved by a multiple of `ε²` in a window of small scales. The constants depend
only on the ratio of the disks.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal Pointwise

namespace InverseConstants

variable {ι : Type} [Fintype ι] {u : ι → Dir} {c z : ι → ℝ} {a k t ε τ : ℝ}

omit [Fintype ι] in
lemma wulff_sub_subset {c' c'' : ι → ℝ} {s : ℝ} (h : ∀ i, c' i ≤ c'' i + s) : wulff u c' ⊆ Real.exp s • wulff u c'' := by
  rw [smul_wulff]; exact wulff_mono h

/-- The lower bound of the variance around `t`. -/
lemma sum_sq_ge {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (hz : ∀ i, |z i| ≤ 1)
    (hv : ∀ x, 1 / 50 ≤ ∑ i, w i * (z i - x) ^ 2) (hε : 0 < ε) :
    (ε ^ 2 + t ^ 2) / 250 ≤ ∑ i, w i * (t - ε * z i) ^ 2 := by
  rcases le_total |t| (2 * ε) with h | h
  · have h1 := mul_le_mul_of_nonneg_left (hv (t / ε)) (sq_nonneg ε)
    rw [Finset.mul_sum] at h1
    have e : ∀ i, ε ^ 2 * (w i * (z i - t / ε) ^ 2) = w i * (t - ε * z i) ^ 2 := fun i => by field_simp; ring
    simp only [e] at h1
    have h2 : t ^ 2 ≤ (2 * ε) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
    linarith
  · have h1 : ∑ i, w i * (|t| / 2) ^ 2 ≤ ∑ i, w i * (t - ε * z i) ^ 2 := by
      refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hw i)
      rw [← sq_abs (t - ε * z i)]
      refine pow_le_pow_left₀ (by positivity) ?_ 2
      have h2 : |ε * z i| ≤ ε := by rw [abs_mul, abs_of_pos hε]; nlinarith [hz i]
      linarith [abs_sub_abs_le_abs_sub t (ε * z i)]
    rw [← Finset.sum_mul, hw1, one_mul, div_pow, sq_abs] at h1
    have h2 : (2 * ε) ^ 2 ≤ t ^ 2 := by rw [← sq_abs t]; exact pow_le_pow_left₀ (by positivity) h 2
    nlinarith

lemma exp_sub_one_le_mul {x : ℝ} (hx : 0 ≤ x) (hx3 : x ≤ 3) : Real.exp x - 1 ≤ 21 * x := by
  have h1 := Real.add_one_le_exp (-x)
  have h2 : Real.exp x ≤ 21 := by
    refine (Real.exp_le_exp.2 hx3).trans ?_
    have : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_natCast_mul]; norm_num
    rw [this]
    have h3 := Real.exp_one_lt_d9
    calc Real.exp 1 ^ 3 ≤ 2.7182818286 ^ 3 := pow_le_pow_left₀ (Real.exp_pos _).le h3.le 3
      _ ≤ 21 := by norm_num
  have h3 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
  nlinarith [Real.exp_pos x, mul_le_mul_of_nonneg_left h1 (Real.exp_pos x).le]

/-- A polygon between the disks of radius `k` and `1`, and a normalized velocity. -/
structure PolygonData (u : ι → Dir) (c z : ι → ℝ) (k : ℝ) : Prop where
  poly : IsPolygon u c
  k_pos : 0 < k
  k_le : k ≤ 1
  ball : Metric.closedBall 0 k ⊆ wulff u c
  le : ∀ x ∈ wulff u c, ‖x‖ ≤ 1
  osc : halfOsc z = 1
  vel_le : ∀ i, |z i| ≤ 1

namespace PolygonData

variable (H : PolygonData u c z k)

include H

lemma isBody_line (s : ℝ) : IsBody (wulff u fun i => c i + s * z i) := by
  refine isBody_of_finite (isBounded_wulff_of_le (s := |s|) H.poly.bounded fun i => ?_)
  have : s * z i ≤ |s| := (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (H.vel_le i))
  linarith

lemma isBody_line' (s : ℝ) : IsBody (wulff u fun i => c i - s * z i) := by
  have := H.isBody_line (-s)
  simpa only [neg_mul, ← sub_eq_add_neg] using this

omit [Fintype ι] in
lemma mul_le (hε : 0 ≤ ε) (i : ι) : ε * z i ≤ ε ∧ -ε ≤ ε * z i := by
  have := abs_le.1 (H.vel_le i)
  constructor <;> nlinarith [this.1, this.2]

omit [Fintype ι] in
lemma ball_line {c' : ι → ℝ} (hε1 : ε ≤ 1 / 2) (hc : ∀ i, c i ≤ c' i + ε) :
    Metric.closedBall 0 (k / 2) ⊆ wulff u c' := by
  intro x hx
  rw [mem_closedBall_zero_iff] at hx
  have h1 : (2 : ℝ) • x ∈ wulff u c := H.ball (by rw [mem_closedBall_zero_iff, norm_smul]; norm_num; linarith)
  intro i
  have h2 := h1 i
  rw [proj_smul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h2
  have h3 := Real.exp_le_exp.2 (hc i)
  rw [Real.exp_add] at h3
  have h4 : Real.exp ε ≤ 2 := by
    have := Real.add_one_le_exp (-ε)
    have e : Real.exp ε * Real.exp (-ε) = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos ε]
  nlinarith [Real.exp_pos (c' i)]

lemma sliceData (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 8) (ht : |t| ≤ 1) (hτ : 0 < τ) (hτk : 12 * τ ≤ k) :
    SliceData u c z k 1 t ε τ where
  poly := H.poly
  minus := H.isBody_line' ε
  plus := H.isBody_line ε
  r_pos := H.k_pos
  r_le := H.k_le
  ball := H.ball
  le := H.le
  ball_minus := H.ball_line (by linarith) fun i => by have := H.mul_le hε i; linarith
  ball_plus := H.ball_line (by linarith) fun i => by have := H.mul_le hε i; linarith
  τ_pos := hτ
  τ_le := by
    have h1 : Real.exp |t| ≤ 3 := (Real.exp_le_exp.2 ht).trans (by linarith [Real.exp_one_lt_d9])
    nlinarith
  sq_le := fun i => by
    have h1 := H.mul_le hε i
    have h2 := abs_le.1 ht
    have h3 : (t - ε * z i) ^ 2 ≤ 4 := by nlinarith [h1.1, h1.2, h2.1, h2.2]
    nlinarith [H.k_le, sq_nonneg (t - ε * z i)]

/-- The gain for a bounded ratio of the two scales. -/
lemma sqrt_le [DecidableEq ι] (hBM : ∀ q ∈ Icc (1 : ℝ) 3, LogBrunnMinkowski q) (hQ : curv areaFun u c z ≤ 1 / 8)
    (hε : 0 < ε) (hε1 : ε ≤ 1 / 8) (ht : |t| ≤ 1) (hτ : 0 < τ) (hτk : 10 ^ 13 * τ ≤ k ^ 5) :
    √(pairVol (wulff u fun i => c i - ε * z i) (Real.exp (-t) * (2 * τ)) *
      pairVol (wulff u fun i => c i + ε * z i) (Real.exp t * (2 * τ))) ≤
      pairVol (wulff u c) (2 * τ) * (1 - k ^ 3 * τ / 256000 * (ε ^ 2 + t ^ 2)) := by
  have hk := H.k_pos
  have hk1 := H.k_le
  have hB := H.poly.isBody
  have k5 : k ^ 5 ≤ k := by
    have : k ^ 5 ≤ k ^ 1 := pow_le_pow_of_le_one hk.le hk1 (by norm_num)
    simpa using this
  have S := H.sliceData hε.le hε1 ht hτ (by linarith)
  have LF := logFunctional_logChord (ExpLaw.single expOne) hBM
  have hv := sum_sq_ge (t := t) (LF.weight_nonneg H.poly) (LF.sum_weight H.poly) H.vel_le (variance_ge hBM H.poly H.osc hQ) hε
  have I1 := S.integral_le hBM
  have e3 : Real.exp |t| ≤ 3 := (Real.exp_le_exp.2 ht).trans (by linarith [Real.exp_one_lt_d9])
  have I2 := sqrt_pairVol_mul_le (t := t) (s := 2 * ε) (a := 2 * τ) S.minus S.plus (by linarith : 0 < k / 2) S.ball_minus
    S.ball_plus (by linarith) (wulff_sub_subset fun i => by have := H.mul_le hε.le i; linarith)
    (wulff_sub_subset fun i => by have := H.mul_le hε.le i; linarith) (by linarith) (by nlinarith)
  set V := (volume (wulff u c)).toReal with hV
  have V0 : 0 < V := hB.volume_toReal_pos
  set W := ∑ i, weight areaFun u c i * (t - ε * z i) ^ 2 with hW
  have hKL : √((volume (wulff u fun i => c i - ε * z i)).toReal * (volume (wulff u fun i => c i + ε * z i)).toReal) ≤ 2 * V := by
    have e4 : Real.exp (2 * ε) ≤ 2 := by
      have h := exp_sub_one_le_mul (x := 2 * ε) (by linarith) (by linarith)
      have h2 := Real.add_one_le_exp (-(2 * ε))
      have h3 : Real.exp (2 * ε) * Real.exp (-(2 * ε)) = 1 := by rw [← Real.exp_add]; simp
      nlinarith [Real.exp_pos (2 * ε)]
    have v1 := hB.volume_le_of_subset (s := ε) (wulff_sub_subset (u := u) (c' := fun i => c i - ε * z i) fun i => by
      have := H.mul_le hε.le i; linarith)
    have v2 := hB.volume_le_of_subset (s := ε) (wulff_sub_subset (u := u) (c' := fun i => c i + ε * z i) fun i => by
      have := H.mul_le hε.le i; linarith)
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [sq]
    have w1 : Real.exp (2 * ε) * V ≤ 2 * V := mul_le_mul_of_nonneg_right e4 V0.le
    exact mul_le_mul (v1.trans w1) (v2.trans w1) ENNReal.toReal_nonneg (by positivity)
  have x0 : 0 ≤ 4 * (2 * ε) + 2 * |t| := by positivity
  have x1 := exp_sub_one_le_mul x0 (by linarith)
  have x2 : 0 ≤ Real.exp (4 * (2 * ε) + 2 * |t|) - 1 := by linarith [Real.one_le_exp x0]
  have T2 : t ^ 2 = |t| ^ 2 := (sq_abs t).symm
  have at0 := abs_nonneg t
  have loss : ((Real.exp (4 * (2 * ε) + 2 * |t|) - 1) * (2 / (k / 2) * (Real.exp |t| * (2 * τ)))) ^ 2 ≤
      (504 * τ / k) ^ 2 * (128 * (ε ^ 2 + t ^ 2)) := by
    have y1 : (Real.exp (4 * (2 * ε) + 2 * |t|) - 1) * (2 / (k / 2) * (Real.exp |t| * (2 * τ))) ≤
        504 * τ / k * (8 * ε + 2 * |t|) := by
      calc _ ≤ (21 * (4 * (2 * ε) + 2 * |t|)) * (2 / (k / 2) * (3 * (2 * τ))) := by gcongr
        _ = _ := by field_simp; ring
    refine (pow_le_pow_left₀ (by positivity) y1 2).trans ?_
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [T2]; nlinarith [sq_nonneg (ε - |t|), sq_nonneg ε]
  set D := ε ^ 2 + t ^ 2 with hD
  have D0 : 0 ≤ D := by positivity
  have loss2 : √((volume (wulff u fun i => c i - ε * z i)).toReal * (volume (wulff u fun i => c i + ε * z i)).toReal) *
      (((Real.exp (4 * (2 * ε) + 2 * |t|) - 1) * (2 / (k / 2) * (Real.exp |t| * (2 * τ)))) ^ 2 / 4 * (Real.pi * (2 * τ) ^ 2)) ≤
      Real.pi * τ ^ 3 * k ^ 3 / 64000 * D * V := by
    calc _ ≤ 2 * V * ((504 * τ / k) ^ 2 * (128 * D) / 4 * (Real.pi * (2 * τ) ^ 2)) := by gcongr
      _ = (Real.pi * τ ^ 3 * D * V / k ^ 2) * (65028096 * τ) := by field_simp; ring
      _ ≤ (Real.pi * τ ^ 3 * D * V / k ^ 2) * (k ^ 5 / 64000) := by gcongr; linarith
      _ = _ := by field_simp
  have gain : Real.pi * τ ^ 3 * k ^ 3 / 32000 * D * V ≤ Real.pi * τ ^ 3 * k ^ 3 / (128 * 1) * W * V := by
    calc _ = Real.pi * τ ^ 3 * k ^ 3 / (128 * 1) * (D / 250) * V := by ring
      _ ≤ _ := by gcongr
  have N := hB.pairVol_le (a := 2 * τ) (by linarith)
  rw [← hV] at N
  have f : pairVol (wulff u c) (2 * τ) * (k ^ 3 * τ / 256000 * D) ≤ Real.pi * τ ^ 3 * k ^ 3 / 64000 * D * V := by
    calc _ ≤ Real.pi * (2 * τ) ^ 2 * V * (k ^ 3 * τ / 256000 * D) := by gcongr
      _ = _ := by ring
  rw [mul_one] at I1
  linarith

end PolygonData

end InverseConstants
