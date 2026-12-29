/-
Copyright (c) 2026 YK-math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: YK-math
-/
module

public import InverseConstants.CellWeight

/-!
# The missing part of the slices

For the polygons with logarithmic support numbers `c ∓ ε z`, the interpolation of the intersections with translates by `e^{-t} d`
and `e^t d` misses the points close to those edges of the polygon `c` on which `ε z` differs from `t`. The measure of the missing pairs
of points is bounded from below by the variance of `z` under the weights of the area.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal Pointwise

namespace InverseConstants

variable {ι : Type} {u : ι → Dir} {c z : ι → ℝ} {a r R t ε τ : ℝ}

lemma two_add_sq_le (x : ℝ) : 2 + x ^ 2 ≤ Real.exp x + Real.exp (-x) := by
  have h1 : (x / 2) ^ 2 ≤ Real.sinh (x / 2) ^ 2 := by
    rcases le_total 0 (x / 2) with h | h
    · exact pow_le_pow_left₀ h (Real.self_le_sinh_iff.2 h) 2
    · have := Real.sinh_le_self_iff.2 h
      nlinarith
  have e1 : Real.exp x = Real.exp (x / 2) ^ 2 := by rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  have e2 : Real.exp (-x) = Real.exp (-(x / 2)) ^ 2 := by rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  have e3 : Real.exp (x / 2) * Real.exp (-(x / 2)) = 1 := by rw [← Real.exp_add]; simp
  rw [Real.sinh_eq] at h1
  rw [e1, e2]; nlinarith

/-- The points of the interpolated slice stay away from the edge. -/
lemma proj_le_of_slices (hP : IsBody (wulff u fun i => c i - ε * z i)) (hP' : IsBody (wulff u fun i => c i + ε * z i))
    {d x : Plane} {i : ι} {D : ℝ} (hx : proj (u i) x ^ 2 ≤
      (supp (wulff u fun i => c i - ε * z i) (u i) - proj (u i) (Real.exp (-t) • d) / 2) *
      (supp (wulff u fun i => c i + ε * z i) (u i) - proj (u i) (Real.exp t • d) / 2))
    (h1 : proj (u i) (Real.exp (-t) • d) / 2 ≤ supp (wulff u fun i => c i - ε * z i) (u i))
    (h2 : proj (u i) (Real.exp t • d) / 2 ≤ supp (wulff u fun i => c i + ε * z i) (u i))
    (hD0 : 0 ≤ D) (hD : 4 * D ≤ proj (u i) d * (t - ε * z i) ^ 2) (hD' : D + proj (u i) d / 2 ≤ Real.exp (c i)) :
    proj (u i) x ≤ Real.exp (c i) - proj (u i) d / 2 - D := by
  set p := proj (u i) d with hp
  have p0 : 0 ≤ p := proj_nonneg _ _
  have s1 := supp_wulff_le hP i
  have s2 := supp_wulff_le hP' i
  rw [proj_smul, abs_of_pos (Real.exp_pos _), ← hp] at hx h1
  rw [proj_smul, abs_of_pos (Real.exp_pos _), ← hp] at hx h2
  have hy := two_add_sq_le (t - ε * z i)
  have hE := Real.exp_pos (c i)
  refine le_of_sq_le_sq ?_ (by linarith)
  refine (hx.trans (mul_le_mul (sub_le_sub_right s1 _) (sub_le_sub_right s2 _) (by linarith) (by linarith))).trans ?_
  have e1 : Real.exp (c i - ε * z i) * Real.exp (c i + ε * z i) = Real.exp (c i) ^ 2 := by
    rw [← Real.exp_add, ← Real.exp_natCast_mul]; congr 1; push_cast; ring
  have e2 : Real.exp (c i - ε * z i) * Real.exp t = Real.exp (c i) * Real.exp (t - ε * z i) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have e3 : Real.exp (-t) * Real.exp (c i + ε * z i) = Real.exp (c i) * Real.exp (-(t - ε * z i)) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have e4 : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
  have e5 : (Real.exp (c i - ε * z i) - Real.exp (-t) * p / 2) * (Real.exp (c i + ε * z i) - Real.exp t * p / 2) =
      Real.exp (c i) ^ 2 - Real.exp (c i) * (p / 2) * (Real.exp (t - ε * z i) + Real.exp (-(t - ε * z i))) + p ^ 2 / 4 := by
    linear_combination e1 - p / 2 * e2 - p / 2 * e3 + p ^ 2 / 4 * e4
  rw [e5]
  have q1 := mul_le_mul_of_nonneg_left hy (show 0 ≤ Real.exp (c i) * (p / 2) by positivity)
  have q2 := mul_le_mul_of_nonneg_left hD hE.le
  have q3 : 0 ≤ D * p := mul_nonneg hD0 p0
  nlinarith [sq_nonneg D]

/-- Pairs `(d, y)` with `y` in the outer part `T` of the polygon and `d` close to `-τ y`. -/
def gapSet (T : Set Plane) (τ ρ : ℝ) : Set (Plane × Plane) := {p | p.2 ∈ T ∧ ‖p.1 + τ • p.2‖ ≤ ρ}

lemma measurableSet_gapSet {T : Set Plane} (hT : MeasurableSet T) (τ ρ : ℝ) : MeasurableSet (gapSet T τ ρ) := by
  have h : Measurable fun p : Plane × Plane => ‖p.1 + τ • p.2‖ := by fun_prop
  exact (measurable_snd hT).inter (measurableSet_le h measurable_const)

lemma volume_section_gapSet (T : Set Plane) (τ ρ : ℝ) (y : Plane) :
    volume ((fun x => (x, y)) ⁻¹' gapSet T τ ρ) = T.indicator (fun _ => volume (Metric.closedBall (0 : Plane) ρ)) y := by
  by_cases hy : y ∈ T
  · rw [indicator_of_mem hy, ← Measure.addHaar_closedBall_center volume (-(τ • y)) ρ]
    congr 1; ext x
    rw [Metric.mem_closedBall, dist_eq_norm, sub_neg_eq_add]
    exact ⟨fun h => h.2, fun h => ⟨hy, h⟩⟩
  · rw [indicator_of_notMem hy]
    have : (fun x => (x, y)) ⁻¹' gapSet T τ ρ = ∅ := eq_empty_of_forall_notMem fun x hx => hy hx.1
    rw [this, measure_empty]

lemma lintegral_gapSet {T : Set Plane} (hT : MeasurableSet T) (τ : ℝ) {ρ : ℝ}
    (ha : ∀ p ∈ gapSet T τ ρ, ‖p.1‖ ≤ a) :
    ∫⁻ d in Metric.closedBall 0 a, volume (Prod.mk d ⁻¹' gapSet T τ ρ) =
      volume (Metric.closedBall (0 : Plane) ρ) * volume T := by
  have hG := measurableSet_gapSet hT τ ρ
  have h1 : ∫⁻ d in Metric.closedBall 0 a, volume (Prod.mk d ⁻¹' gapSet T τ ρ) =
      ∫⁻ d, volume (Prod.mk d ⁻¹' gapSet T τ ρ) := by
    refine setLIntegral_eq_of_support_subset ?_
    intro d hd
    obtain ⟨y, hy⟩ := nonempty_of_measure_ne_zero (Function.mem_support.1 hd)
    exact mem_closedBall_zero_iff.2 (ha (d, y) hy)
  rw [h1, ← Measure.prod_apply hG, Measure.prod_apply_symm hG, lintegral_congr (volume_section_gapSet T τ ρ),
    lintegral_indicator_const hT]

variable [Fintype ι]

/-- The outer parts of the cells, of relative width `δ i`. -/
noncomputable def outer (u : ι → Dir) (c : ι → ℝ) (δ : ι → ℝ) : Set Plane := ⋃ i, cellEnd u c i (1 - δ i)

lemma measurableSet_outer (δ : ι → ℝ) : MeasurableSet (outer u c δ) := .iUnion fun i => measurableSet_cellEnd i _

lemma le_volume_outer [DecidableEq ι] (hBM : ∀ q ∈ Icc (1 : ℝ) 3, LogBrunnMinkowski q) (hP : IsPolygon u c) {δ : ι → ℝ}
    (hδ : ∀ i, δ i ∈ Icc (0 : ℝ) 1) :
    (∑ i, weight areaFun u c i * δ i) * (volume (wulff u c)).toReal ≤ (volume (outer u c δ)).toReal := by
  have hB := hP.isBody
  have fin : ∀ i, volume (cellEnd u c i (1 - δ i)) ≠ ∞ := fun i =>
    ((measure_mono inter_subset_left).trans_lt (volume_cell_ne_top hB i).lt_top).ne
  have dj : Pairwise (Function.onFun Disjoint fun i => cellEnd u c i (1 - δ i)) := fun i j hij =>
    (pairwise_disjoint_cell hij).mono inter_subset_left inter_subset_left
  rw [outer, measure_iUnion dj
    (fun i => measurableSet_cellEnd i _), tsum_fintype, ENNReal.toReal_sum fun i _ => fin i, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  refine le_trans ?_ (le_volume_cellEnd hB i (by linarith [(hδ i).2] : 0 ≤ 1 - δ i))
  have h1 := volume_cell hBM hP i
  have h2 : 0 ≤ (volume (cell u c i)).toReal := ENNReal.toReal_nonneg
  rw [mul_right_comm, ← h1]
  nlinarith [(hδ i).1, (hδ i).2, mul_nonneg h2 (mul_nonneg (hδ i).1 (sub_nonneg.2 (hδ i).2))]

end InverseConstants
