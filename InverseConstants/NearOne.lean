/-
Copyright (c) 2026 YK-math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: YK-math
-/
module

public import InverseConstants.PairMean

/-!
# Exponents close to one: the estimate at a fixed scale

The normalized arithmetic mean of the volumes of pairs is at most the volume for the middle polygon plus an error which is
integrable over all scales, and there is a gain at all sufficiently small scales.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal Pointwise

namespace InverseConstants

variable {K L P : Set Plane} {ι : Type} [Fintype ι] {u : ι → Dir} {c z : ι → ℝ} {a k r t ε τ s q κ γ : ℝ} {i : ι} {y : Plane}

/-- A small deformation whose larger area belongs to the minus sign, with a point of an edge with velocity one. -/
structure GainData (u : ι → Dir) (c z : ι → ℝ) (k κ γ ε : ℝ) (i : ι) (y : Plane) : Prop where
  data : PolygonData u c z k
  γ_pos : 0 < γ
  hκ : √2 * κ = 1 + √2 * γ
  κ_lt : κ < 1
  ε_pos : 0 < ε
  ε_le : 16 * ε ≤ k
  round_minus : Round κ (wulff u fun i => c i - ε * z i)
  round_plus : Round κ (wulff u fun i => c i + ε * z i)
  vel : z i = 1
  proj_eq : proj (u i) y = Real.exp (c i)
  norm_le : ‖y‖ ≤ 1
  mem : Real.exp ε • y ∈ wulff u fun i => c i + ε * z i
  vol : (volume (wulff u fun i => c i + ε * z i)).toReal ≤ (volume (wulff u fun i => c i - ε * z i)).toReal

namespace GainData

variable (G : GainData u c z k κ γ ε i y)

include G

omit [Fintype ι] in
lemma γ_le : γ ≤ 1 := by
  have s1' : 1 ≤ √2 := Real.one_le_sqrt.2 (by norm_num)
  have := G.hκ; have := G.κ_lt; have := G.γ_pos
  have s1 : √2 ≤ 3 / 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  nlinarith

omit [Fintype ι] in
lemma ε_le' : 16 * ε ≤ 1 := G.ε_le.trans G.data.k_le

omit [Fintype ι] in
lemma ball_minus : Metric.closedBall 0 (k / 2) ⊆ wulff u fun i => c i - ε * z i :=
  G.data.ball_line (ε := ε) (by linarith [G.ε_le', G.ε_pos]) fun i => by have := G.data.mul_le G.ε_pos.le i; linarith

omit [Fintype ι] in
lemma ball_plus : Metric.closedBall 0 (k / 2) ⊆ wulff u fun i => c i + ε * z i :=
  G.data.ball_line (ε := ε) (by linarith [G.ε_le', G.ε_pos]) fun i => by have := G.data.mul_le G.ε_pos.le i; linarith

omit [Fintype ι] in
lemma sub_plus : (wulff u fun i => c i - ε * z i) ⊆ Real.exp (2 * ε) • wulff u fun i => c i + ε * z i :=
  wulff_sub_subset fun i => by have := G.data.mul_le G.ε_pos.le i; linarith

omit [Fintype ι] in
lemma sub_minus : (wulff u fun i => c i + ε * z i) ⊆ Real.exp (2 * ε) • wulff u fun i => c i - ε * z i :=
  wulff_sub_subset fun i => by have := G.data.mul_le G.ε_pos.le i; linarith

lemma vol_le : (volume (wulff u fun i => c i - ε * z i)).toReal ≤ 2 * (volume (wulff u c)).toReal ∧
    (volume (wulff u fun i => c i + ε * z i)).toReal ≤ 2 * (volume (wulff u c)).toReal := by
  have hB := G.data.poly.isBody
  have V0 := hB.volume_toReal_pos
  have e1 := G.ε_le'
  have e4 : Real.exp (2 * ε) ≤ 2 := by
    have h2 := Real.add_one_le_exp (-(2 * ε))
    have h3 : Real.exp (2 * ε) * Real.exp (-(2 * ε)) = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos (2 * ε)]
  have v1 := hB.volume_le_of_subset (s := ε) (wulff_sub_subset (u := u) (c' := fun i => c i - ε * z i) fun i => by
    have := G.data.mul_le G.ε_pos.le i; linarith)
  have v2 := hB.volume_le_of_subset (s := ε) (wulff_sub_subset (u := u) (c' := fun i => c i + ε * z i) fun i => by
    have := G.data.mul_le G.ε_pos.le i; linarith)
  exact ⟨v1.trans (mul_le_mul_of_nonneg_right e4 V0.le), v2.trans (mul_le_mul_of_nonneg_right e4 V0.le)⟩

lemma sqrt_vol_le : √((volume (wulff u fun i => c i - ε * z i)).toReal * (volume (wulff u fun i => c i + ε * z i)).toReal) ≤
    2 * (volume (wulff u c)).toReal := by
  have V0 := G.data.poly.isBody.volume_toReal_pos
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  rw [sq]
  exact mul_le_mul G.vol_le.1 G.vol_le.2 ENNReal.toReal_nonneg (by positivity)

omit [Fintype ι] in
lemma volume_le_four : (volume (wulff u c)).toReal ≤ 4 := by
  have h : (volume (wulff u c)).toReal ≤ (volume (Metric.closedBall (0 : Plane) 1)).toReal :=
    ENNReal.toReal_mono measure_closedBall_lt_top.ne (measure_mono fun x hx => by
      rw [mem_closedBall_zero_iff]; exact G.data.le x hx)
  rw [volume_closedBall_toReal zero_le_one] at h
  linarith [Real.pi_le_four]

/-- The gain on the ball of translations. -/
lemma sqrt_le_of_mem (hBM : ∀ q ∈ Icc (1 : ℝ) 3, LogBrunnMinkowski q) (ha : 0 < a) (har : 200 * a ≤ k * γ) {d : Plane}
    (hd : d ∈ Metric.closedBall ((a / 2) • y) (a * k / 8)) (hd' : ‖d‖ ≤ a) :
    √(covR (wulff u fun i => c i - ε * z i) d * covR (wulff u fun i => c i + ε * z i) d) ≤
      covR (wulff u c) d * (1 - γ * ε ^ 2 / 256) := by
  have hk := G.data.k_pos
  have hk1 := G.data.k_le
  have hε := G.ε_pos
  have hε1 := G.ε_le'
  have hK := G.data.isBody_line' ε
  have hL := G.data.isBody_line ε
  have ak : 200 * a ≤ k := har.trans (mul_le_of_le_one_right hk.le G.γ_le)
  refine G.data.sqrt_covR_le hBM G.γ_pos G.hκ G.κ_lt hε (by linarith) G.round_minus G.round_plus (by linarith) ?_
  have pL : proj (u i) (Real.exp ε • y) = supp (wulff u fun i => c i + ε * z i) (u i) := by
    refine le_antisymm (hL.proj_le_supp G.mem _) ((supp_wulff_le hL i).trans (le_of_eq ?_))
    rw [proj_smul, abs_of_pos (Real.exp_pos _), G.proj_eq, ← Real.exp_add, G.vel]; ring_nf
  refine le_logDist_sliceBody hK hL (half_pos hk) G.ball_minus G.ball_plus hε (by linarith) G.sub_plus G.sub_minus G.vol
    (θ := u i) ?_ (by linarith) ?_
  · rw [← pL, proj_smul, abs_of_pos (Real.exp_pos _), G.proj_eq]
    calc _ ≤ Real.exp (2 * ε) * Real.exp (c i - ε * z i) := by gcongr; exact supp_wulff_le hK i
      _ = _ := by rw [← Real.exp_add, ← Real.exp_add, G.vel]; ring_nf
  · refine hL.le_supp_sliceBody (half_pos hk) G.ball_plus (by linarith) G.mem pL (τ := a / 2) (by linarith) (by linarith) ?_
    have e1 : Real.exp ε - 1 ≤ 2 * ε := by
      have := Real.abs_exp_sub_one_le (x := ε) (by rw [abs_of_pos hε]; linarith)
      rw [abs_of_pos hε] at this
      linarith [le_abs_self (Real.exp ε - 1)]
    have e2 : 0 ≤ Real.exp ε - 1 := by linarith [Real.one_le_exp hε.le]
    have e3 : (a / 2) • Real.exp ε • y - d = (a / 2 * (Real.exp ε - 1)) • y - (d - (a / 2) • y) := by module
    rw [mem_closedBall_iff_norm] at hd
    rw [e3]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have : a / 2 * (Real.exp ε - 1) * ‖y‖ ≤ a / 2 * (2 * ε) * 1 := by
      have := G.norm_le
      gcongr
    have := G.ε_le
    nlinarith

/-- **The estimate at the scale `a`.** -/
theorem pairMean_le (hBM : ∀ q ∈ Icc (1 : ℝ) 3, LogBrunnMinkowski q) (h4 : VolumeLogBrunnMinkowski 4) (ha : 0 < a) :
    pairMean (wulff u fun i => c i - ε * z i) (wulff u fun i => c i + ε * z i)
        (pairVol (wulff u fun i => c i - ε * z i) a) (pairVol (wulff u fun i => c i + ε * z i) a) ≤
      pairVol (wulff u c) a - (if 200 * a ≤ k * γ then (volume (wulff u c)).toReal * k ^ 2 / 2 ^ 14 * γ * ε ^ 2 * a ^ 2 else 0) +
        2 ^ 23 * (volume (wulff u c)).toReal / k ^ 4 * ε ^ 2 * min 1 (a ^ 4) := by
  have hk := G.data.k_pos
  have hk1 := G.data.k_le
  have hε := G.ε_pos
  have hε1 := G.ε_le'
  have hB := G.data.poly.isBody
  have hK := G.data.isBody_line' ε
  have hL := G.data.isBody_line ε
  have ak : 200 * a ≤ k * γ → 200 * a ≤ k := fun h => h.trans (mul_le_of_le_one_right hk.le G.γ_le)
  have V0 := hB.volume_toReal_pos
  have S := G.sqrt_vol_le
  have hp := Real.pi_pos
  have hp4 := Real.pi_le_four
  have hp3 := Real.pi_gt_three
  have γ0 := G.γ_pos
  have k2 : k ^ 2 ≤ 1 := pow_le_one₀ hk.le hk1
  have k4 : k ^ 4 ≤ 1 := pow_le_one₀ hk.le hk1
  by_cases h8 : 8 * a ≤ k
  · have a4 : min 1 (a ^ 4) = a ^ 4 := min_eq_right (pow_le_one₀ ha.le (by linarith))
    rw [a4]
    have err : √((volume (wulff u fun i => c i - ε * z i)).toReal * (volume (wulff u fun i => c i + ε * z i)).toReal) *
        (64 * (2 * ε) ^ 2 * a ^ 2 / (k / 2) ^ 2) * (Real.pi * a ^ 2) ≤ 2 ^ 23 * (volume (wulff u c)).toReal / k ^ 4 * ε ^ 2 * a ^ 4 := by
      calc _ ≤ 2 * (volume (wulff u c)).toReal * (64 * (2 * ε) ^ 2 * a ^ 2 / (k / 2) ^ 2) * (4 * a ^ 2) := by gcongr
        _ = (volume (wulff u c)).toReal * ε ^ 2 * a ^ 4 / k ^ 4 * (8192 * k ^ 2) := by field_simp; ring
        _ ≤ (volume (wulff u c)).toReal * ε ^ 2 * a ^ 4 / k ^ 4 * 2 ^ 23 := by gcongr; linarith
        _ = _ := by ring
    have mid : ∀ d ∈ Metric.closedBall (0 : Plane) a, √(covR (wulff u fun i => c i - ε * z i) d * covR (wulff u fun i => c i + ε * z i) d) ≤
        covR (wulff u c) d := fun d hd => by
      rw [mem_closedBall_zero_iff] at hd
      exact Real.sqrt_le_iff.2 ⟨covR_nonneg _ _, G.data.covR_mul_le hBM (by linarith) hε.le (by linarith)⟩
    split_ifs with h
    · have sub : Metric.closedBall ((a / 2) • y) (a * k / 8) ⊆ Metric.closedBall 0 a := by
        refine Metric.closedBall_subset_closedBall' ?_
        rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (by linarith)]
        have := mul_le_mul_of_nonneg_left G.norm_le (show 0 ≤ a / 2 by linarith)
        nlinarith
      have M := pairMean_pairVol_le_of_slices hK hL hB (half_pos hk) G.ball_minus G.ball_plus (s := 2 * ε) (by linarith) (by linarith)
        G.sub_plus G.sub_minus ha.le (by linarith) Metric.isClosed_closedBall.measurableSet sub
        (η := (volume (wulff u c)).toReal / 2 * (γ * ε ^ 2 / 256)) fun d hd => by
          by_cases hdB : d ∈ Metric.closedBall ((a / 2) • y) (a * k / 8)
          · rw [indicator_of_mem hdB]
            rw [mem_closedBall_zero_iff] at hd
            refine (G.sqrt_le_of_mem hBM ha h hdB hd).trans ?_
            have := mul_le_mul_of_nonneg_right (hB.half_le_covR hk G.data.ball (d := d) (by linarith))
              (show 0 ≤ γ * ε ^ 2 / 256 by positivity)
            linarith
          · rw [indicator_of_notMem hdB, sub_zero]; exact mid d hd
      have vb : (volume (Metric.closedBall ((a / 2) • y) (a * k / 8))).toReal = Real.pi * (a * k / 8) ^ 2 := by
        rw [Measure.addHaar_closedBall_center, volume_closedBall_toReal (by positivity)]
      rw [vb] at M
      have gain : (volume (wulff u c)).toReal * k ^ 2 / 2 ^ 14 * γ * ε ^ 2 * a ^ 2 ≤
          (volume (wulff u c)).toReal / 2 * (γ * ε ^ 2 / 256) * (Real.pi * (a * k / 8) ^ 2) := by
        have : 0 ≤ (volume (wulff u c)).toReal * k ^ 2 * γ * ε ^ 2 * a ^ 2 := by positivity
        nlinarith
      linarith
    · have M := pairMean_pairVol_le_of_slices hK hL hB (half_pos hk) G.ball_minus G.ball_plus (s := 2 * ε) (by linarith) (by linarith)
        G.sub_plus G.sub_minus ha.le (by linarith) MeasurableSet.empty (empty_subset _) (η := 0) fun d hd => by
          simpa using mid d hd
      simp only [measure_empty, ENNReal.toReal_zero, mul_zero] at M
      linarith
  · have hn : ¬ 200 * a ≤ k * γ := fun h => h8 (by linarith [ak h])
    rw [ite_eq_right hn, sub_zero]
    have M := pairMean_pairVol_le hK hL (s := 2 * ε) (by linarith) (by linarith) G.sub_plus G.sub_minus ha.le G.vol_le.1 G.vol_le.2
    have mid : √(pairVol (wulff u fun i => c i - ε * z i) a * pairVol (wulff u fun i => c i + ε * z i) a) ≤ pairVol (wulff u c) a := by
      have := pairVol_mul_le h4 hK hL hB (fun x hx => mem_wulff_of_sq_le hK hL hx) ha ha
      rw [Real.sqrt_mul_self ha.le] at this
      exact Real.sqrt_le_iff.2 ⟨pairVol_nonneg _ _, this⟩
    refine M.trans (add_le_add mid ?_)
    have m1 : k ^ 4 / 4096 ≤ min 1 (a ^ 4) := by
      refine le_min (by linarith) ?_
      have := pow_le_pow_left₀ (by positivity) (show k / 8 ≤ a by linarith) 4
      calc _ = (k / 8) ^ 4 := by ring
        _ ≤ _ := this
    have V4 := G.volume_le_four
    calc _ ≤ 2 * (volume (wulff u c)).toReal * (18 * (2 * ε) ^ 2 * (2 * 4)) := by gcongr
      _ ≤ 2 ^ 23 * (volume (wulff u c)).toReal * ε ^ 2 / 4096 := by
        have : 0 ≤ (volume (wulff u c)).toReal * ε ^ 2 := by positivity
        nlinarith
      _ = 2 ^ 23 * (volume (wulff u c)).toReal / k ^ 4 * ε ^ 2 * (k ^ 4 / 4096) := by field_simp
      _ ≤ _ := by gcongr

end GainData

end InverseConstants
