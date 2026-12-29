/-
Copyright (c) 2026 YK-math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: YK-math
-/
module

public import InverseConstants.HighPolygon
public import InverseConstants.NetIntegral
public import InverseConstants.BoxCrit

@[expose] public section

/-!
# The best constant at exponents close to three, for a fixed ratio

The upper bound by the rectangles is sharp: for ratios in a compact part of `(0, 1/√2]` the best constant of the exponent `q`
is at least `(3 - q) * (dPlus H - ε)`, where `H` is the largest side ratio of the rectangles of the class.
-/

open Set Filter Topology MeasureTheory

namespace InverseConstants

variable {k κ ε : ℝ}

lemma continuousOn_coefL : ContinuousOn coefL (Ioi 0) := fun x hx => by
  have hx0 : x ≠ 0 := (mem_Ioi.1 hx).ne'
  have h1 : ContinuousAt (fun x : ℝ => x⁻¹) x := continuousAt_inv₀ hx0
  have h2 : (1 + x⁻¹ ^ 2 : ℝ) ≠ 0 := by positivity
  unfold coefL
  exact ((continuousAt_id.mul (Real.continuous_arctan.continuousAt.comp h1)).sub
    (((continuousAt_id.pow 2).div_const 2).mul ((continuousAt_const.add (h1.pow 2)).log h2))).continuousWithinAt

lemma continuousOn_dPlus : ContinuousOn dPlus (Ioi 0) := by
  unfold dPlus
  refine continuousOn_const.mul (((continuousOn_coefL.comp ?_ ?_).add continuousOn_coefL).sub continuousOn_const)
  · exact continuousOn_inv₀.mono fun x hx => (mem_Ioi.1 hx).ne'
  · exact fun x hx => inv_pos.2 hx

lemma one_le_sideRatio (hκ : 0 < κ) (h : κ ≤ 1 / √2) : 1 ≤ sideRatio κ := by
  refine Real.le_sqrt_of_sq_le ?_
  have h2 : √2 ≤ κ⁻¹ := by rw [le_inv_comm₀ (by positivity) hκ, ← one_div]; exact h
  have h3 := pow_le_pow_left₀ (Real.sqrt_nonneg 2) h2 2
  rw [Real.sq_sqrt (by norm_num)] at h3
  linarith

/-- The side ratios allowed near the parallelograms are close to the largest side ratio of the rectangles. -/
lemma sideBound_sub_le (hk : 0 < k) (hkκ : k ≤ κ) (h : κ ≤ 1 / √2) {s : ℝ} (hs : 0 ≤ s) (hs1 : 16 * s ≤ 1) :
    sideRatio κ ≤ sideBound κ s ∧ sideBound κ s - sideRatio κ ≤ k⁻¹ ^ 2 * (32 * s) := by
  have hκ := hk.trans_le hkκ
  have h1 := one_le_sideRatio hκ h
  have hi : κ⁻¹ ^ 2 ≤ k⁻¹ ^ 2 := by gcongr
  have e0 : 1 ≤ Real.exp (16 * s) := Real.one_le_exp (by positivity)
  have e1 : Real.exp (16 * s) - 1 ≤ 32 * s := by
    have := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := 16 * s) (by rw [abs_of_nonneg (by positivity)]; exact hs1))).2
    nlinarith
  have hle : sideRatio κ ≤ sideBound κ s := by
    refine Real.sqrt_le_sqrt ?_
    have : 0 ≤ κ⁻¹ ^ 2 := by positivity
    nlinarith
  refine ⟨hle, ?_⟩
  have h0 : 0 ≤ κ⁻¹ ^ 2 - 1 := by
    by_contra hn
    have : sideRatio κ = 0 := Real.sqrt_eq_zero_of_nonpos (not_le.1 hn).le
    linarith
  have s1 : sideRatio κ ^ 2 = κ⁻¹ ^ 2 - 1 := Real.sq_sqrt h0
  have s2 : sideBound κ s ^ 2 = κ⁻¹ ^ 2 * Real.exp (16 * s) - 1 := Real.sq_sqrt (by
    have : 0 ≤ κ⁻¹ ^ 2 := by positivity
    nlinarith)
  have e : sideBound κ s ^ 2 - sideRatio κ ^ 2 ≤ k⁻¹ ^ 2 * (32 * s) := by
    rw [s1, s2]
    calc _ = κ⁻¹ ^ 2 * (Real.exp (16 * s) - 1) := by ring
      _ ≤ _ := by gcongr
  nlinarith

/-- The value of the rectangles is uniformly continuous in the allowed error of the side ratio. -/
lemma exists_dPlus_sideBound (hk : 0 < k) (hε : 0 < ε) :
    ∃ s₀ > 0, ∀ κ, k ≤ κ → κ ≤ 1 / √2 → ∀ s, 0 ≤ s → s ≤ s₀ → dPlus (sideRatio κ) - ε ≤ dPlus (sideBound κ s) := by
  have hc : ContinuousOn dPlus (Icc 1 (2 / k)) := continuousOn_dPlus.mono fun x hx => one_pos.trans_le hx.1
  obtain ⟨d, hd, h⟩ := Metric.uniformContinuousOn_iff.1 (isCompact_Icc.uniformContinuousOn_of_continuous hc) ε hε
  refine ⟨min (1 / 16) (d / (64 * k⁻¹ ^ 2)), by positivity, fun κ hkκ hκ s hs hs0 => ?_⟩
  have s1 := hs0.trans (min_le_left _ _)
  have s2 := hs0.trans (min_le_right _ _)
  rw [le_div_iff₀ (by positivity)] at s2
  obtain ⟨a1, a2⟩ := sideBound_sub_le hk hkκ hκ hs (by linarith)
  have a0 := one_le_sideRatio (hk.trans_le hkκ) hκ
  have a3 := sideBound_le hk hkκ (s := s) (by linarith)
  have := h (sideRatio κ) ⟨a0, a1.trans a3⟩ (sideBound κ s) ⟨a0.trans a1, a3⟩ (by
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith)]; linarith)
  rw [Real.dist_eq] at this
  linarith [(abs_lt.1 this).2]

/-- **The upper end, lower bound for a fixed ratio.** The volume inequality in dimension four is used for the polygons whose
area functional does not have a small second variation. -/
theorem exists_le_bestConst_high (hBM : ∀ q ∈ Icc (1 : ℝ) 3, LogBrunnMinkowski q) (h4 : VolumeLogBrunnMinkowski 4)
    (hk : 0 < k) (hε : 0 < ε) : ∃ b₀ > 0, ∀ q : Icc (1 : ℝ) 3, 3 - (q : ℝ) ≤ b₀ → ∀ κ, k ≤ κ → κ ≤ 1 / √2 →
      (3 - (q : ℝ)) * (dPlus (sideRatio κ) - ε) ≤ bestConst (ExpLaw.single q) κ := by
  have r2 : (1 : ℝ) / √2 < 1 := by
    rw [div_lt_one (by positivity)]; exact Real.lt_sqrt_of_sq_lt (by norm_num)
  by_cases hk1 : k ≤ 1
  swap
  · exact ⟨1, one_pos, fun q _ κ h1 h2 => by linarith⟩
  obtain ⟨C, hC, h⟩ := exists_high_polygon hBM hk hk1
  obtain ⟨m, hm, hA⟩ := exists_mul_curv_area_le hBM h4 hk
  obtain ⟨s₀, hs0, hd⟩ := exists_dPlus_sideBound hk (half_pos hε)
  set s := min (min s₀ (5 / 64)) (ε / (4 * (C + 1))) with hs
  have sp : 0 < s := by positivity
  have s1 : s ≤ s₀ := (min_le_left _ _).trans (min_le_left _ _)
  have s2 : s ≤ 5 / 64 := (min_le_left _ _).trans (min_le_right _ _)
  have s3 : s ≤ ε / (4 * (C + 1)) := min_le_right _ _
  refine ⟨min (min (1 / 2) (ε / (4 * (C + 1)))) (m * s ^ 2 / 2), by positivity, fun q hq κ hkκ hκ => ?_⟩
  have q1 := hq.trans ((min_le_left _ _).trans (min_le_left _ _))
  have q2 := hq.trans ((min_le_left _ _).trans (min_le_right _ _))
  have q3 := hq.trans (min_le_right _ _)
  have hκ0 := hk.trans_le hkκ
  have hκ1 := hκ.trans_lt r2
  have qb : 0 ≤ 3 - (q : ℝ) := by linarith [q.2.2]
  have qa : 0 ≤ (q : ℝ) - 1 := by linarith [q.2.1]
  have L := logFunctional_logChord (ExpLaw.single q) hBM
  have LA := logFunctional_logChord (ExpLaw.single expOne) hBM
  rw [(threeInfima _ hBM hκ0.le hκ1).2.2]
  refine le_csInf (nonempty_polygonValues hκ0.le hκ1) ?_
  rintro _ ⟨ι, _, u, c, z, hP, hr, hz, rfl⟩
  classical
  have hdh := dPlus_le_half (one_pos.trans_le (one_le_sideRatio hκ0 hκ))
  rcases le_or_gt (√(2 * curv areaFun u c z)) s with hs' | hs'
  · rcases qb.eq_or_lt with h0 | h0
    · rw [← h0, zero_mul]; exact L.curv_nonneg hP z
    · refine le_trans ?_ (h q (β := 3 - q) (by ring) hP (fun θ φ => (hr θ φ).le) hkκ hz sp hs' (by linarith) h0 q1)
      refine mul_le_mul_of_nonneg_left ?_ qb
      have := hd κ hkκ hκ s sp.le s1
      have e : C * (s + (3 - q)) ≤ ε / 2 := by
        calc _ ≤ (C + 1) * (ε / (4 * (C + 1)) + ε / (4 * (C + 1))) := by gcongr; linarith
          _ = _ := by field_simp; ring
      linarith
  · obtain ⟨σ, a, H, -, e⟩ := exists_normalized_all hk hkκ hκ1 hP hr hz
    have h1 := hA H q
    rw [e L, e LA] at h1
    have h2 : s ^ 2 < 2 * curv areaFun u c z := (Real.lt_sqrt sp.le).1 hs'
    have h3 := mul_nonneg qa qb
    have h4 : m * (s ^ 2 / 2) ≤ m * (curv areaFun u c z + ((q : ℝ) - 1) * (3 - q)) := by gcongr; linarith
    have h5 : (3 - (q : ℝ)) * (dPlus (sideRatio κ) - ε) ≤ (3 - q) * 1 := by gcongr; linarith
    linarith

end InverseConstants
