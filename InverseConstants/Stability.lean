/-
Copyright (c) 2026 YK-math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: YK-math
-/
module


public import InverseConstants.DualNorm

@[expose] public section

/-!
# The stability estimate and the bodies with equal observations

`exists_stability` is the chain of inequalities between the derivative distance of two bodies, the midpoint deficit, the
pairing and the dual norm of the difference of the two normalized cone chord measures, with constants that depend only on the
lower bound for the ratio. The lower estimates use the four dimensional volume inequality `VolumeLogBrunnMinkowski 4` as a
hypothesis, through the comparison of the deficits of different exponents; the upper estimates do not.
-/

open Set Filter Topology MeasureTheory
open scoped NNReal Pointwise

namespace InverseConstants

variable {K L : Set Plane} {k κ : ℝ}

lemma endDefect_le_one (P : ExpLaw) : endDefect P ≤ 1 := by
  have := integral_mono (μ := P.law) (integrable_endDefect P) (integrable_const (1 : ℝ)) fun q => by
    show (q - 1) * (3 - q) ≤ 1
    nlinarith [sq_nonneg (q - 2)]
  simpa [endDefect] using this

/-- Every body has a positive ratio of the smallest and the largest support. -/
lemma IsBody.exists_round (hK : IsBody K) : ∃ k > 0, k ≤ 1 ∧ Round k K := by
  obtain ⟨i, j, hi, hj, -⟩ := exists_extreme hK.continuous_logSupp
  have r : Round (Real.exp (logSupp K j - logSupp K i)) K := fun θ φ => by
    rw [← hK.exp_logSupp θ, ← hK.exp_logSupp φ, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith [hi θ, hj φ])
  exact ⟨_, Real.exp_pos _, r.le_one hK, r⟩

/-- Two bodies at derivative distance zero are dilates of each other. -/
lemma exists_smul_of_shapeDist_eq_zero (hK : IsBody K) (hL : IsBody L) (h : shapeDist K L = 0) : ∃ a : ℝ, L = Real.exp a • K := by
  refine ⟨logSupp L ((0 : ℝ) : Dir) - logSupp K ((0 : ℝ) : Dir), ?_⟩
  have e : logSupp L = fun θ => logSupp K θ + (logSupp L ((0 : ℝ) : Dir) - logSupp K ((0 : ℝ) : Dir)) := by
    funext θ
    have := (dirLip_sub hK hL).sq_sub_le θ ((0 : ℝ) : Dir)
    rw [← shapeDist_sq, h] at this
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (le_antisymm (this.trans_eq (by ring)) (sq_nonneg _))
    linarith
  conv_lhs => rw [← hL.wulff_logSupp, e, wulff_id_add, hK.wulff_logSupp]

/-- The distances of two bodies and the deficit of the area. -/
theorem exists_shape_compare (hBM : ∀ q ∈ Icc (1 : ℝ) 3, LogBrunnMinkowski q) (hk : 0 < k) :
    ∃ C > 0, ∀ {K L : Set Plane}, IsBody K → IsBody L → Round k K → Round k L →
      shapeDist K L ^ 2 ≤ C * (deficit areaFun K L + logDist K L ^ 2) ∧
        deficit areaFun K L + logDist K L ^ 2 ≤ C * shapeDist K L ^ 2 ∧ shapeDist K L ^ 2 ≤ C * logDist K L := by
  obtain ⟨C₁, hC₁, h1⟩ := exists_shapeDist_sq_le hBM hk
  obtain ⟨C₂, hC₂, h2⟩ := exists_dualNorm_le hBM hk
  have H := logFunctional_logChord (ExpLaw.single expOne) hBM
  refine ⟨C₁ * (1 + |Real.log k|) + C₂ + 1, by positivity, fun {K L} hK hL rK rL => ?_⟩
  have := H.prob hK; have := H.prob hL
  have D0 : 0 ≤ deficit areaFun K L := H.deficit_nonneg hK hL
  have D1 : deficit areaFun K L ≤ logDist K L := H.deficit_le hK hL
  have d0 := hK.logDist_nonneg hL
  have d1 := pow_le_pow_left₀ d0 (logDist_le_shapeDist hK hL) 2
  have r0 := shapeDist_nonneg K L
  have e1 := h1 hK hL rK rL
  have e2 := mul_le_mul_of_nonneg_left (h2 hK hL rK rL (ExpLaw.single expOne)) r0
  have e3 := (dirLip_sub hK hL).pair_le_dualNorm ((ExpLaw.single expOne).cone K) ((ExpLaw.single expOne).cone L)
  have e4 : 4 * deficit areaFun K L ≤ _ := H.four_deficit_le hK hL
  change _ ≤ shapeDist K L * _ at e3
  have l1 : logDist K L ≤ |Real.log k| := (logDist_le_log hK hL hk rK rL).trans (neg_le_abs _)
  have l2 : logDist K L ^ 2 ≤ |Real.log k| * logDist K L := by rw [sq]; exact mul_le_mul_of_nonneg_right l1 d0
  have a0 := abs_nonneg (Real.log k)
  have p := sq_nonneg (shapeDist K L)
  refine ⟨?_, ?_, ?_⟩
  · have : 0 ≤ (C₁ * |Real.log k| + C₂ + 1) * (deficit areaFun K L + logDist K L ^ 2) := by positivity
    linarith
  · have : 0 ≤ C₁ * (1 + |Real.log k|) * shapeDist K L ^ 2 := by positivity
    have : 0 ≤ C₂ * shapeDist K L ^ 2 := by positivity
    linarith
  · have h3 := mul_le_mul_of_nonneg_left (add_le_add D1 l2) hC₁.le
    have : 0 ≤ (C₂ + 1) * logDist K L := by positivity
    linarith

/-- **The deficit of every law is comparable with the deficit of the area and the squared derivative distance.** -/
theorem exists_compare_shape (hBM : ∀ q ∈ Icc (1 : ℝ) 3, LogBrunnMinkowski q) (h4 : VolumeLogBrunnMinkowski 4) (hk : 0 < k) :
    ∃ c > 0, ∃ C > 0, ∀ {K L : Set Plane}, IsBody K → IsBody L → Round k K → Round k L → ∀ P : ExpLaw,
      c * (deficit areaFun K L + endDefect P * shapeDist K L ^ 2) ≤ deficit (logChord P.law) K L ∧
        deficit (logChord P.law) K L ≤ C * (deficit areaFun K L + endDefect P * shapeDist K L ^ 2) := by
  obtain ⟨c, hc, C, hC, h⟩ := exists_compare_law hBM h4 hk
  obtain ⟨C₁, hC₁, h1⟩ := exists_shapeDist_sq_le hBM hk
  refine ⟨c / (1 + C₁), by positivity, C, hC, fun {K L} hK hL rK rL P => ?_⟩
  obtain ⟨a, b⟩ := h hK hL rK rL P
  have H := logFunctional_logChord (ExpLaw.single expOne) hBM
  have D0 : 0 ≤ deficit areaFun K L := H.deficit_nonneg hK hL
  have e0 := endDefect_nonneg P
  have e1 := endDefect_le_one P
  have d1 := pow_le_pow_left₀ (hK.logDist_nonneg hL) (logDist_le_shapeDist hK hL) 2
  constructor
  · refine le_trans ?_ a
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hc.le
    have m1 := mul_le_mul_of_nonneg_left (h1 hK hL rK rL) e0
    have m2 := mul_nonneg (mul_nonneg hC₁.le (sub_nonneg.2 e1)) D0
    have m3 := mul_nonneg e0 (sq_nonneg (logDist K L))
    nlinarith
  · exact b.trans (mul_le_mul_of_nonneg_left (by have := mul_le_mul_of_nonneg_left d1 e0; linarith) hC.le)

/-- **The stability estimate.** The constants depend only on the lower bound `k` for the ratio of the smallest and the largest
support. -/
theorem exists_stability (hBM : ∀ q ∈ Icc (1 : ℝ) 3, LogBrunnMinkowski q) (h4 : VolumeLogBrunnMinkowski 4) (hk : 0 < k) :
    ∃ c > 0, ∃ C₀ > 0, ∃ C > 0, ∀ {κ : ℝ}, k ≤ κ → κ < 1 → ∀ {K L : Set Plane}, IsBody K → IsBody L → Round κ K → Round κ L →
      ∀ (P : ExpLaw) {μ η : Measure Dir} [IsProbabilityMeasure μ] [IsProbabilityMeasure η],
        IsFirstVariation P.law K μ → IsFirstVariation P.law L η →
        c * ((max (κ - 1 / √2) 0 + endDefect P) * shapeDist K L ^ 2 +
            max (shapeDist K L - C₀ * max (1 / √2 - κ) 0) 0 ^ 3) ≤ 4 * deficit (logChord P.law) K L ∧
          4 * deficit (logChord P.law) K L ≤
            ∫ θ, (logSupp L θ - logSupp K θ) ∂μ - ∫ θ, (logSupp L θ - logSupp K θ) ∂η ∧
          ∫ θ, (logSupp L θ - logSupp K θ) ∂μ - ∫ θ, (logSupp L θ - logSupp K θ) ∂η ≤ shapeDist K L * dualNorm μ η ∧
          shapeDist K L * dualNorm μ η ≤ C * shapeDist K L ^ 2 := by
  obtain ⟨c, hc, C', hC', h⟩ := exists_compare_law hBM h4 hk
  obtain ⟨C₁, hC₁, h1⟩ := exists_shapeDist_sq_le hBM hk
  obtain ⟨C₀, hC₀, C₂, hC₂, h2⟩ := exists_shape_cube_le hBM hk
  obtain ⟨C, hC, h3⟩ := exists_dualNorm_le hBM hk
  refine ⟨c / (30 * C₁ + C₂), by positivity, C₀, hC₀, C, hC, fun {κ} hkκ hκ1 {K L} hK hL rK rL P μ η _ _ hμ hη => ?_⟩
  have H := logFunctional_logChord P hBM
  have H1 := logFunctional_logChord (ExpLaw.single expOne) hBM
  have := H.prob hK; have := H.prob hL
  obtain rfl := hμ.eq (isFirstVariation_cone P hK)
  obtain rfl := hη.eq (isFirstVariation_cone P hL)
  have κ0 : 0 < κ := hk.trans_le hkκ
  have rK' := rK.mono hK hkκ
  have rL' := rL.mono hL hkκ
  have D0 : 0 ≤ deficit areaFun K L := H1.deficit_nonneg hK hL
  have d0 := hK.logDist_nonneg hL
  have e0 := endDefect_nonneg P
  have e1 := endDefect_le_one P
  have r0 := shapeDist_nonneg K L
  have J0 := H.deficit_nonneg hK hL
  refine ⟨?_, H.four_deficit_le hK hL, (dirLip_sub hK hL).pair_le_dualNorm _ _, ?_⟩
  · have r2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have r2l : (1.414 : ℝ) ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
    have ei : 1 / √2 = √2 / 2 := by field_simp; linarith
    have cu := h2 hkκ hK hL rK rL
    set g := max (κ - 1 / √2) 0 with hg
    have g0 : 0 ≤ g := le_max_right _ _
    have g1 : g ≤ 1 := max_le (by have : 0 < 1 / √2 := by positivity
                                  linarith) zero_le_one
    have gd : g * logDist K L ^ 2 ≤ 28 * deficit areaFun K L := by
      rcases d0.eq_or_lt with d | d
      · rw [← d]; linarith
      rcases le_or_gt κ (1 / √2) with a | a
      · rw [hg, max_eq_right (by linarith)]; linarith
      have q1 := bestConst_mul_le hBM (ExpLaw.single expOne) κ0.le hκ1 (K := K) (L := L) ⟨hK, hL, rK, rL, d⟩
      have q2 := mul_le_mul_of_nonneg_right (bestConst_area_ge hBM κ0.le hκ1) (sq_nonneg (logDist K L))
      have q3 := q2.trans q1
      change _ ≤ 8 * deficit areaFun K L at q3
      have eg : g = κ - 1 / √2 := max_eq_left (by linarith)
      have hκ2 : 1 ≤ 2 * κ ^ 2 := by
        have := pow_le_pow_left₀ (by positivity) a.le 2
        rw [div_pow, one_pow, r2] at this; linarith
      have q4 : 2 / 7 * g ≤ 2 * κ ^ 2 / Real.pi * (√2 * κ - 1) := by
        have w : g ≤ √2 * κ - 1 := by rw [eg, ei]; rw [ei] at a; nlinarith
        have w2 : (2 : ℝ) / 7 ≤ 2 * κ ^ 2 / Real.pi := by
          rw [div_le_div_iff₀ (by norm_num) Real.pi_pos]; linarith [Real.pi_lt_d2]
        exact mul_le_mul w2 w g0 (by positivity)
      have := mul_le_mul_of_nonneg_right q4 (sq_nonneg (logDist K L))
      linarith
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have a1 := (h hK hL rK' rL' P).1
    have a2 := mul_le_mul_of_nonneg_left (h1 hK hL rK' rL') (add_nonneg g0 e0)
    have m1 := mul_nonneg (sub_nonneg.2 g1) D0
    have m2 := mul_nonneg (sub_nonneg.2 e1) D0
    have m3 := mul_nonneg e0 (sq_nonneg (logDist K L))
    have a3 : (g + endDefect P) * (deficit areaFun K L + logDist K L ^ 2) ≤ 30 * (deficit areaFun K L + endDefect P * logDist K L ^ 2) := by
      linarith
    have a4 := mul_le_mul_of_nonneg_left a3 hC₁.le
    have a5 : (g + endDefect P) * shapeDist K L ^ 2 + max (shapeDist K L - C₀ * max (1 / √2 - κ) 0) 0 ^ 3 ≤
        (30 * C₁ + C₂) * (deficit areaFun K L + endDefect P * logDist K L ^ 2) := by
      have := mul_nonneg hC₂.le m3
      linarith
    have a6 := mul_le_mul_of_nonneg_left a5 hc.le
    have a7 := mul_le_mul_of_nonneg_left a1 (by positivity : 0 ≤ 30 * C₁ + C₂)
    have a8 := mul_nonneg (by positivity : 0 ≤ 30 * C₁ + C₂) J0
    linarith
  · have := mul_le_mul_of_nonneg_left (h3 hK hL rK' rL' P) r0; linarith

/-- **The inverse estimates.** Away from the exceptional case the derivative distance is at most a multiple of the dual norm of
the difference of the observations; from the critical ratio on, its square is. -/
theorem exists_inverse_dualNorm (hBM : ∀ q ∈ Icc (1 : ℝ) 3, LogBrunnMinkowski q) (h4 : VolumeLogBrunnMinkowski 4) (hk : 0 < k) :
    ∃ C > 0, ∀ {κ : ℝ}, k ≤ κ → κ < 1 → ∀ {K L : Set Plane}, IsBody K → IsBody L → Round κ K → Round κ L →
      ∀ (P : ExpLaw) {μ η : Measure Dir} [IsProbabilityMeasure μ] [IsProbabilityMeasure η],
        IsFirstVariation P.law K μ → IsFirstVariation P.law L η →
        (max (κ - 1 / √2) 0 + endDefect P) * shapeDist K L ≤ C * dualNorm μ η ∧
          (1 / √2 ≤ κ → shapeDist K L ^ 2 ≤ C * dualNorm μ η) := by
  obtain ⟨c, hc, C₀, hC₀, C, hC, h⟩ := exists_stability hBM h4 hk
  refine ⟨c⁻¹, by positivity, fun {κ} hkκ hκ1 {K L} hK hL rK rL P μ η _ _ hμ hη => ?_⟩
  obtain ⟨a1, a2, a3, -⟩ := h hkκ hκ1 hK hL rK rL P hμ hη
  have n0 := dualNorm_nonneg μ η
  have g0 := add_nonneg (le_max_right (κ - 1 / √2) 0) (endDefect_nonneg P)
  have key := (a1.trans a2).trans a3
  rw [← div_eq_inv_mul, le_div_iff₀ hc, le_div_iff₀ hc]
  rcases (shapeDist_nonneg K L).eq_or_lt with r | r
  · rw [← r]; exact ⟨by simpa using n0, fun _ => by simpa using n0⟩
  · refine ⟨le_of_mul_le_mul_left ?_ r, fun hκ => le_of_mul_le_mul_left ?_ r⟩
    · have : 0 ≤ c * max (shapeDist K L - C₀ * max (1 / √2 - κ) 0) 0 ^ 3 := by positivity
      linarith
    · rw [max_eq_right (by linarith : 1 / √2 - κ ≤ 0), mul_zero, sub_zero, max_eq_left r.le] at key
      have : 0 ≤ c * ((max (κ - 1 / √2) 0 + endDefect P) * shapeDist K L ^ 2) := by positivity
      linarith

/-- **Equal observations of the averaged chord integral force equal shapes**, if the law is not concentrated at the two end
exponents, or if both ratios are at least the critical ratio. -/
theorem exists_smul_of_observation_eq (hBM : ∀ q ∈ Icc (1 : ℝ) 3, LogBrunnMinkowski q) (h4 : VolumeLogBrunnMinkowski 4)
    (hK : IsBody K) (hL : IsBody L) (P : ExpLaw) {μ : Measure Dir} [IsProbabilityMeasure μ]
    (hμ : IsFirstVariation P.law K μ) (hη : IsFirstVariation P.law L μ)
    (h : 0 < endDefect P ∨ (Round (1 / √2) K ∧ Round (1 / √2) L)) : ∃ a : ℝ, L = Real.exp a • K := by
  refine exists_smul_of_shapeDist_eq_zero hK hL ?_
  have z : dualNorm μ μ = 0 := le_antisymm (csSup_le ⟨_, fun _ => 0, dirLip_const 0, by simp [slopeSq_const], rfl⟩
    (by rintro _ ⟨u, -, -, rfl⟩; simp)) (dualNorm_nonneg μ μ)
  have r0 := shapeDist_nonneg K L
  rcases h with h | ⟨rK, rL⟩
  · obtain ⟨a, a0, -, ra⟩ := hK.exists_round
    obtain ⟨b, b0, -, rb⟩ := hL.exists_round
    set k := min (min a b) (1 / 2) with hk
    have k0 : 0 < k := lt_min (lt_min a0 b0) (by norm_num)
    have ka : k ≤ a := (min_le_left _ _).trans (min_le_left _ _)
    have kb : k ≤ b := (min_le_left _ _).trans (min_le_right _ _)
    obtain ⟨C, -, h'⟩ := exists_inverse_dualNorm hBM h4 k0
    have := (h' le_rfl ((min_le_right _ _).trans_lt (by norm_num)) hK hL (ra.mono hK ka) (rb.mono hL kb) P hμ hη).1
    rw [z, mul_zero] at this
    have g : 0 < max (k - 1 / √2) 0 + endDefect P := add_pos_of_nonneg_of_pos (le_max_right _ _) h
    exact le_antisymm (nonpos_of_mul_nonpos_right this g) r0
  · have s : 1 / √2 < 1 := by
      rw [div_lt_one (by positivity)]; exact Real.lt_sqrt_of_sq_lt (by norm_num)
    obtain ⟨C, -, h'⟩ := exists_inverse_dualNorm hBM h4 (k := 1 / √2) (by positivity)
    have := (h' le_rfl s hK hL rK rL P hμ hη).2 le_rfl
    rw [z, mul_zero] at this
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (le_antisymm this (sq_nonneg _))

end InverseConstants
