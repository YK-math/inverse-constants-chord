/-
Copyright (c) 2026 YK-math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: YK-math
-/
module


public import InverseConstants.ChordDual
public import InverseConstants.CompareLower
public import InverseConstants.CubeTime
public import InverseConstants.Observation
public import InverseConstants.AreaDegree

@[expose] public section

/-!
# Stability in the dual norm

The dual norm of the difference of two normalized cone chord measures is comparable, uniformly over all laws of the exponent and
over all bodies with a fixed lower bound on the ratio of the smallest and the largest support, with explicit powers of the
derivative distance of the logarithmic support functions.
-/

open Set Filter Topology MeasureTheory
open scoped NNReal Pointwise

namespace InverseConstants

variable {f g u v : Dir → ℝ} {K L : Set Plane} {k κ : ℝ}

/-- The dual norm of the difference of two measures of equal mass: the test functions are the Lipschitz functions of the
direction whose derivative has square integral at most one over a half turn. -/
noncomputable def dualNorm (μ η : Measure Dir) : ℝ :=
  sSup {r | ∃ u : Dir → ℝ, DirLip u ∧ slopeSq u ≤ 1 ∧ r = ∫ θ, u θ ∂μ - ∫ θ, u θ ∂η}

lemma dirLip_const (a : ℝ) : DirLip fun _ => a := PerLip.const a

lemma slopeSq_const (a : ℝ) : slopeSq (fun _ => a) = 0 := by simp [slopeSq]

lemma DirLip.abs_pair_le (hu : DirLip u) (μ η : Measure Dir) [IsProbabilityMeasure μ] [IsProbabilityMeasure η] :
    ∫ θ, u θ ∂μ - ∫ θ, u θ ∂η ≤ 2 * Real.sqrt (Real.pi * slopeSq u) := by
  have hb : ∀ θ, |u θ - u ((0 : ℝ) : Dir)| ≤ Real.sqrt (Real.pi * slopeSq u) := fun θ => Real.abs_le_sqrt (hu.sq_sub_le _ _)
  have hi : ∀ (ν : Measure Dir) [IsProbabilityMeasure ν], Integrable u ν := fun ν _ =>
    hu.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h1 := integral_mono (hi μ) (integrable_const (u ((0 : ℝ) : Dir) + Real.sqrt (Real.pi * slopeSq u)))
    fun θ => by linarith [(abs_le.1 (hb θ)).2]
  have h2 := integral_mono (integrable_const (u ((0 : ℝ) : Dir) - Real.sqrt (Real.pi * slopeSq u))) (hi η)
    fun θ => by linarith [(abs_le.1 (hb θ)).1]
  simp only [integral_const, probReal_univ, one_smul] at h1 h2
  linarith

section
variable (μ η : Measure Dir) [IsProbabilityMeasure μ] [IsProbabilityMeasure η]

lemma bddAbove_dualNorm : BddAbove {r | ∃ u : Dir → ℝ, DirLip u ∧ slopeSq u ≤ 1 ∧ r = ∫ θ, u θ ∂μ - ∫ θ, u θ ∂η} := by
  refine ⟨2 * Real.sqrt Real.pi, ?_⟩
  rintro _ ⟨u, hu, h1, rfl⟩
  refine (hu.abs_pair_le μ η).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by norm_num))
  have := mul_le_mul_of_nonneg_left h1 Real.pi_pos.le; linarith

lemma dualNorm_nonneg : 0 ≤ dualNorm μ η :=
  le_csSup (bddAbove_dualNorm μ η) ⟨fun _ => 0, dirLip_const 0, by simp [slopeSq_const], by simp⟩

lemma DirLip.pair_le_dualNorm (hu : DirLip u) : ∫ θ, u θ ∂μ - ∫ θ, u θ ∂η ≤ Real.sqrt (slopeSq u) * dualNorm μ η := by
  rcases (slopeSq_nonneg u).eq_or_lt with h | h
  · have := hu.abs_pair_le μ η
    rw [← h] at this ⊢; simpa using this
  · have s0 := Real.sqrt_pos.2 h
    have := le_csSup (bddAbove_dualNorm μ η) ⟨fun θ => (Real.sqrt (slopeSq u))⁻¹ * u θ, hu.const_mul _, by
      rw [slopeSq_mul, inv_pow, Real.sq_sqrt h.le, inv_mul_cancel₀ h.ne'], rfl⟩
    rw [integral_const_mul, integral_const_mul, ← mul_sub, inv_mul_le_iff₀ s0] at this
    exact this

end

/-! ### The upper bound -/

/-- The first order expansion of the averaged functional, with a quadratic error in the derivative norm. -/
theorem exists_tangent_sub_le (hBM : ∀ q ∈ Icc (1 : ℝ) 3, LogBrunnMinkowski q) (hk : 0 < k) :
    ∃ C > 0, ∀ {K : Set Plane}, IsBody K → Round k K → ∀ {u : Dir → ℝ}, DirLip u → ∀ P : ExpLaw,
      logChord P.law K + ∫ θ, u θ ∂P.cone K - C * slopeSq u ≤ logChord P.law (wulff id fun θ => logSupp K θ + u θ) ∧
        logChord P.law (wulff id fun θ => logSupp K θ + u θ) ≤ logChord P.law K + ∫ θ, u θ ∂P.cone K := by
  obtain ⟨C, hC, h⟩ := exists_second_le hBM hk
  refine ⟨2 * C, by positivity, fun {K} hK rK {u} hu P => ?_⟩
  have H := logFunctional_logChord P hBM
  have h1 := h hK rK hu P
  have h2 := H.le_tangent hK hu.neg.continuous
  rw [integral_neg] at h2
  exact ⟨by simp only [sub_eq_add_neg] at h1 ⊢; linarith, H.le_tangent hK hu.continuous⟩

/-- **The upper bound for the dual norm of the difference of two observations.** -/
theorem exists_dualNorm_le (hBM : ∀ q ∈ Icc (1 : ℝ) 3, LogBrunnMinkowski q) (hk : 0 < k) :
    ∃ C > 0, ∀ {K L : Set Plane}, IsBody K → IsBody L → Round k K → Round k L → ∀ P : ExpLaw,
      dualNorm (P.cone K) (P.cone L) ≤ C * shapeDist K L := by
  obtain ⟨C, hC, h⟩ := exists_tangent_sub_le hBM hk
  refine ⟨3 * C, by positivity, fun {K L} hK hL rK rL P => ?_⟩
  have H := logFunctional_logChord P hBM
  have := H.prob hK; have := H.prob hL
  have hv := dirLip_sub hK hL
  have r0 := shapeDist_nonneg K L
  have eL : logChord P.law (wulff id fun θ => logSupp K θ + (logSupp L θ - logSupp K θ)) = logChord P.law L := by
    conv_rhs => rw [← hL.wulff_logSupp]
    congr 2; funext θ; ring
  have eK : logChord P.law (wulff id fun θ => logSupp L θ + -(logSupp L θ - logSupp K θ)) = logChord P.law K := by
    conv_rhs => rw [← hK.wulff_logSupp]
    congr 2; funext θ; ring
  have k1 := h hK rK hv P
  have k2 := h hL rL hv.neg P
  rw [eL, ← shapeDist_sq] at k1
  rw [eK, slopeSq_neg, integral_neg, ← shapeDist_sq] at k2
  refine csSup_le ⟨_, fun _ => 0, dirLip_const 0, by simp [slopeSq_const], rfl⟩ ?_
  rintro _ ⟨u, hu, h1, rfl⟩
  have hi : ∀ (ν : Measure Dir) [IsProbabilityMeasure ν] {w : Dir → ℝ}, DirLip w → Integrable w ν := fun ν _ _ hw =>
    hw.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have key : ∀ t : ℝ, shapeDist K L < t → ∫ θ, u θ ∂P.cone K - ∫ θ, u θ ∂P.cone L ≤ 3 * C * t := fun t ht => by
    have t0 : 0 < t := r0.trans_lt ht
    have a1 := (h hK rK (hu.const_mul t) P).1
    have a2 := H.le_tangent hL ((hu.const_mul t).sub hv).continuous
    have e : (fun θ => logSupp L θ + (t * u θ - (logSupp L θ - logSupp K θ))) = fun θ => logSupp K θ + t * u θ := by funext θ; ring
    rw [e, integral_sub (hi _ (hu.const_mul t)) (hi _ hv), integral_const_mul] at a2
    rw [slopeSq_mul, integral_const_mul] at a1
    have a3 : C * (t ^ 2 * slopeSq u) ≤ C * t ^ 2 := by
      have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ C * t ^ 2); linarith
    have a4 : C * shapeDist K L ^ 2 ≤ C * t ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ r0 ht.le 2) hC.le
    refine le_of_mul_le_mul_left ?_ t0
    linarith [k1.1, k1.2, k2.1, k2.2]
  refine le_of_forall_gt_imp_ge_of_dense fun a ha => ?_
  have := key (a / (3 * C)) (by rw [lt_div_iff₀ (by positivity)]; linarith)
  rwa [mul_div_cancel₀ _ (by positivity)] at this

/-! ### The cubic term -/

/-- **The cube of the derivative distance beyond a multiple of the distance to the critical ratio is at most a multiple of the
deficit of the area.** -/
theorem exists_shape_cube_le (hBM : ∀ q ∈ Icc (1 : ℝ) 3, LogBrunnMinkowski q) (hk : 0 < k) :
    ∃ C₀ > 0, ∃ C > 0, ∀ {κ : ℝ}, k ≤ κ → ∀ {K L : Set Plane}, IsBody K → IsBody L → Round κ K → Round κ L →
      max (shapeDist K L - C₀ * max (1 / √2 - κ) 0) 0 ^ 3 ≤ C * deficit areaFun K L := by
  obtain ⟨C₁, hC₁, h⟩ := exists_shapeDist_sq_le hBM hk
  have H := logFunctional_logChord (ExpLaw.single expOne) hBM
  set A := 108 * √C₁ with hA
  set B := √(C₁ * (|Real.log k| + Real.log k ^ 2)) with hB
  have A0 : 0 < A := by positivity
  have B0 : 0 ≤ B := Real.sqrt_nonneg _
  have r2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have r2l : (1.414 : ℝ) ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
  have r2u : √2 ≤ 1.415 := Real.sqrt_le_iff.2 (by norm_num)
  have ei : 1 / √2 = √2 / 2 := by field_simp; linarith
  refine ⟨A + 10 * B, by positivity, A ^ 3, by positivity, fun {κ} hkκ {K L} hK hL rK rL => ?_⟩
  have rd : ∀ {M : Set Plane}, IsBody M → Round κ M → Round k M := fun hM r θ φ =>
    (mul_le_mul_of_nonneg_right hkκ (hM.supp_pos θ).le).trans (r θ φ)
  have h1 := h hK hL (rd hK rK) (rd hL rL)
  have D0 : 0 ≤ deficit areaFun K L := H.deficit_nonneg hK hL
  have Dd : deficit areaFun K L ≤ logDist K L := H.deficit_le hK hL
  have d0 := hK.logDist_nonneg hL
  have r0 := shapeDist_nonneg K L
  rw [ei]
  set b := max (√2 / 2 - κ) 0 with hb
  have b0 : 0 ≤ b := le_max_right _ _
  have b1 : √2 / 2 - κ ≤ b := le_max_left _ _
  rcases lt_or_ge κ (3 / 5) with hκ | hκ
  · have b2 : 1 / 10 ≤ b := by linarith
    have l1 := logDist_le_log hK hL hk (rd hK rK) (rd hL rL)
    have l2 : logDist K L ≤ |Real.log k| := l1.trans (neg_le_abs _)
    have l3 : logDist K L ^ 2 ≤ Real.log k ^ 2 := by rw [← sq_abs (Real.log k)]; exact pow_le_pow_left₀ d0 l2 2
    have : shapeDist K L ≤ B := Real.le_sqrt_of_sq_le (h1.trans (mul_le_mul_of_nonneg_left (by linarith) hC₁.le))
    have z : shapeDist K L - (A + 10 * B) * b ≤ 0 := by nlinarith [mul_nonneg A0.le b0]
    rw [max_eq_right z]; simpa using mul_nonneg (pow_pos A0 3).le D0
  · have κ0 : 0 < κ := by linarith
    have q : 1 / κ ^ 2 ≤ 2 + 8 * b := by
      rw [div_le_iff₀ (by positivity)]
      rcases le_or_gt (√2 / 2) κ with c | c
      · nlinarith [mul_nonneg b0 (sq_nonneg κ)]
      · have e : b = √2 / 2 - κ := max_eq_left (by linarith)
        rw [e]
        have : 1 - 2 * κ ^ 2 = 2 * (√2 / 2 - κ) * (√2 / 2 + κ) := by linear_combination (-1 / 2) * r2
        have h2 : 2 * (√2 / 2 + κ) ≤ 8 * κ ^ 2 := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ √2 / 2 - κ)]
    have cu := logDist_cube_le hBM hK hL hκ rK rL (b := 8 * b) (by positivity) q
    have d1 := logDist_le_one hK hL hκ rK rL
    obtain ⟨x, x0, hx⟩ : ∃ x : ℝ, 0 ≤ x ∧ x ^ 3 = deficit areaFun K L :=
      ⟨deficit areaFun K L ^ ((1 : ℝ) / 3), by positivity, by
        rw [← Real.rpow_natCast, ← Real.rpow_mul D0]; norm_num⟩
    have x1 : x ≤ 1 := by
      by_contra c; push Not at c
      have := one_lt_pow₀ c (by norm_num : 3 ≠ 0); linarith
    have x2 : deficit areaFun K L ≤ x ^ 2 := by rw [← hx]; nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.2 x1)]
    have dl : logDist K L ≤ 107 * (x + b) := by
      rcases le_or_gt (logDist K L) (48 * b) with c | c
      · linarith
      · have : logDist K L ^ 3 ≤ (107 * x) ^ 3 := by
          rw [mul_pow, hx]
          nlinarith [mul_nonneg (sq_nonneg (logDist K L)) (sub_nonneg.2 c.le)]
        have := le_of_pow_le_pow_left₀ (by norm_num) (by positivity) this
        linarith
    have dl2 := pow_le_pow_left₀ d0 dl 2
    have rA : shapeDist K L ≤ A * (x + b) := by
      refine le_of_sq_le_sq (h1.trans ?_) (by positivity)
      rw [hA, mul_pow, mul_pow, Real.sq_sqrt hC₁.le, mul_comm (108 ^ 2 : ℝ), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hC₁.le
      nlinarith [mul_nonneg x0 b0, sq_nonneg b]
    have fin : max (shapeDist K L - (A + 10 * B) * b) 0 ≤ A * x := max_le (by nlinarith [mul_nonneg B0 b0]) (by positivity)
    calc _ ≤ (A * x) ^ 3 := pow_le_pow_left₀ (le_max_right _ _) fin 3
      _ = _ := by rw [mul_pow, hx]

end InverseConstants
