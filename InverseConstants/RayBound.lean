/-
Copyright (c) 2026 YK-math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: YK-math
-/
module


public import InverseConstants.RaySpread

/-!
# Lower bounds for the second variation, from the inequalities along the rays
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal Pointwise

namespace InverseConstants

variable {e y k τ E₀ r₁ R₁ s ε : ℝ}

lemma mul_wA_one_le (hy : 0 < y) (hy1 : y ≤ 1) (he : 0 < e) (he1 : e ≤ 1 / 2) : e * wA y e 1 ≤ e * (2 * y ^ (-(1 - e))) := by
  have h1 : √(1 ^ 2 + y ^ 2) ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by nlinarith⟩
  have h2 : √(1 ^ 2 + y ^ 2) ^ e ≤ 1 + e := by
    refine (Real.rpow_le_rpow (Real.sqrt_nonneg _) h1 he.le).trans ?_
    have := rpow_one_add_le_one_add_mul_self (s := 1) (by norm_num) he.le (by linarith)
    rw [show (2 : ℝ) = 1 + 1 by norm_num]; linarith
  have h3 := one_sub_rpow_le hy e
  have h4 : 1 - Real.log y ≤ 2 * y ^ (-(1 / 2 : ℝ)) := by
    have := Real.log_le_sub_one_of_pos (show 0 < y ^ (-(1 / 2 : ℝ)) by positivity)
    rw [Real.log_rpow hy] at this
    linarith
  have h5 : y ^ (-(1 / 2 : ℝ)) ≤ y ^ (-(1 - e)) := Real.rpow_le_rpow_of_exponent_ge hy hy1 (by linarith)
  rw [wA_eq hy he, mul_div_cancel₀ _ he.ne']
  calc _ ≤ e * (1 - Real.log y) := by linarith
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) he.le

lemma weight_ratio {r : ℝ} (hr₁ : 0 < r₁) (h1 : r₁ ^ 2 ≤ r ^ 2) (hy : 0 < y) :
    r₁ ^ 2 / (r₁ ^ 2 + y ^ 2) * (r ^ 2)⁻¹ ≤ (r ^ 2 + y ^ 2)⁻¹ := by
  have h0 : 0 < r₁ ^ 2 := by positivity
  have h2 : 0 < r ^ 2 := h0.trans_le h1
  have h3 : 0 < y ^ 2 := by positivity
  rw [← div_eq_mul_inv, div_div, ← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- The common part of the hypotheses: a normalized polygon and its image. -/
structure RayData {ι : Type} [Fintype ι] [DecidableEq ι] (α : ι → ℝ) (u v : ι → Dir) (c z ε : ι → ℝ) (k y : ℝ) (T : Plane ≃L[ℝ] Plane) : Prop where
  data : NetData α u c z k
  image : IsImage T u v ε
  y_pos : 0 < y
  y_le : y ≤ 1
  norm : ∀ r, ‖T (rayP r)‖ = √(r ^ 2 + y ^ 2)

/-- The bound when the velocities are not concentrated. -/
theorem exists_spread_ge (hBM : ∀ q ∈ Icc (1 : ℝ) 3, LogBrunnMinkowski q) (hk : 0 < k) (hk1 : k ≤ 1) (hτ0 : 0 < τ) (hE₀ : 0 ≤ E₀) :
    ∃ m > 0, ∃ e₀ > 0, e₀ ≤ 1 / 2 ∧ ∀ (e : ℝ) (q : Icc (1 : ℝ) 3), (q : ℝ) = 1 + e → 0 < e → e ≤ e₀ →
      ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (α : ι → ℝ) (u v : ι → Dir) (c z ε : ι → ℝ) (y : ℝ) (T : Plane ≃L[ℝ] Plane),
        RayData α u v c z ε k y T → curv areaFun u c z ≤ E₀ → (∀ ρ : ℝ, τ ≤ ∑ i, edgeLen α u c i * |Real.sin (α i)| * (z i - ρ) ^ 2) →
          m * e ≤ curv (logChord (ExpLaw.single q).law) v (fun i => c i + ε i) z := by
  have WI : 0 < wI (1 / 2) := wI_pos (by norm_num)
  set ω := min 1 (τ / 256) with hω
  set s := min (k / 8) (k * τ / 512) with hs
  have ω0 : 0 < ω := by positivity
  have s0 : 0 < s := by positivity
  have ω2 : 256 * ω ≤ τ := by linarith [min_le_right 1 (τ / 256)]
  have s1 : 512 * s ≤ k * τ := by linarith [min_le_right (k / 8) (k * τ / 512)]
  have s2 : 8 * s ≤ k := by linarith [min_le_left (k / 8) (k * τ / 512)]
  set C := τ / 4 * s ^ 2 * ω with hC
  have C0 : 0 < C := by positivity
  set B := varConst k * (4 + E₀) * momConst 1 * 2 with hB
  have B0 : 0 ≤ B := by
    have := (momConst_pos (ω := 1) one_pos).le
    rw [hB]; unfold varConst dirConst netConst; positivity
  refine ⟨C / (96 * wI (1 / 2)), by positivity, min (1 / 2) (C / 2 / (B + 1)), by positivity, min_le_left _ _,
    fun e q hq he hee ι _ _ α u v c z ε y T H hE hτ => ?_⟩
  obtain ⟨D, HS, hy, hy1, hT⟩ := H
  have e1 : e ≤ 1 / 2 := hee.trans (min_le_left _ _)
  have e2 : e * B ≤ C / 2 := by
    have h := hee.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  have M := D.spread_curv hBM he e1 q hq HS hy hy1 hT hτ hτ0 ω2 ω0 (min_le_left _ _) s0 s1 s2
  have Y0 := (logFunctional_logChord (ExpLaw.single q) hBM).curv_nonneg (HS.isPolygon D.poly) z
  set Y := curv (logChord (ExpLaw.single q).law) v (fun i => c i + ε i) z
  set P := y ^ (-(1 - e)) with hP
  have P0 : 0 < P := by positivity
  have E1 : 0 ≤ curv areaFun u c z := (logFunctional_logChord (ExpLaw.single expOne) hBM).curv_nonneg D.poly z
  have we := wI_pos (e := e) (by linarith)
  have wm := wI_mono e1 (by norm_num)
  have V0 := D.varConst_nonneg
  have m0 := (momConst_pos (ω := 1) one_pos).le
  have A0 := mul_wA_one_le hy hy1 he e1
  have M1 : varConst k * e * (4 + curv areaFun u c z) * (momConst 1 * wA y e 1) ≤ C / 2 * P := by
    calc _ = varConst k * (4 + curv areaFun u c z) * momConst 1 * (e * wA y e 1) := by ring
      _ ≤ varConst k * (4 + curv areaFun u c z) * momConst 1 * (e * (2 * P)) := mul_le_mul_of_nonneg_left A0 (by positivity)
      _ ≤ varConst k * (4 + E₀) * momConst 1 * (e * (2 * P)) := by gcongr
      _ = e * B * P := by rw [hB]; ring
      _ ≤ _ := by gcongr
  have p2 : (2 : ℝ) ^ e ≤ 2 := by
    have := Real.rpow_le_rpow_of_exponent_le (x := 2) (by norm_num) (show e ≤ 1 by linarith)
    rwa [Real.rpow_one] at this
  have v0 : 0 ≤ (volume (wulff u c)).toReal := ENNReal.toReal_nonneg
  have M2 : (2 + e) * Y * (2 ^ e / e * (volume (wulff u c)).toReal * (P * wI e)) ≤ 3 * Y * (2 / e * 4 * (P * wI (1 / 2))) := by
    have := D.volume_le
    gcongr
    linarith
  have M3 : C / 2 * P ≤ (24 * wI (1 / 2) * Y / e) * P := by
    have e4 : 3 * Y * (2 / e * 4 * (P * wI (1 / 2))) = (24 * wI (1 / 2) * Y / e) * P := by ring
    rw [← e4]
    refine le_trans ?_ M2
    refine le_trans ?_ M
    rw [show C / 2 * P = C * P - C / 2 * P by ring]
    exact sub_le_sub_left M1 _
  have M4 := le_of_mul_le_mul_right M3 P0
  rw [le_div_iff₀ he] at M4
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have : 0 ≤ wI (1 / 2) * Y := by positivity
  linarith

set_option maxHeartbeats 2000000 in
-- The constants of the estimate are long.
/-- The bound when there is a gain on a set of directions. -/
theorem exists_gain_ge (hBM : ∀ q ∈ Icc (1 : ℝ) 3, LogBrunnMinkowski q) (hk : 0 < k) (hk1 : k ≤ 1) (hE₀ : 0 ≤ E₀) (hr₁ : 0 < r₁) (hr₁1 : r₁ ≤ 1)
    (hR₁ : 0 < R₁) (hs : 0 < s) (hs1 : s ≤ 1) (hε : 0 < ε) :
    ∃ e₀ > 0, e₀ ≤ 1 / 2 ∧ ∀ (e : ℝ) (q : Icc (1 : ℝ) 3), (q : ℝ) = 1 + e → 0 < e → e ≤ e₀ →
      ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (α : ι → ℝ) (u v : ι → Dir) (c z ε' : ι → ℝ) (y : ℝ) (T : Plane ≃L[ℝ] Plane),
        RayData α u v c z ε' k y T → curv areaFun u c z ≤ E₀ → ∀ (ρ σ Q ϱ : ℝ) (I : Set ℝ), (∀ i, |z i - ρ| ≤ 2) → MeasurableSet I →
          (σ = 1 ∨ σ = -1) → (∀ r ∈ I, r₁ ≤ |r| ∧ |r| ≤ R₁) → (∀ r ∈ I, 4 * s * ‖rayP r‖ ≤ k) →
          (∀ r ∈ I, ∀ x, 0 < x → x ≤ s → ∀ η > 0, ∀ᶠ t in 𝓝[≠] (0 : ℝ),
            Q - η ≤ (covDefect u c (fun i => z i - ρ) (x • rayP r) t + covDefect u c (fun i => z i - ρ) (x • rayP (σ * r)) t) / 2) →
          k / 2 ≤ ϱ → 4 * ϱ * (volume (wulff u c)).toReal ≤ Q * ∫ r in I, (r ^ 2)⁻¹ →
          (2 / Real.pi * (1 - ε) * (r₁ ^ 2 / (r₁ ^ 2 + y ^ 2))) * (ϱ * y ^ (1 - e)) ≤
            curv (logChord (ExpLaw.single q).law) v (fun i => c i + ε' i) z := by
  have hp := Real.pi_pos
  set B := varConst k * (4 + E₀) * momConst 1 * 2 with hB
  have B0 : 0 ≤ B := by
    have := (momConst_pos (ω := 1) one_pos).le
    rw [hB]; unfold varConst dirConst netConst; positivity
  have h0 : 0 ≤ hiConst k s := by unfold hiConst; positivity
  set C3 := hiConst k s * (2 * R₁ * (r₁ ^ 2)⁻¹) + B with hC3
  have C30 : 0 ≤ C3 := by positivity
  set C4 := C3 * (2 * (r₁ ^ 2 + 1) / (r₁ ^ 2 * k ^ 3)) with hC4
  have lim : Tendsto (fun e : ℝ => (4 * (s * r₁) ^ e - e * C4) / ((2 + e) * 2 ^ e * wI e)) (𝓝[>] 0) (𝓝 ((4 * 1 - 0 * C4) / ((2 + 0) * 1 * Real.pi))) := by
    have id0 : Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    have pw : ∀ a : ℝ, 0 < a → Tendsto (fun e : ℝ => a ^ e) (𝓝[>] 0) (𝓝 1) := fun a ha => by
      have : Continuous fun e : ℝ => a ^ e := Real.continuous_const_rpow ha.ne'
      have h := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      rwa [Real.rpow_zero] at h
    exact (((pw _ (by positivity)).const_mul 4).sub (id0.mul_const C4)).div (((id0.const_add 2).mul (pw 2 two_pos)).mul tendsto_wI) (by positivity)
  have ev := lim.eventually (lt_mem_nhds (show 2 / Real.pi * (1 - ε) < (4 * 1 - 0 * C4) / ((2 + 0) * 1 * Real.pi) by
    have : (4 * 1 - 0 * C4) / ((2 + 0) * 1 * Real.pi) = 2 / Real.pi := by field_simp; ring
    rw [this]
    have : 0 < 2 / Real.pi := by positivity
    nlinarith))
  obtain ⟨e₁, he₁, H1⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 ev
  refine ⟨min (1 / 2) e₁, lt_min (by norm_num) he₁, min_le_left _ _,
    fun e q hq he hee ι _ _ α u v c z ε' y T H hE ρ σ Q ϱ I hz' hI hσ hIr hIs hQ hϱ hVQ => ?_⟩
  obtain ⟨D, HS, hy, hy1, hT⟩ := H
  have e1 : e ≤ 1 / 2 := hee.trans (min_le_left _ _)
  have H2 := H1 ⟨he, hee.trans (min_le_right _ _)⟩
  simp only [mem_ofPred_eq] at H2
  have M := D.gain_curv hBM he e1 q hq hz' HS hy hy1 hT hs hs1 hI hσ hIs hQ
  have Y0 := (logFunctional_logChord (ExpLaw.single q) hBM).curv_nonneg (HS.isPolygon D.poly) z
  set Y := curv (logChord (ExpLaw.single q).law) v (fun i => c i + ε' i) z
  set V := (volume (wulff u c)).toReal with hV
  have V1 : k ^ 2 ≤ V := D.sum_len_sq.2.2
  have V0 : 0 < V := lt_of_lt_of_le (by positivity) V1
  set P := y ^ (-(1 - e)) with hP
  have P0 : 0 < P := by positivity
  have hPy : P * y ^ (1 - e) = 1 := by rw [hP, ← Real.rpow_add hy]; simp
  have E1 : 0 ≤ curv areaFun u c z := (logFunctional_logChord (ExpLaw.single expOne) hBM).curv_nonneg D.poly z
  have we := wI_pos (e := e) (by linarith)
  have vc := D.varConst_nonneg
  have m0 := (momConst_pos (ω := 1) one_pos).le
  -- the variance
  have A1 : e * wA y e 1 ≤ 2 := by
    rw [wA_eq hy he, mul_div_cancel₀ _ he.ne']
    have h1 : √(1 ^ 2 + y ^ 2) ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by nlinarith⟩
    have h2 : √(1 ^ 2 + y ^ 2) ^ e ≤ 2 := by
      calc _ ≤ (2 : ℝ) ^ e := Real.rpow_le_rpow (Real.sqrt_nonneg _) h1 he.le
        _ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 2 := Real.rpow_one _
    have h3 : 0 < y ^ e := by positivity
    linarith
  have M1 : varConst k * e * (4 + curv areaFun u c z) * (momConst 1 * wA y e 1) ≤ B := by
    calc _ = varConst k * (4 + curv areaFun u c z) * momConst 1 * (e * wA y e 1) := by ring
      _ ≤ varConst k * (4 + curv areaFun u c z) * momConst 1 * 2 := mul_le_mul_of_nonneg_left A1 (by positivity)
      _ ≤ varConst k * (4 + E₀) * momConst 1 * 2 := by gcongr
      _ = B := hB.symm
  -- the integral of the weight
  set θ := r₁ ^ 2 / (r₁ ^ 2 + y ^ 2) with hθ
  have θ0 : 0 < θ := by positivity
  have θ1 : r₁ ^ 2 / (r₁ ^ 2 + 1) ≤ θ := by rw [hθ]; gcongr; nlinarith
  have hIsub : I ⊆ Icc (-R₁) R₁ := fun r hr => abs_le.1 (hIr r hr).2
  have fin : volume I ≠ ⊤ := ((measure_mono hIsub).trans_lt (by simp)).ne
  have iw := (integrable_wQ (w := y) hy (by linarith : e < 1)).integrableOn (s := I)
  have r0 : ∀ r ∈ I, 0 < r ^ 2 := fun r hr => by
    rw [← sq_abs]; have := hr₁.trans_le (hIr r hr).1; positivity
  have pt : ∀ r ∈ I, r₁ ^ e * θ * (r ^ 2)⁻¹ ≤ wQ y e r ∧ wQ y e r ≤ (r₁ ^ 2)⁻¹ := fun r hr => by
    have h1 : r₁ ^ 2 ≤ r ^ 2 := by rw [← sq_abs r]; exact pow_le_pow_left₀ hr₁.le (hIr r hr).1 2
    have pp := wQ_arg_pos hy r
    have sp := Real.sqrt_pos.2 pp
    have h2 : r₁ ≤ √(r ^ 2 + y ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith)
    have e3 : wQ y e r = (r ^ 2 + y ^ 2)⁻¹ * √(r ^ 2 + y ^ 2) ^ e := by
      rw [wQ, show -(2 - e) = -2 + e by ring, Real.rpow_add sp, Real.rpow_neg sp.le, Real.rpow_two, Real.sq_sqrt pp.le]
    constructor
    · have h3 := weight_ratio hr₁ h1 (y := y) hy
      have h4 : r₁ ^ e ≤ √(r ^ 2 + y ^ 2) ^ e := Real.rpow_le_rpow hr₁.le h2 he.le
      have p1 : 0 ≤ r₁ ^ e := by positivity
      have p2 : 0 ≤ (r ^ 2 + y ^ 2)⁻¹ := by positivity
      rw [e3, mul_assoc, mul_comm]
      exact mul_le_mul h3 h4 p1 p2
    · rw [wQ, show (r₁ ^ 2)⁻¹ = r₁ ^ (-(2 : ℝ)) by rw [Real.rpow_neg hr₁.le, Real.rpow_two]]
      calc _ ≤ r₁ ^ (-(2 - e)) := Real.rpow_le_rpow_of_nonpos hr₁ h2 (by linarith)
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hr₁ hr₁1 (by linarith)
  have ii : IntegrableOn (fun r : ℝ => (r ^ 2)⁻¹) I := by
    refine Measure.integrableOn_of_bounded (M := (r₁ ^ 2)⁻¹) fin (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem hI] with r hr
    rw [Real.norm_of_nonneg (by positivity)]
    refine inv_anti₀ (by positivity) ?_
    rw [← sq_abs r]; exact pow_le_pow_left₀ hr₁.le (hIr r hr).1 2
  set S := ∫ r in I, (r ^ 2)⁻¹ with hS
  have S0 : 0 ≤ S := setIntegral_nonneg hI fun r _ => by positivity
  have J1 : r₁ ^ e * θ * S ≤ ∫ r in I, wQ y e r := by
    rw [hS, ← MeasureTheory.integral_const_mul]
    exact setIntegral_mono_on (ii.const_mul _) iw hI fun r hr => (pt r hr).1
  have J2 : ∫ r in I, wQ y e r ≤ 2 * R₁ * (r₁ ^ 2)⁻¹ := by
    calc _ ≤ ∫ _r in I, (r₁ ^ 2)⁻¹ := setIntegral_mono_on iw (integrableOn_const fin) hI fun r hr => (pt r hr).2
      _ = (volume I).toReal * (r₁ ^ 2)⁻¹ := by rw [setIntegral_const, smul_eq_mul, measureReal_def]
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        refine ENNReal.toReal_le_of_le_ofReal (by positivity) ((measure_mono hIsub).trans (le_of_eq ?_))
        rw [Real.volume_Icc]; congr 1; ring
  set J := ∫ r in I, wQ y e r with hJ
  have J0 : 0 ≤ J := setIntegral_nonneg hI fun r _ => wQ_nonneg
  have ϱ0 : 0 < ϱ := lt_of_lt_of_le (by positivity) hϱ
  have Q0 : 0 < Q := by
    by_contra hn; push Not at hn
    have : 0 < 4 * ϱ * V := by positivity
    linarith [mul_nonpos_of_nonpos_of_nonneg hn S0]
  -- the gain
  have G1 : (s * r₁) ^ e * θ * (4 * ϱ * V) - e * C3 ≤ e * ((2 + e) * Y * (2 ^ e / e * V * (P * wI e))) := by
    have a1 : (s * r₁) ^ e * θ * (4 * ϱ * V) ≤ s ^ e * Q * J := by
      rw [Real.mul_rpow hs.le hr₁.le]
      calc _ ≤ s ^ e * r₁ ^ e * θ * (Q * S) := by gcongr
        _ = s ^ e * Q * (r₁ ^ e * θ * S) := by ring
        _ ≤ _ := by gcongr
    have a2 := mul_le_mul_of_nonneg_left J2 h0
    have a3 := mul_le_mul_of_nonneg_left M he.le
    have a4 : e * ((s ^ e / e * Q - hiConst k s) * J - varConst k * e * (4 + curv areaFun u c z) * (momConst 1 * wA y e 1)) =
        s ^ e * Q * J - e * (hiConst k s * J + varConst k * e * (4 + curv areaFun u c z) * (momConst 1 * wA y e 1)) := by
      field_simp
      ring
    rw [a4] at a3
    refine le_trans ?_ a3
    have : e * (hiConst k s * J + varConst k * e * (4 + curv areaFun u c z) * (momConst 1 * wA y e 1)) ≤ e * C3 :=
      mul_le_mul_of_nonneg_left (by rw [hC3]; linarith) he.le
    linarith
  have G2 : C3 ≤ C4 * (θ * ϱ * V) := by
    have : 1 ≤ 2 * (r₁ ^ 2 + 1) / (r₁ ^ 2 * k ^ 3) * (θ * ϱ * V) := by
      calc (1 : ℝ) = 2 * (r₁ ^ 2 + 1) / (r₁ ^ 2 * k ^ 3) * (r₁ ^ 2 / (r₁ ^ 2 + 1) * (k / 2) * k ^ 2) := by field_simp
        _ ≤ _ := by gcongr
    rw [hC4, mul_assoc]
    exact le_mul_of_one_le_right C30 this
  have G3 : (4 * (s * r₁) ^ e - e * C4) * (θ * ϱ) ≤ (2 + e) * 2 ^ e * wI e * (Y * P) := by
    have b1 : (4 * (s * r₁) ^ e - e * C4) * (θ * ϱ) * V ≤ (2 + e) * 2 ^ e * wI e * (Y * P) * V := by
      calc _ = (s * r₁) ^ e * θ * (4 * ϱ * V) - e * (C4 * (θ * ϱ * V)) := by ring
        _ ≤ (s * r₁) ^ e * θ * (4 * ϱ * V) - e * C3 := by linarith [mul_le_mul_of_nonneg_left G2 he.le]
        _ ≤ _ := G1
        _ = _ := by field_simp
    exact le_of_mul_le_mul_right b1 V0
  have G4 : 2 / Real.pi * (1 - ε) * (θ * ϱ) ≤ Y * P := by
    have d0 : 0 < (2 + e) * 2 ^ e * wI e := by positivity
    have b2 := (lt_div_iff₀ d0).1 H2
    have b3 := mul_le_mul_of_nonneg_right b2.le (show 0 ≤ θ * ϱ by positivity)
    have b4 : (2 + e) * 2 ^ e * wI e * (2 / Real.pi * (1 - ε) * (θ * ϱ)) ≤ (2 + e) * 2 ^ e * wI e * (Y * P) := by linarith
    exact le_of_mul_le_mul_left b4 d0
  calc _ = 2 / Real.pi * (1 - ε) * (θ * ϱ) * y ^ (1 - e) := by ring
    _ ≤ Y * P * y ^ (1 - e) := mul_le_mul_of_nonneg_right G4 (by positivity)
    _ = Y := by rw [mul_assoc, hPy, mul_one]

end InverseConstants
