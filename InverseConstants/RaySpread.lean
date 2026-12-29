/-
Copyright (c) 2026 YK-math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: YK-math
-/
module


public import InverseConstants.RayGain
public import InverseConstants.SeenEdge

/-!
# The rays near one direction when the velocities are not concentrated
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal Pointwise

namespace InverseConstants

variable {ι : Type} [Fintype ι] {u v : ι → Dir} {α c z ε : ι → ℝ} {e y k τ s ω : ℝ} {T : Plane ≃L[ℝ] Plane}

lemma proj_coords (hα : ∀ i, (α i : Dir) = u i) (i : ι) (d : Plane) : proj (u i) d = |d 0 * Real.cos (α i) + d 1 * Real.sin (α i)| := by
  rw [← hα, proj_coe_eq]
  congr 1
  simp [unitVec, PiLp.inner_apply]

/-- The lower bound for the gain at one short translation. -/
lemma NetData.spread_le [DecidableEq ι] (D : NetData α u c z k) (hτ : ∀ ρ : ℝ, τ ≤ ∑ i, edgeLen α u c i * |Real.sin (α i)| * (z i - ρ) ^ 2)
    (τ0 : 0 < τ) (hω : 256 * ω ≤ τ) (hω0 : 0 ≤ ω) (hω1 : ω ≤ 1) (hs : 512 * s ≤ k * τ) (hsk : 8 * s ≤ k) {d : Plane} (h0 : 0 ≤ d 1) (h1 : d 1 ≤ s) (h2 : |d 0| ≤ ω * d 1) (r : ℝ) :
    τ / 2 * d 1 ≤ ∑ i, edgeLen α u (cutC u c d) i * proj (u i) d * (z i - r) ^ 2 := by
  have hk := D.k_pos
  have H := D.net
  have hsum := D.sum_len_le
  have nd : ‖d‖ ≤ 2 * d 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    refine Real.sqrt_le_iff.2 ⟨by linarith, ?_⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs (d 1)]
    have : |d 0| ≤ d 1 := h2.trans (mul_le_of_le_one_left h0 hω1)
    nlinarith [abs_nonneg (d 0)]
  have hd : ‖d‖ ≤ k / 4 := by linarith
  have hle : ∀ i, proj (u i) d ≤ Real.exp (c i) := fun i => (D.cut_lt hd i).le
  set r' := max (-2) (min 2 r) with hr'
  have r1 : -2 ≤ r' := le_max_left _ _
  have r2 : r' ≤ 2 := max_le (by norm_num) (min_le_left _ _)
  have q : ∀ i, (z i - r') ^ 2 ≤ (z i - r) ^ 2 ∧ (z i - r') ^ 2 ≤ 16 := fun i => by
    have a := abs_le.1 (D.vel i)
    refine ⟨?_, by nlinarith⟩
    rw [hr']
    rcases le_total 2 r with h | h
    · rw [min_eq_left h, max_eq_right (by norm_num)]; nlinarith
    · rw [min_eq_right h]
      rcases le_total (-2) r with h' | h'
      · rw [max_eq_right h']
      · rw [max_eq_left h']; nlinarith
  have p1 : ∀ i, d 1 * (|Real.sin (α i)| - ω) ≤ proj (u i) d := fun i => by
    rw [proj_coords H.ang]
    have t1 : |d 0 * Real.cos (α i)| ≤ ω * d 1 := by
      rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans h2
    have t2 : |d 1 * Real.sin (α i)| = d 1 * |Real.sin (α i)| := by rw [abs_mul, abs_of_nonneg h0]
    have t3 := abs_sub_abs_le_abs_sub (d 1 * Real.sin (α i)) (-(d 0 * Real.cos (α i)))
    rw [abs_neg, sub_neg_eq_add, add_comm (d 1 * _)] at t3
    linarith
  have p2 : ∀ i, proj (u i) d ≤ 2 * d 1 := fun i => (proj_le_norm _ d).trans nd
  have S1 := H.sum_sub_edgeLen_le hk D.ball (by linarith : ‖d‖ ≤ k) D.le hle
  have key : ∀ i, d 1 * (edgeLen α u c i * |Real.sin (α i)| * (z i - r') ^ 2) - 16 * ω * d 1 * edgeLen α u c i -
      32 * d 1 * (edgeLen α u c i - edgeLen α u (cutC u c d) i) ≤ edgeLen α u (cutC u c d) i * proj (u i) d * (z i - r) ^ 2 := fun i => by
    have l0 := edgeLen_nonneg (α := α) (u := u) (c := cutC u c d) i
    have l1 := edgeLen_nonneg (α := α) (u := u) (c := c) i
    have l2 := edgeLen_cutC_le H.ang H.bdd hle i
    have q0 := sq_nonneg (z i - r')
    obtain ⟨q1, q2⟩ := q i
    have P0 := proj_nonneg (u i) d
    have a1 : edgeLen α u (cutC u c d) i * proj (u i) d * (z i - r') ^ 2 ≤ edgeLen α u (cutC u c d) i * proj (u i) d * (z i - r) ^ 2 :=
      mul_le_mul_of_nonneg_left q1 (mul_nonneg l0 P0)
    have a2 : (edgeLen α u c i - edgeLen α u (cutC u c d) i) * (proj (u i) d * (z i - r') ^ 2) ≤
        (edgeLen α u c i - edgeLen α u (cutC u c d) i) * (2 * d 1 * 16) :=
      mul_le_mul_of_nonneg_left (mul_le_mul (p2 i) q2 q0 (by linarith)) (by linarith)
    have a3 : edgeLen α u c i * (z i - r') ^ 2 * (d 1 * (|Real.sin (α i)| - ω)) ≤ edgeLen α u c i * (z i - r') ^ 2 * proj (u i) d :=
      mul_le_mul_of_nonneg_left (p1 i) (mul_nonneg l1 q0)
    have a4 : edgeLen α u c i * (ω * d 1) * (z i - r') ^ 2 ≤ edgeLen α u c i * (ω * d 1) * 16 :=
      mul_le_mul_of_nonneg_left q2 (mul_nonneg l1 (mul_nonneg hω0 h0))
    linarith
  refine le_trans ?_ (Finset.sum_le_sum fun i _ => key i)
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  have b1 := mul_le_mul_of_nonneg_left (hτ r') h0
  have b2 : 16 * ω * d 1 * ∑ i, edgeLen α u c i ≤ 16 * ω * d 1 * 4 :=
    mul_le_mul_of_nonneg_left (hsum.trans Real.pi_le_four) (by positivity)
  have b3 : 2 * ‖d‖ / k ≤ τ / 128 := by
    rw [div_le_iff₀ hk]; nlinarith
  have b4 := mul_le_mul_of_nonneg_left (S1.trans b3) (by linarith : 0 ≤ 32 * d 1)
  have b5 := mul_le_mul_of_nonneg_right hω h0
  linarith

/-- **The inequality along the rays when the velocities are not concentrated.** -/
theorem NetData.spread_curv [DecidableEq ι] (D : NetData α u c z k) (hBM : ∀ q ∈ Icc (1 : ℝ) 3, LogBrunnMinkowski q)
    (he : 0 < e) (he1 : e ≤ 1 / 2) (q : Icc (1 : ℝ) 3) (hq : (q : ℝ) = 1 + e)
    (HS : IsImage T u v ε) (hy : 0 < y) (hy1 : y ≤ 1) (hT : ∀ r, ‖T (rayP r)‖ = √(r ^ 2 + y ^ 2))
    (hτ : ∀ ρ : ℝ, τ ≤ ∑ i, edgeLen α u c i * |Real.sin (α i)| * (z i - ρ) ^ 2)
    (τ0 : 0 < τ) (hω : 256 * ω ≤ τ) (hω0 : 0 < ω) (hω1 : ω ≤ 1) (hs0 : 0 < s) (hs : 512 * s ≤ k * τ) (hsk : 8 * s ≤ k) :
    τ / 4 * s ^ 2 * ω * y ^ (-(1 - e)) - varConst k * e * (4 + curv areaFun u c z) * (momConst 1 * wA y e 1) ≤
      (2 + e) * curv (logChord (ExpLaw.single q).law) v (fun i => c i + ε i) z *
        (2 ^ e / e * (volume (wulff u c)).toReal * (y ^ (-(1 - e)) * wI e)) := by
  classical
  have hk := D.k_pos
  have H := D.net
  have hK := H.isBody
  have hs1 : s ≤ 1 := by linarith [D.k_le]
  have ms : MeasurableSet {d : Plane | 0 ≤ d 1 ∧ d 1 ≤ s ∧ |d 0| ≤ ω * d 1} := by
    have c1 : IsClosed {d : Plane | 0 ≤ d 1} := isClosed_le (by fun_prop) (by fun_prop)
    have c2 : IsClosed {d : Plane | d 1 ≤ s} := isClosed_le (by fun_prop) (by fun_prop)
    have c3 : IsClosed {d : Plane | |d 0| ≤ ω * d 1} := isClosed_le (by fun_prop) (by fun_prop)
    exact (c1.inter (c2.inter c3)).measurableSet
  set A : Set Plane := {d : Plane | 0 ≤ d 1 ∧ d 1 ≤ s ∧ |d 0| ≤ ω * d 1} with hA
  set g : Plane → ℝ := A.indicator fun d : Plane => τ / 2 * d 1 with hg
  have gm : Measurable g := Measurable.indicator (by fun_prop) ms
  have g0 : ∀ d, 0 ≤ g d := fun d => indicator_nonneg (fun d (hd : d ∈ A) => mul_nonneg (by linarith) hd.1) d
  have C0 : 0 ≤ τ / 2 * s / (k ^ 2 / 2) := by positivity
  have gC : ∀ d, g d ≤ τ / 2 * s / (k ^ 2 / 2) * covR (wulff u c) d := fun d => by
    by_cases h : d ∈ A
    · rw [hg, indicator_of_mem h]
      obtain ⟨h0, h1, h2⟩ := h
      have nd : ‖d‖ ≤ 2 * d 1 := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
        refine Real.sqrt_le_iff.2 ⟨by linarith, ?_⟩
        rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs (d 1)]
        have : |d 0| ≤ d 1 := h2.trans (mul_le_of_le_one_left h0 hω1)
        nlinarith [abs_nonneg (d 0)]
      have hd : ‖d‖ ≤ k / 4 := by linarith
      have := D.cut_area_ge hd
      rw [← H.covR_eq_pol fun i => (D.cut_lt hd i).le] at this
      calc τ / 2 * d 1 ≤ τ / 2 * s := by gcongr
        _ = τ / 2 * s / (k ^ 2 / 2) * (k ^ 2 / 2) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left this C0
    · rw [hg, indicator_of_notMem h]; exact mul_nonneg C0 (covR_nonneg _ _)
  have hG : ∀ d, CutOpen u c d → ∀ r : ℝ, g d ≤ ∑ i, edgeLen α u (cutC u c d) i * proj (u i) d * (z i - r) ^ 2 := fun d _ r => by
    by_cases h : d ∈ A
    · rw [hg, indicator_of_mem h]
      exact D.spread_le hτ τ0 hω hω0.le hω1 hs hsk h.1 h.2.1 h.2.2 r
    · rw [hg, indicator_of_notMem h]
      exact Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (edgeLen_nonneg i) (proj_nonneg _ _)) (sq_nonneg _)
  have M := D.ray_curv_net hBM he he1 q hq (ρ := 0) (fun i => by rw [sub_zero]; exact D.vel i) HS hy hy1 hT (W1 := fun r => wQ y e r) (W2 := fun _ => 0)
    (continuous_wQ hy).measurable measurable_const (fun _ => wQ_nonneg) (fun _ => le_rfl) (fun r => add_zero _) C0 gm g0 gC hG (G2 := 0)
    (fun η hη => Eventually.of_forall fun t => by simp only [zero_mul, integral_zero]; simp [hη.le])
  have iy := integrable_wQ (w := y) hy (by linarith : e < 1)
  have G0 : ∀ r, 0 ≤ rayAvg e g (rayP r) := fun r => integral_nonneg fun x => mul_nonneg (Real.exp_pos _).le (g0 _)
  have iJ := (integrable_wQ_rayInt hK hy he (by linarith)).const_mul (τ / 2 * s / (k ^ 2 / 2))
  have iG : Integrable fun r => wQ y e (r - 0) * rayAvg e g (rayP r) := by
    simp only [sub_zero]
    refine iJ.mono' ((continuous_wQ hy).measurable.mul (measurable_rayAvg gm e)).aestronglyMeasurable (ae_of_all _ fun r => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg wQ_nonneg (G0 r)), mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ wQ_nonneg
    have h1 := hK.integrable_rayDens he (rayP_ne_zero r)
    rw [rayInt, ← MeasureTheory.integral_const_mul]
    refine integral_mono (integrable_rayAvg hK gm g0 gC he (rayP_ne_zero r)) (h1.const_mul _) fun x => ?_
    simp only [rayDens]
    nlinarith [mul_le_mul_of_nonneg_left (gC (Real.exp x • rayP r)) (Real.exp_pos (e * x)).le]
  have m1 := tilt_wQ_le (l := τ / 4 * s ^ 2) (ω := ω) hy hy1 he hω0 hω1 (by positivity) G0 iG (by linarith) fun r hr => by
    rw [sub_zero] at hr
    have e1 : ∀ x, Real.exp (e * x) * g (Real.exp x • rayP r) = (Iic (Real.log s)).indicator (fun x => Real.exp ((1 + e) * x) * (τ / 2)) x := fun x => by
      have hx : (Real.exp x • rayP r) ∈ A ↔ x ∈ Iic (Real.log s) := by
        have : (Real.exp x • rayP r) 0 = Real.exp x * r ∧ (Real.exp x • rayP r) 1 = Real.exp x := by simp [rayP]
        rw [hA, mem_ofPred_eq, this.1, this.2, mem_Iic, Real.le_log_iff_exp_le hs0, abs_mul, abs_of_pos (Real.exp_pos x), mul_comm]
        exact ⟨fun h => h.2.1, fun h => ⟨(Real.exp_pos x).le, h, mul_le_mul_of_nonneg_right hr (Real.exp_pos x).le⟩⟩
      by_cases h : x ∈ Iic (Real.log s)
      · rw [indicator_of_mem h, hg, indicator_of_mem (hx.2 h)]
        have : (Real.exp x • rayP r) 1 = Real.exp x := by simp [rayP]
        rw [this, one_add_mul, Real.exp_add]; ring
      · rw [indicator_of_notMem h, hg, indicator_of_notMem (mt hx.1 h), mul_zero]
    rw [rayAvg]
    simp only [e1]
    rw [integral_indicator measurableSet_Iic, integral_exp_Iic (by linarith) hs0]
    have : s ^ 2 ≤ s ^ (1 + e) := by
      rw [← Real.rpow_two]; exact Real.rpow_le_rpow_of_exponent_ge hs0 hs1 (by linarith)
    calc τ / 4 * s ^ 2 = s ^ 2 / 2 * (τ / 2) := by ring
      _ ≤ _ := by gcongr; linarith
  simp only [sub_zero] at m1
  rw [add_zero] at M
  exact le_trans (sub_le_sub_right m1 _) M

end InverseConstants
