/-
Copyright (c) 2026 YK-math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: YK-math
-/
module

public import InverseConstants.SqFrame

/-!
# The lower end for thin bodies: the polygons with a small second variation of the area
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal Pointwise

namespace InverseConstants

variable {ι : Type} [Fintype ι] {u : ι → Dir} {c z : ι → ℝ} {κ e w ω t ε θ : ℝ}

/-- The profile of the lower end for thin bodies. -/
noncomputable def thinLow (e κ : ℝ) : ℝ := κ ^ (1 - e) * (1 - κ ^ e)

lemma thinLow_nonneg (he : 0 ≤ e) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) : 0 ≤ thinLow e κ :=
  mul_nonneg (Real.rpow_nonneg hκ _) (by linarith [Real.rpow_le_one hκ hκ1 he])

lemma one_sub_rpow_le (hκ : 0 < κ) (e : ℝ) : 1 - κ ^ e ≤ e * -Real.log κ := by
  rw [Real.rpow_def_of_pos hκ]
  linarith [Real.add_one_le_exp (Real.log κ * e)]

lemma thinLow_le (he : 0 ≤ e) (he1 : e ≤ 1 / 2) (hκ : 0 < κ) (hκ1 : κ ≤ 1) : thinLow e κ ≤ e * (√κ * -Real.log κ) := by
  have h1 : κ ^ (1 - e) ≤ √κ := by
    rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_ge hκ hκ1 (by linarith)
  have h2 := one_sub_rpow_le hκ e
  have h3 : 0 ≤ 1 - κ ^ e := by linarith [Real.rpow_le_one hκ.le hκ1 he]
  calc _ ≤ √κ * (e * -Real.log κ) := mul_le_mul h1 h2 h3 (Real.sqrt_nonneg _)
    _ = _ := by ring

/-- The increment of a power dominates its logarithmic derivative. -/
lemma log_le_rpow_sub (hw : 0 < w) (ht : 0 < t) (e : ℝ) : e * Real.log (t / w) ≤ (t / w) ^ e - 1 := by
  rw [Real.rpow_def_of_pos (by positivity)]
  linarith [Real.add_one_le_exp (Real.log (t / w) * e)]

lemma rpow_mul_sub (hw : 0 < w) (ht : 0 < t) (e : ℝ) : w ^ (1 - e) * (t ^ e - w ^ e) = w * ((t / w) ^ e - 1) := by
  have h := Real.rpow_pos_of_pos hw e
  rw [Real.rpow_sub hw, Real.rpow_one, Real.div_rpow ht.le hw.le]
  field_simp

/-- The comparison of the profile of an image with the profile of the extreme ratio. -/
lemma thinLow_compare (he : 0 < e) (he1 : e ≤ 1 / 2) (hκ : 0 < κ) (hw : 0 < w) (hw1 : w ≤ 1) (hω : 0 < ω) (hω1 : ω ≤ 1) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hθε : 1 - ε / 2 ≤ θ) (hκw : κ * θ ≤ w) (hκω : κ < ω) (h1 : -Real.log ω ≤ ε / 4 * -Real.log κ) (h2 : e * -Real.log ω ≤ ε / 4)
    (h3 : √κ * -Real.log κ ≤ ω / 8 * Real.log (1 + ω ^ 2)) :
    (1 - ε) * thinLow e κ ≤ w ^ (1 - e) * (√(ω ^ 2 + w ^ 2) ^ e - w ^ e) := by
  have hκ1 : κ ≤ 1 := hκω.le.trans hω1
  have M0 := thinLow_nonneg he.le hκ.le hκ1
  have M1 := thinLow_le he.le he1 hκ hκ1
  have M2 : (1 - ε) * thinLow e κ ≤ thinLow e κ := by nlinarith
  have hl : 0 ≤ Real.log (1 + ω ^ 2) := Real.log_nonneg (by nlinarith)
  have hl1 : Real.log (1 + ω ^ 2) ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + ω ^ 2 by positivity)
    nlinarith
  have hq : ω ≤ √(ω ^ 2 + w ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith)
  rcases le_total w (ω / 4) with hw4 | hw4
  · -- the concave minorant
    have m1 : w ^ (1 - e) * (ω ^ e - w ^ e) ≤ w ^ (1 - e) * (√(ω ^ 2 + w ^ 2) ^ e - w ^ e) := by gcongr
    refine le_trans ?_ m1
    have eq : ∀ x : ℝ, 0 < x → x ^ (1 - e) * (ω ^ e - x ^ e) = ω ^ e * x ^ (1 - e) - x := fun x hx => by
      rw [mul_sub, ← Real.rpow_add hx, sub_add_cancel, Real.rpow_one, mul_comm]
    have hconc : ConcaveOn ℝ (Ici 0) fun x : ℝ => ω ^ e * x ^ (1 - e) - x := by
      have a := (Real.concaveOn_rpow (p := 1 - e) (by linarith) (by linarith)).smul (Real.rpow_nonneg hω.le e)
      exact a.sub (convexOn_id (convex_Ici 0))
    have hx0 : 0 < κ * θ := by positivity
    have mn := hconc.min_le_of_mem_Icc (x := κ * θ) (y := ω / 4) (z := w) hx0.le (show (0 : ℝ) ≤ ω / 4 by positivity) ⟨hκw, hw4⟩
    rw [← eq _ hw, ← eq _ hx0, ← eq _ (by positivity)] at mn
    refine le_trans (le_min ?_ ?_) mn
    · -- the smallest ratio
      have a1 : (1 - ε / 2) * κ ^ (1 - e) ≤ (κ * θ) ^ (1 - e) := by
        rw [Real.mul_rpow hκ.le hθ.le, mul_comm]
        have : θ ≤ θ ^ (1 - e) := by
          have := Real.rpow_le_rpow_of_exponent_ge hθ hθ1 (show 1 - e ≤ 1 by linarith)
          rwa [Real.rpow_one] at this
        exact mul_le_mul_of_nonneg_left (hθε.trans this) (by positivity)
      have a2 : (κ * θ) ^ e ≤ κ ^ e := Real.rpow_le_rpow hx0.le (by nlinarith) he.le
      set L := -Real.log κ with hL
      have L0 : 0 < L := by
        have : Real.log κ < 0 := Real.log_neg hκ (hκω.trans_le hω1)
        linarith
      have a3 : e * L ≤ (1 + e * L) * (1 - κ ^ e) := by
        have p : κ ^ e = Real.exp (-(e * L)) := by rw [Real.rpow_def_of_pos hκ, hL]; congr 1; ring
        have h := Real.add_one_le_exp (e * L)
        have h' : Real.exp (e * L) * κ ^ e = 1 := by rw [p, ← Real.exp_add]; simp
        have : 0 < κ ^ e := by positivity
        nlinarith
      have a4 : 1 - ω ^ e ≤ ε / 2 * (1 - κ ^ e) := by
        have b := one_sub_rpow_le hω e
        have pL : 0 < 1 + e * L := by positivity
        have b1 : (1 + e * L) * (e * -Real.log ω) ≤ ε / 2 * (e * L) := by
          have c1 : e * -Real.log ω ≤ e * (ε / 4 * L) := mul_le_mul_of_nonneg_left h1 he.le
          have c2 : e * L * (e * -Real.log ω) ≤ e * L * (ε / 4) := mul_le_mul_of_nonneg_left h2 (by positivity)
          linarith
        have b2 : ε / 2 * (e * L) ≤ ε / 2 * ((1 + e * L) * (1 - κ ^ e)) := mul_le_mul_of_nonneg_left a3 (by positivity)
        refine le_of_mul_le_mul_left ?_ pL
        calc _ ≤ (1 + e * L) * (e * -Real.log ω) := mul_le_mul_of_nonneg_left b pL.le
          _ ≤ _ := by linarith
      have K0 : 0 ≤ 1 - κ ^ e := by linarith [Real.rpow_le_one hκ.le hκ1 he.le]
      have a5 : (1 - ε / 2) * (1 - κ ^ e) ≤ ω ^ e - (κ * θ) ^ e := by linarith
      calc (1 - ε) * thinLow e κ ≤ ((1 - ε / 2) * (1 - ε / 2)) * thinLow e κ := by
            refine mul_le_mul_of_nonneg_right ?_ M0; nlinarith
        _ = ((1 - ε / 2) * κ ^ (1 - e)) * ((1 - ε / 2) * (1 - κ ^ e)) := by unfold thinLow; ring
        _ ≤ _ := mul_le_mul a1 a5 (mul_nonneg (by linarith) K0) (by positivity)
    · rw [rpow_mul_sub (by positivity) hω]
      have b := log_le_rpow_sub (w := ω / 4) (t := ω) (by positivity) hω e
      have e4 : ω / (ω / 4) = 4 := by field_simp
      rw [e4] at b ⊢
      have l4 : (1 : ℝ) ≤ Real.log 4 := by
        rw [Real.le_log_iff_exp_le (by norm_num)]; linarith [Real.exp_one_lt_d9]
      calc _ ≤ thinLow e κ := M2
        _ ≤ e * (√κ * -Real.log κ) := M1
        _ ≤ e * (ω / 8 * Real.log (1 + ω ^ 2)) := mul_le_mul_of_nonneg_left h3 he.le
        _ ≤ ω / 4 * (e * Real.log 4) := by
          have : ω / 8 * Real.log (1 + ω ^ 2) ≤ ω / 4 * Real.log 4 := by nlinarith
          nlinarith
        _ ≤ _ := mul_le_mul_of_nonneg_left b (by positivity)
  · have hq0 : 0 < √(ω ^ 2 + w ^ 2) := hω.trans_le hq
    rw [rpow_mul_sub hw hq0]
    have b := log_le_rpow_sub hw hq0 e
    have e1 : Real.log (√(ω ^ 2 + w ^ 2) / w) = Real.log (1 + ω ^ 2 / w ^ 2) / 2 := by
      rw [← Real.log_sqrt (by positivity)]
      congr 1
      rw [show 1 + ω ^ 2 / w ^ 2 = (ω ^ 2 + w ^ 2) / w ^ 2 by field_simp; ring, Real.sqrt_div' _ (by positivity), Real.sqrt_sq hw.le]
    have e2 : Real.log (1 + ω ^ 2) ≤ Real.log (1 + ω ^ 2 / w ^ 2) := by
      refine Real.log_le_log (by positivity) ?_
      have : ω ^ 2 ≤ ω ^ 2 / w ^ 2 := by
        rw [le_div_iff₀ (by positivity)]
        exact mul_le_of_le_one_right (by positivity) (by nlinarith)
      linarith
    calc _ ≤ thinLow e κ := M2
      _ ≤ e * (√κ * -Real.log κ) := M1
      _ ≤ e * (ω / 8 * Real.log (1 + ω ^ 2)) := mul_le_mul_of_nonneg_left h3 he.le
      _ = ω / 4 * (e * (Real.log (1 + ω ^ 2) / 2)) := by ring
      _ ≤ w * (e * (Real.log (1 + ω ^ 2 / w ^ 2) / 2)) := by gcongr
      _ ≤ _ := by rw [← e1]; exact mul_le_mul_of_nonneg_left b hw.le

/-- The constant of the main term. -/
noncomputable def bandC (t e : ℝ) : ℝ :=
  (4 * (1 - 2 * (t + t ^ 2)) ^ 2 * (1 - 16 * (2 * t + 2 * t)) * (2 * ((1 - 2 * t) ^ (2 + e) / ((1 + e) * (2 + e)))) - varConst (1 / 4) * e * 5 * momConst t) /
    ((2 + e) * 2 ^ e * wI e)

lemma exists_bandC (hε : 0 < ε) : ∃ t : ℝ, 0 < t ∧ t ≤ 1 / 256 ∧ t ≤ ε ∧ ∀ᶠ e in 𝓝[>] (0 : ℝ), 2 / Real.pi - ε ≤ bandC t e := by
  have T1 : Tendsto (fun t : ℝ => 4 * (1 - 2 * (t + t ^ 2)) ^ 2 * (1 - 16 * (2 * t + 2 * t)) * (2 * ((1 - 2 * t) ^ 2 / 2)) / (2 * Real.pi)) (𝓝[>] 0) (𝓝 (2 / Real.pi)) := by
    have c : Continuous fun t : ℝ => 4 * (1 - 2 * (t + t ^ 2)) ^ 2 * (1 - 16 * (2 * t + 2 * t)) * (2 * ((1 - 2 * t) ^ 2 / 2)) / (2 * Real.pi) := by fun_prop
    have := c.tendsto 0
    refine (this.mono_left nhdsWithin_le_nhds).congr' ?_ |>.trans (le_of_eq ?_)
    · exact Eventually.of_forall fun _ => rfl
    · congr 1; norm_num; field_simp; norm_num
  have m : Ioo (0 : ℝ) (min (1 / 256) ε) ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT (by positivity)
  obtain ⟨t, h1, h2⟩ := ((T1.eventually_const_lt (show 2 / Real.pi - ε < 2 / Real.pi by linarith)).and m).exists
  have t1 := h2.2.le.trans (min_le_left _ _)
  refine ⟨t, h2.1, t1, h2.2.le.trans (min_le_right _ _), ?_⟩
  have h2t : 0 < 1 - 2 * t := by linarith
  have T2 : Tendsto (bandC t) (𝓝[>] 0) (𝓝 (4 * (1 - 2 * (t + t ^ 2)) ^ 2 * (1 - 16 * (2 * t + 2 * t)) * (2 * ((1 - 2 * t) ^ 2 / 2)) / (2 * Real.pi))) := by
    have n : Tendsto (fun e : ℝ => 4 * (1 - 2 * (t + t ^ 2)) ^ 2 * (1 - 16 * (2 * t + 2 * t)) * (2 * ((1 - 2 * t) ^ (2 + e) / ((1 + e) * (2 + e)))) -
        varConst (1 / 4) * e * 5 * momConst t) (𝓝[>] 0) (𝓝 (4 * (1 - 2 * (t + t ^ 2)) ^ 2 * (1 - 16 * (2 * t + 2 * t)) * (2 * ((1 - 2 * t) ^ 2 / 2)))) := by
      have c : ContinuousAt (fun e : ℝ => 4 * (1 - 2 * (t + t ^ 2)) ^ 2 * (1 - 16 * (2 * t + 2 * t)) * (2 * ((1 - 2 * t) ^ (2 + e) / ((1 + e) * (2 + e)))) -
          varConst (1 / 4) * e * 5 * momConst t) 0 := by
        have : ContinuousAt (fun e : ℝ => (1 - 2 * t) ^ (2 + e)) 0 := (continuousAt_const.rpow (by fun_prop) (Or.inl h2t.ne'))
        fun_prop (disch := norm_num)
      have := c.tendsto
      refine (this.mono_left nhdsWithin_le_nhds).trans (le_of_eq ?_)
      congr 1
      simp only [add_zero, mul_zero, zero_mul, sub_zero, one_mul]
      rw [show ((1 - 2 * t) ^ (2 : ℝ)) = (1 - 2 * t) ^ 2 by exact_mod_cast Real.rpow_natCast _ 2]
    have d : Tendsto (fun e : ℝ => (2 + e) * 2 ^ e * wI e) (𝓝[>] 0) (𝓝 (2 * Real.pi)) := by
      have c : ContinuousAt (fun e : ℝ => (2 + e) * (2 : ℝ) ^ e) 0 := by
        have : ContinuousAt (fun e : ℝ => (2 : ℝ) ^ e) 0 := (continuousAt_const.rpow continuousAt_id (Or.inl two_ne_zero))
        fun_prop
      have := (c.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))).mul tendsto_wI
      simpa using this
    exact n.div d (by positivity)
  exact (T2.eventually_const_lt h1).mono fun e he => he.le

end InverseConstants
