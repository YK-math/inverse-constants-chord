/-
Copyright (c) 2026 YK-math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: YK-math
-/
module

public import InverseConstants.RayHolder

/-!
# The first derivatives of the slices in two directions
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal Pointwise

namespace InverseConstants

variable {ι : Type} [Fintype ι] {u : ι → Dir} {α c z : ι → ℝ} {k s S : ℝ} {w w' : Plane}

lemma cutC_wulff_subset {d : Plane} (h : CutOpen u c d) : wulff u (cutC u c d) ⊆ wulff u c := fun x hx i =>
  (hx i).trans (by rw [h.exp_cutC]; linarith [proj_nonneg (u i) d])

lemma proj_le_add (θ : Dir) (w w' : Plane) : proj θ w ≤ proj θ w' + ‖w - w'‖ := by
  have := proj_add_le θ w' (w - w')
  rw [add_sub_cancel] at this
  exact this.trans (by gcongr; exact proj_le_norm _ _)

/-- The constant of the comparison of two directions. -/
noncomputable def dirConst (k : ℝ) : ℝ := 32 * (8 + 16 * netConst k) / k

namespace NetData

variable [DecidableEq ι] (D : NetData α u c z k)

include D

/-- The length of the longest translation in the direction `w` for which the intersection has an interior point. -/
lemma exists_cut (hw : ‖w‖ = 1) : ∃ S, k ≤ S ∧ S ≤ 2 ∧ (∀ s > 0, CutOpen u c (s • w) ↔ s < S) ∧ ∀ i, proj (u i) w / 2 * S ≤ Real.exp (c i) := by
  have hk := D.k_pos
  have hne : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := D.le ((2 : ℝ) • w) (fun i => isEmptyElim i)
    rw [norm_smul, hw] at this; norm_num at this
  set f : ι → ℝ := fun i => proj (u i) w / 2 / Real.exp (c i) with hf
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  have fj : ∀ i, proj (u i) w / 2 ≤ f j * Real.exp (c i) := fun i => (div_le_iff₀ (Real.exp_pos _)).1 (hj i (Finset.mem_univ _))
  have f0 : 0 ≤ f j := by have := proj_nonneg (u j) w; positivity
  have half : 1 / 2 ≤ f j := by
    by_contra h
    push Not at h
    have m0 : 0 < max (2 * f j) (1 / 2) := lt_max_of_lt_right (by norm_num)
    have m1 : max (2 * f j) (1 / 2) < 1 := max_lt (by linarith) (by norm_num)
    have := D.le ((max (2 * f j) (1 / 2))⁻¹ • w) fun i => by
      rw [proj_smul, abs_of_pos (inv_pos.2 m0), inv_mul_le_iff₀ m0]
      have := fj i
      have e := Real.exp_pos (c i)
      nlinarith [le_max_left (2 * f j) (1 / 2)]
    rw [norm_smul, hw, mul_one, Real.norm_of_nonneg (inv_pos.2 m0).le] at this
    have := (one_lt_inv₀ m0).2 m1
    linarith
  have fp : 0 < f j := by linarith
  refine ⟨(f j)⁻¹, ?_, ?_, fun s hs => ?_, fun i => ?_⟩
  · rw [le_inv_comm₀ hk fp, hf]
    simp only
    rw [div_le_iff₀ (Real.exp_pos _)]
    have h1 := D.le_exp j
    have h2 := (proj_le_norm (u j) w).trans hw.le
    have : 1 ≤ k⁻¹ * Real.exp (c j) := by rw [inv_mul_eq_div, le_div_iff₀ hk]; linarith
    linarith
  · rw [inv_le_comm₀ fp two_pos]; linarith
  · rw [lt_inv_comm₀ hs fp]
    simp only [CutOpen, proj_smul, abs_of_pos hs]
    constructor
    · intro h
      have := h j
      simp only [hf]
      rw [div_lt_iff₀ (Real.exp_pos _), inv_mul_eq_div, lt_div_iff₀ hs]
      linarith
    · intro h i
      have h1 := fj i
      have h2 : f j * Real.exp (c i) < s⁻¹ * Real.exp (c i) := mul_lt_mul_of_pos_right h (Real.exp_pos _)
      have h3 : proj (u i) w / 2 < s⁻¹ * Real.exp (c i) := h1.trans_lt h2
      rw [inv_mul_eq_div, lt_div_iff₀ hs] at h3
      linarith
  · rw [mul_inv_le_iff₀ fp, mul_comm]; exact fj i

lemma dirConst_pos : 0 < dirConst k := by have := D.k_pos; have := D.netConst_pos; unfold dirConst; positivity

/-- **The first derivatives of the slices for two directions.** -/
lemma covD_sub_sq_le (hBM : ∀ q ∈ Icc (1 : ℝ) 3, LogBrunnMinkowski q) (hs : 0 < s) (hsS : s < S)
    (ho : ∀ s > 0, CutOpen u c (s • w) ↔ s < S) (hS : ∀ i, proj (u i) w / 2 * S ≤ Real.exp (c i)) :
    (covD α u c z (s • w) - covD α u c z (s • w')) ^ 2 ≤
      dirConst k * (4 + curv areaFun u c z) * (‖w - w'‖ * (s / (1 - s / S))) := by
  classical
  have hk := D.k_pos
  have N0 := D.netConst_pos.le
  have E0 : 0 ≤ curv areaFun u c z := (logFunctional_logChord (ExpLaw.single expOne) hBM).curv_nonneg D.poly z
  have S0 : 0 < S := hs.trans hsS
  set m := 1 - s / S with hm
  have m0 : 0 < m := sub_pos.2 ((div_lt_one S0).2 hsS)
  have o := (ho s hs).2 hsS
  set ρ := ‖w - w'‖ with hρ
  have ρ0 : 0 ≤ ρ := norm_nonneg _
  have H := D.net
  -- it is enough to bound the form
  have key : ∀ (x : ι → ℝ) (v : ℝ), v = 2 * ∑ i, x i * (Real.exp (c i) * z i) →
      -pol α x x + netConst k * pol α (edgeLen α u c) x ^ 2 ≤ (8 + 16 * netConst k) * (2 / k * (ρ * (s / m))) →
      v ^ 2 ≤ dirConst k * (4 + curv areaFun u c z) * (ρ * (s / m)) := fun x v hv hx => by
    rw [hv, mul_pow]
    calc _ ≤ 2 ^ 2 * ((-pol α x x + netConst k * pol α (edgeLen α u c) x ^ 2) * (4 * (4 + curv areaFun u c z))) :=
          mul_le_mul_of_nonneg_left (D.sum_sq_le hBM x) (by norm_num)
      _ ≤ 2 ^ 2 * (((8 + 16 * netConst k) * (2 / k * (ρ * (s / m)))) * (4 * (4 + curv areaFun u c z))) := by gcongr
      _ = _ := by unfold dirConst; ring
  have base : ∀ i, Real.exp (c i) * m ≤ Real.exp (c i) - s * proj (u i) w / 2 := fun i => by
    have := mul_le_mul_of_nonneg_left (hS i) (div_pos hs S0).le
    have e : s / S * (proj (u i) w / 2 * S) = s * proj (u i) w / 2 := by field_simp
    rw [e] at this
    rw [hm]; linarith
  have cC : ∀ i, Real.exp (cutC u c (s • w) i) = Real.exp (c i) - s * proj (u i) w / 2 := fun i => by
    rw [o.exp_cutC, proj_smul, abs_of_pos hs]
  have B1 : ∀ x ∈ wulff u (cutC u c (s • w)), ‖x‖ ≤ 1 := fun x hx => D.le x (cutC_wulff_subset o hx)
  have e1 : covD α u c z (s • w) = 2 * ∑ i, edgeLen α u (cutC u c (s • w)) i * (Real.exp (c i) * z i) := ite_eq_left o
  rcases lt_or_ge (s * ρ / k) m with hc | hc
  · -- both intersections are open
    have near : ∀ i, |s * proj (u i) w / 2 - s * proj (u i) w' / 2| ≤ s * ρ / 2 := fun i => by
      have a := proj_le_add (u i) w w'
      have b := proj_le_add (u i) w' w
      rw [norm_sub_rev w' w] at b
      rw [abs_le]; constructor <;> nlinarith
    have hc' : s * ρ < k * m := by rwa [div_lt_iff₀ hk, mul_comm m] at hc
    have base2 : ∀ i, Real.exp (c i) * m / 2 ≤ Real.exp (c i) - s * proj (u i) w' / 2 := fun i => by
      have a := (abs_le.1 (near i)).1
      have b := base i
      have : k * m ≤ Real.exp (c i) * m := mul_le_mul_of_nonneg_right (D.le_exp i) m0.le
      linarith
    have o' : CutOpen u c (s • w') := fun i => by
      rw [proj_smul, abs_of_pos hs]
      have := base2 i
      have : 0 < Real.exp (c i) * m := by positivity
      linarith
    have cC' : ∀ i, Real.exp (cutC u c (s • w') i) = Real.exp (c i) - s * proj (u i) w' / 2 := fun i => by
      rw [o'.exp_cutC, proj_smul, abs_of_pos hs]
    have B2 : ∀ x ∈ wulff u (cutC u c (s • w')), ‖x‖ ≤ 1 := fun x hx => D.le x (cutC_wulff_subset o' hx)
    have e2 : covD α u c z (s • w') = 2 * ∑ i, edgeLen α u (cutC u c (s • w')) i * (Real.exp (c i) * z i) := ite_eq_left o'
    refine key (edgeLen α u (cutC u c (s • w)) - edgeLen α u (cutC u c (s • w'))) _ ?_ ?_
    · rw [e1, e2, ← mul_sub, ← Finset.sum_sub_distrib]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by rw [Pi.sub_apply]; ring
    · have small : ∀ i, ∀ y, Real.exp (c i) * m / 2 ≤ y → s * ρ / 2 ≤ 2 / k * (ρ * (s / m)) * y := fun i y hy => by
        have a : k * m / 2 ≤ y := le_trans (by have := D.le_exp i; gcongr) hy
        calc _ ≤ 2 / k * (ρ * (s / m)) * (k * m / 2) := by
              rw [show 2 / k * (ρ * (s / m)) * (k * m / 2) = s * ρ by field_simp]
              linarith [mul_nonneg hs.le ρ0]
          _ ≤ _ := by gcongr
      refine form_sub_le_mul H (H.congr _) (H.congr _) D.le B1 B2 N0 (by positivity) (fun i => ?_) fun i => ?_
      · rw [cC, cC']
        have := small i _ (base2 i)
        have := (abs_le.1 (near i)).1
        linarith
      · rw [cC, cC']
        have p : 0 < Real.exp (c i) * m := by positivity
        have := small i (Real.exp (c i) - s * proj (u i) w / 2) (by linarith [base i])
        have := (abs_le.1 (near i)).2
        linarith
  · have one : 1 ≤ 2 / k * (ρ * (s / m)) := by
      have : m / m ≤ s * ρ / k / m := by gcongr
      rw [div_self m0.ne'] at this
      calc _ ≤ 2 * (s * ρ / k / m) := by linarith
        _ = _ := by ring
    have big : 8 + 16 * netConst k ≤ (8 + 16 * netConst k) * (2 / k * (ρ * (s / m))) := le_mul_of_one_le_right (by positivity) one
    by_cases o' : CutOpen u c (s • w')
    · have B2 : ∀ x ∈ wulff u (cutC u c (s • w')), ‖x‖ ≤ 1 := fun x hx => D.le x (cutC_wulff_subset o' hx)
      have e2 : covD α u c z (s • w') = 2 * ∑ i, edgeLen α u (cutC u c (s • w')) i * (Real.exp (c i) * z i) := ite_eq_left o'
      refine key (edgeLen α u (cutC u c (s • w)) - edgeLen α u (cutC u c (s • w'))) _ ?_
        ((form_sub_le H (H.congr _) (H.congr _) D.le B1 B2 N0).trans big)
      rw [e1, e2, ← mul_sub, ← Finset.sum_sub_distrib]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by rw [Pi.sub_apply]; ring
    · have e2 : covD α u c z (s • w') = 0 := ite_eq_right o'
      exact key (edgeLen α u (cutC u c (s • w))) _ (by rw [e1, e2, sub_zero]) ((form_le_one H (H.congr _) D.le B1 N0).trans big)

end NetData

end InverseConstants
