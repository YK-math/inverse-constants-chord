/-
Copyright (c) 2026 YK-math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: YK-math
-/
module

public import InverseConstants.RayMain
public import InverseConstants.NetPoint

/-!
# The dependence of the first derivatives of the slices on the translation
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal Pointwise

namespace InverseConstants

variable {ι : Type} [Fintype ι] {u : ι → Dir} {α c c₁ c₂ z x : ι → ℝ} {k : ℝ} {d d' : Plane}

/-- The first derivative of the area for the velocity `z`. -/
lemma sum_len_bound (H₁ : IsNet α u c₁) (hB : ∀ x ∈ wulff u c₁, ‖x‖ ≤ 1) :
    0 ≤ ∑ i, edgeLen α u c₁ i ∧ ∑ i, edgeLen α u c₁ i ≤ 4 := by
  refine ⟨Finset.sum_nonneg fun i _ => edgeLen_nonneg i, ?_⟩
  rw [← integral_wid (α := α)]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := Real.pi) (f := wid α (edgeLen α u c₁)) (C := 1)
    fun θ _ => by
      rw [H₁.wid_eq, Real.norm_of_nonneg (H₁.isBody.supp_pos _).le]
      exact H₁.isBody.supp_le fun x hx => (proj_le_norm θ x).trans (hB x hx)
  rw [sub_zero, abs_of_pos Real.pi_pos, one_mul] at this
  exact ((le_abs_self _).trans this).trans Real.pi_le_four

/-! ### Two polygons with the same normals -/

lemma supp_le_mul (H₁ : IsNet α u c₁) (H₂ : IsNet α u c₂) {σ : ℝ} (hσ : 0 ≤ σ) (h : ∀ i, Real.exp (c₁ i) ≤ (1 + σ) * Real.exp (c₂ i))
    (θ : Dir) : supp (wulff u c₁) θ ≤ (1 + σ) * supp (wulff u c₂) θ := by
  have p : 0 < 1 + σ := by linarith
  refine H₁.isBody.supp_le fun x hx => ?_
  have hx' : (1 + σ)⁻¹ • x ∈ wulff u c₂ := fun i => by
    rw [proj_smul, abs_of_pos (inv_pos.2 p), inv_mul_le_iff₀ p]
    exact (hx i).trans (h i)
  have := H₂.isBody.proj_le_supp hx' θ
  rw [proj_smul, abs_of_pos (inv_pos.2 p), inv_mul_le_iff₀ p] at this
  exact this

section Two

variable (H₀ : IsNet α u c) (H₁ : IsNet α u c₁) (H₂ : IsNet α u c₂) (B₀ : ∀ x ∈ wulff u c, ‖x‖ ≤ 1) (B₁ : ∀ x ∈ wulff u c₁, ‖x‖ ≤ 1)
  (B₂ : ∀ x ∈ wulff u c₂, ‖x‖ ≤ 1)

include H₂ in
lemma pol_eq_supp (x : ι → ℝ) : pol α x (edgeLen α u c₂) = ∑ i, x i * supp (wulff u c₂) (u i) :=
  Finset.sum_congr rfl fun i _ => by rw [H₂.wid_ang]

include H₀ B₀ H₁ B₁ in
lemma pol_len_mem : 0 ≤ pol α (edgeLen α u c) (edgeLen α u c₁) ∧ pol α (edgeLen α u c) (edgeLen α u c₁) ≤ 4 := by
  rw [pol_eq_supp H₁]
  have h0 := fun i => (H₁.isBody.supp_pos (u i)).le
  have h1 := fun i => H₁.isBody.supp_le (θ := u i) (a := 1) fun x hx => (proj_le_norm _ x).trans (B₁ x hx)
  refine ⟨Finset.sum_nonneg fun i _ => mul_nonneg (edgeLen_nonneg i) (h0 i), (Finset.sum_le_sum fun i _ => ?_).trans (sum_len_bound H₀ B₀).2⟩
  exact mul_le_of_le_one_right (edgeLen_nonneg i) (h1 i)

lemma neg_pol_sub : -pol α (edgeLen α u c₁ - edgeLen α u c₂) (edgeLen α u c₁ - edgeLen α u c₂) =
    2 * pol α (edgeLen α u c₁) (edgeLen α u c₂) - pol α (edgeLen α u c₁) (edgeLen α u c₁) - pol α (edgeLen α u c₂) (edgeLen α u c₂) := by
  rw [pol_sub_right, pol_symm (y := edgeLen α u c₁), pol_symm (y := edgeLen α u c₂), pol_sub_right, pol_sub_right,
    pol_symm (x := edgeLen α u c₂) (y := edgeLen α u c₁)]
  ring

include H₀ H₁ H₂ B₀ B₁ B₂ in
lemma form_sub_le {N : ℝ} (hN : 0 ≤ N) :
    -pol α (edgeLen α u c₁ - edgeLen α u c₂) (edgeLen α u c₁ - edgeLen α u c₂) +
      N * pol α (edgeLen α u c) (edgeLen α u c₁ - edgeLen α u c₂) ^ 2 ≤ 8 + 16 * N := by
  have h1 := pol_len_mem H₀ H₁ B₀ B₁
  have h2 := pol_len_mem H₀ H₂ B₀ B₂
  have h3 := pol_len_mem H₁ H₂ B₁ B₂
  have h4 := pol_len_mem H₁ H₁ B₁ B₁
  have h5 := pol_len_mem H₂ H₂ B₂ B₂
  have : pol α (edgeLen α u c) (edgeLen α u c₁ - edgeLen α u c₂) ^ 2 ≤ 16 := by
    rw [pol_sub_right]
    nlinarith [mul_nonneg (show 0 ≤ 4 - (pol α (edgeLen α u c) (edgeLen α u c₁) - pol α (edgeLen α u c) (edgeLen α u c₂)) by linarith)
      (show 0 ≤ 4 + (pol α (edgeLen α u c) (edgeLen α u c₁) - pol α (edgeLen α u c) (edgeLen α u c₂)) by linarith)]
  rw [neg_pol_sub]
  nlinarith

include H₀ H₁ B₀ B₁ in
lemma form_le_one {N : ℝ} (hN : 0 ≤ N) :
    -pol α (edgeLen α u c₁) (edgeLen α u c₁) + N * pol α (edgeLen α u c) (edgeLen α u c₁) ^ 2 ≤ 8 + 16 * N := by
  have h1 := pol_len_mem H₀ H₁ B₀ B₁
  have h4 := pol_len_mem H₁ H₁ B₁ B₁
  have : pol α (edgeLen α u c) (edgeLen α u c₁) ^ 2 ≤ 16 := by nlinarith
  nlinarith

include H₀ H₁ H₂ B₀ B₁ B₂ in
lemma form_sub_le_mul {N σ : ℝ} (hN : 0 ≤ N) (hσ : 0 ≤ σ) (h12 : ∀ i, Real.exp (c₁ i) ≤ (1 + σ) * Real.exp (c₂ i))
    (h21 : ∀ i, Real.exp (c₂ i) ≤ (1 + σ) * Real.exp (c₁ i)) :
    -pol α (edgeLen α u c₁ - edgeLen α u c₂) (edgeLen α u c₁ - edgeLen α u c₂) +
      N * pol α (edgeLen α u c) (edgeLen α u c₁ - edgeLen α u c₂) ^ 2 ≤ (8 + 16 * N) * σ := by
  rcases le_total 1 σ with h1 | h1
  · exact (form_sub_le H₀ H₁ H₂ B₀ B₁ B₂ hN).trans (le_mul_of_one_le_right (by positivity) h1)
  have s1 := fun i => supp_le_mul H₁ H₂ hσ h12 (u i)
  have s2 := fun i => supp_le_mul H₂ H₁ hσ h21 (u i)
  have t1 := fun i => H₁.isBody.supp_le (θ := u i) (a := 1) fun x hx => (proj_le_norm _ x).trans (B₁ x hx)
  have t2 := fun i => H₂.isBody.supp_le (θ := u i) (a := 1) fun x hx => (proj_le_norm _ x).trans (B₂ x hx)
  have a : |pol α (edgeLen α u c) (edgeLen α u c₁ - edgeLen α u c₂)| ≤ 4 * σ := by
    rw [pol_sub_right, pol_eq_supp H₁, pol_eq_supp H₂, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ i, edgeLen α u c i * σ := Finset.sum_le_sum fun i _ => by
          rw [← mul_sub, abs_mul, abs_of_nonneg (edgeLen_nonneg i)]
          refine mul_le_mul_of_nonneg_left (abs_le.2 ⟨?_, ?_⟩) (edgeLen_nonneg i) <;> nlinarith [s1 i, s2 i, t1 i, t2 i]
      _ ≤ _ := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (sum_len_bound H₀ B₀).2 hσ
  have b : pol α (edgeLen α u c) (edgeLen α u c₁ - edgeLen α u c₂) ^ 2 ≤ 16 * σ := by
    rw [← sq_abs]
    calc _ ≤ (4 * σ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) a 2
      _ ≤ _ := by nlinarith
  have m1 : pol α (edgeLen α u c₁) (edgeLen α u c₂) ≤ (1 + σ) * pol α (edgeLen α u c₁) (edgeLen α u c₁) := by
    rw [pol_eq_supp H₁, pol_eq_supp H₂, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by
      calc _ ≤ edgeLen α u c₁ i * ((1 + σ) * supp (wulff u c₁) (u i)) := mul_le_mul_of_nonneg_left (s2 i) (edgeLen_nonneg i)
        _ = _ := by ring
  have m2 : pol α (edgeLen α u c₂) (edgeLen α u c₁) ≤ (1 + σ) * pol α (edgeLen α u c₂) (edgeLen α u c₂) := by
    rw [pol_eq_supp H₁, pol_eq_supp H₂, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by
      calc _ ≤ edgeLen α u c₂ i * ((1 + σ) * supp (wulff u c₂) (u i)) := mul_le_mul_of_nonneg_left (s1 i) (edgeLen_nonneg i)
        _ = _ := by ring
  have h4 := pol_len_mem H₁ H₁ B₁ B₁
  have h5 := pol_len_mem H₂ H₂ B₂ B₂
  rw [pol_symm] at m2
  rw [neg_pol_sub]
  nlinarith

end Two

namespace NetData

variable [DecidableEq ι] (D : NetData α u c z k)

include D

/-- **The Cauchy–Schwarz inequality for the energy of the area.** -/
lemma sum_sq_le (hBM : ∀ q ∈ Icc (1 : ℝ) 3, LogBrunnMinkowski q) (x : ι → ℝ) :
    (∑ i, x i * (Real.exp (c i) * z i)) ^ 2 ≤
      (-pol α x x + netConst k * pol α (edgeLen α u c) x ^ 2) * (4 * (4 + curv areaFun u c z)) := by
  have N0 := D.netConst_pos
  set L := edgeLen α u c with hL
  set N := netConst k with hN
  have pos : ∀ x : ι → ℝ, 0 ≤ -pol α x x + N * pol α L x ^ 2 := fun x => by
    have h := D.area_ge hBM x
    have : 0 ≤ ∑ i, edgeLen α u c i * wid α x (α i) ^ 2 / Real.exp (c i) := Finset.sum_nonneg fun i _ =>
      div_nonneg (mul_nonneg (edgeLen_nonneg i) (sq_nonneg _)) (Real.exp_pos _).le
    linarith
  have cs : ∀ m : ι → ℝ, (-pol α x m + N * (pol α L x * pol α L m)) ^ 2 ≤
      (-pol α x x + N * pol α L x ^ 2) * (-pol α m m + N * pol α L m ^ 2) := fun m => by
    have h : ∀ s : ℝ, 0 ≤ (-pol α m m + N * pol α L m ^ 2) * (s * s) + (2 * (-pol α x m + N * (pol α L x * pol α L m))) * s +
        (-pol α x x + N * pol α L x ^ 2) := fun s => by
      refine (pos (x + s • m)).trans (le_of_eq ?_)
      rw [pol_add_right, pol_symm (x := x + s • m) (y := x), pol_symm (x := x + s • m) (y := s • m), pol_add_right, pol_add_right,
        pol_add_right, pol_smul_right, pol_smul_right, pol_smul_right, pol_smul_left, pol_smul_left, pol_symm (x := m) (y := x)]
      ring
    have := discrim_le_zero h
    rw [discrim] at this
    linarith
  -- the limit
  have T := D.poly.tendsto_lenForm D.ang z
  have B := D.poly.tendsto_pol_dlen D.ang z L
  have B' := D.poly.tendsto_pol_dlen D.ang z x
  have e0 : ∑ i, L i * (Real.exp (c i) * z i) = 0 := by
    calc _ = ∑ i, (volume (wulff u c)).toReal * (weight areaFun u c i * z i) :=
          Finset.sum_congr rfl fun i _ => by rw [← mul_assoc, ← mul_assoc, D.poly.edgeLen_mul_exp D.ang i]
      _ = 0 := by rw [← Finset.mul_sum, D.mean, mul_zero]
  rw [e0] at B
  rw [D.mean, zero_pow two_ne_zero, mul_zero, sub_zero] at T
  have S : Tendsto (fun t => ∑ i, edgeLen α u c i * (Real.exp (c i) * dvel z t i ^ 2)) (𝓝[≠] 0)
      (𝓝 (∑ i, edgeLen α u c i * (Real.exp (c i) * z i ^ 2))) :=
    tendsto_finsetSum _ fun i _ => (((tendsto_dvel z i).pow 2).const_mul _).const_mul _
  have M : Tendsto (fun t => -pol α (dlen α u c z t) (dlen α u c z t)) (𝓝[≠] 0)
      (𝓝 ((volume (wulff u c)).toReal * curv areaFun u c z + ∑ i, edgeLen α u c i * (Real.exp (c i) * z i ^ 2))) := by
    refine (T.add S).congr fun t => ?_
    simp only [lenForm]; ring
  have R := le_of_tendsto_of_tendsto' ((B'.neg.add ((B.const_mul (pol α L x)).const_mul N)).pow 2)
    ((M.add ((B.pow 2).const_mul N)).const_mul (-pol α x x + N * pol α L x ^ 2)) fun t => cs (dlen α u c z t)
  rw [mul_zero, mul_zero, add_zero, neg_sq, zero_pow two_ne_zero, mul_zero, add_zero] at R
  refine R.trans (mul_le_mul_of_nonneg_left ?_ (pos x))
  have V4 := D.volume_le
  have V0 : 0 ≤ (volume (wulff u c)).toReal := ENNReal.toReal_nonneg
  have E0 : 0 ≤ curv areaFun u c z := (logFunctional_logChord (ExpLaw.single expOne) hBM).curv_nonneg D.poly z
  have : ∑ i, edgeLen α u c i * (Real.exp (c i) * z i ^ 2) ≤ (volume (wulff u c)).toReal * 4 := by
    rw [D.net.volume_eq_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le) (edgeLen_nonneg i)
    have := abs_le.1 (D.vel i); nlinarith
  nlinarith

end NetData

end InverseConstants
