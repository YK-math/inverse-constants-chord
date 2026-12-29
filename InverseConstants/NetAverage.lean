/-
Copyright (c) 2026 YK-math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: YK-math
-/
module

public import InverseConstants.WidEnergy

/-!
# Averaging finitely many cut velocities

The length velocities of finitely many cuts are compared with the uncut velocity. If in each direction at least one of the errors has zero
derivative, the average of the cut defects controls a positive multiple of the uncut defect.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal Pointwise

namespace InverseConstants

variable {ι : Type} [Fintype ι] {M : ℕ} {α ℓ h y m : ι → ℝ} {ℓ' m' : Fin M → ι → ℝ} {δ R C₁ c₁ k : ℝ}

lemma wid_sum (f : Fin M → ι → ℝ) (θ : ℝ) : wid α (∑ j, f j) θ = ∑ j, wid α (f j) θ := by
  unfold wid
  simp only [Finset.sum_apply, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.mul_sum]

lemma pol_sum_right (x : ι → ℝ) (f : Fin M → ι → ℝ) : pol α x (∑ j, f j) = ∑ j, pol α x (f j) := by
  unfold pol
  simp only [wid_sum, Finset.mul_sum]
  exact Finset.sum_comm

/-- The mean of finitely many vectors. -/
noncomputable def avgVec (f : Fin M → ι → ℝ) : ι → ℝ := (M : ℝ)⁻¹ • ∑ j, f j

omit [Fintype ι] in
lemma smul_mean (hM : 0 < M) (f : Fin M → ι → ℝ) : (M : ℝ) • avgVec f = ∑ j, f j := by
  rw [avgVec, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]

lemma sum_pol_self (hM : 0 < M) (f : Fin M → ι → ℝ) :
    ∑ j, pol α (f j) (f j) = M * pol α (avgVec f) (avgVec f) + ∑ j, pol α (f j - avgVec f) (f j - avgVec f) := by
  have e : ∀ j, pol α (f j - avgVec f) (f j - avgVec f) = pol α (f j) (f j) - 2 * pol α (avgVec f) (f j) + pol α (avgVec f) (avgVec f) := fun j => by
    rw [pol_sub_right, pol_symm (x := f j - avgVec f), pol_symm (x := f j - avgVec f), pol_sub_right, pol_sub_right, pol_symm (x := f j) (y := avgVec f)]
    ring
  simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [← pol_sum_right, ← smul_mean hM, pol_smul_right]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

lemma sum_sq_sub_mean_le (g : Fin M → ℝ) (r : ℝ) (hM : 0 < M) :
    ∑ j, (g j - (M : ℝ)⁻¹ * ∑ i, g i) ^ 2 ≤ ∑ j, (g j - r) ^ 2 := by
  have M0 : (0 : ℝ) < M := by exact_mod_cast hM
  have e : ∀ t : ℝ, ∑ j, (g j - t) ^ 2 = ∑ j, g j ^ 2 - 2 * t * ∑ j, g j + M * t ^ 2 := fun t => by
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Finset.mul_sum]
    congr 2; exact Finset.sum_congr rfl fun j _ => by ring
  rw [e, e]
  set G := ∑ j, g j
  have : M * (r - (M : ℝ)⁻¹ * G) ^ 2 = (-2 * r * G + M * r ^ 2) - (-2 * ((M : ℝ)⁻¹ * G) * G + M * ((M : ℝ)⁻¹ * G) ^ 2) := by field_simp; ring
  nlinarith [mul_nonneg M0.le (sq_nonneg (r - (M : ℝ)⁻¹ * G))]

lemma wid_mean (f : Fin M → ι → ℝ) (θ : ℝ) : wid α (avgVec f) θ = (M : ℝ)⁻¹ * ∑ j, wid α (f j) θ := by
  rw [avgVec, wid_smul, wid_sum]

lemma pol_mean (x : ι → ℝ) (f : Fin M → ι → ℝ) : pol α x (avgVec f) = (M : ℝ)⁻¹ * ∑ j, pol α x (f j) := by
  rw [avgVec, pol_smul_right, pol_sum_right]

/-- The data of finitely many cuts at a fixed small step. -/
structure CutFamily (α ℓ h y m : ι → ℝ) (ℓ' m' : Fin M → ι → ℝ) (δ R C₁ c₁ k : ℝ) : Prop where
  M_pos : 0 < M
  k_pos : 0 < k
  c_pos : 0 < c₁
  C_nonneg : 0 ≤ C₁
  R_nonneg : 0 ≤ R
  δ_nonneg : 0 ≤ δ
  le_h : ∀ i, k ≤ h i
  len_nonneg : ∀ j i, 0 ≤ ℓ' j i
  len_le : ∀ j i, ℓ' j i ≤ ℓ i
  sum_len : ∀ j, ∑ i, (ℓ i - ℓ' j i) ≤ δ
  wid_m : ∀ i, wid α m (α i) = h i * y i
  orth : ∀ j i, m' j i = 0 ∨ wid α (m - m' j) (α i) = 0
  active : ∀ j i, 0 < ℓ' j i → wid α (m - m' j) (α i) = 0
  bound : ∀ j i, |wid α (m' j) (α i)| ≤ R
  bound' : ∀ i, |wid α m (α i)| ≤ R
  cover : ∀ᵐ θ : ℝ, ∃ j, wid1 α (m - m' j) θ = 0
  area : ∀ x : ι → ℝ, -(C₁ * pol α ℓ x ^ 2) ≤ -pol α x x - ∑ i, ℓ i * wid α x (α i) ^ 2 / h i
  energy : ∀ x : ι → ℝ, c₁ * (∫ θ in (0 : ℝ)..Real.pi, wid1 α x θ ^ 2) - C₁ * pol α ℓ x ^ 2 ≤ -pol α x x

namespace CutFamily

variable (H : CutFamily α ℓ h y m ℓ' m' δ R C₁ c₁ k)
include H

lemma h_pos (i : ι) : 0 < h i := H.k_pos.trans_le (H.le_h i)

lemma sub_nonneg (j : Fin M) (i : ι) : 0 ≤ ℓ i - ℓ' j i := _root_.sub_nonneg.2 (H.len_le j i)

lemma len0 (i : ι) : 0 ≤ ℓ i := (H.len_nonneg ⟨0, H.M_pos⟩ i).trans (H.len_le _ i)

/-- The first comparison. -/
lemma first (j : Fin M) : (-pol α m m - ∑ i, ℓ i * (h i * y i ^ 2)) - (∫ θ in (0 : ℝ)..Real.pi, wid1 α (m - m' j) θ ^ 2) ≤
    -pol α (m' j) (m' j) - ∑ i, ℓ' j i * (h i * y i ^ 2) := by
  have o : pol α (m' j) (m - m' j) = 0 := Finset.sum_eq_zero fun i _ => by rcases H.orth j i with a | a <;> rw [a] <;> simp
  have a := neg_pol_le_energy (α := α) (x := m - m' j)
  have b : pol α (m - m' j) (m - m' j) = pol α m m - pol α (m' j) (m' j) := by
    have e : m = m' j + (1 : ℝ) • (m - m' j) := by rw [one_smul]; abel
    have := pol_self_add_smul (α := α) (x := m' j) (y := m - m' j) 1
    rw [← e, o] at this; linarith
  have c : ∑ i, ℓ' j i * (h i * y i ^ 2) ≤ ∑ i, ℓ i * (h i * y i ^ 2) := Finset.sum_le_sum fun i _ => by
    have := H.h_pos i
    exact mul_le_mul_of_nonneg_right (H.len_le j i) (by positivity)
  linarith

/-- The second comparison. -/
lemma second (j : Fin M) : -pol α (m' j) (m' j) - ∑ i, ℓ i * wid α (m' j) (α i) ^ 2 / h i ≤
    -pol α (m' j) (m' j) - ∑ i, ℓ' j i * (h i * y i ^ 2) := by
  have c : ∑ i, ℓ' j i * (h i * y i ^ 2) ≤ ∑ i, ℓ i * wid α (m' j) (α i) ^ 2 / h i := Finset.sum_le_sum fun i _ => by
    have hi := H.h_pos i
    rcases (H.len_nonneg j i).eq_or_lt with a | a
    · rw [← a, zero_mul]; have := H.len0 i; positivity
    · have e := H.active j i a
      rw [wid_sub, H.wid_m] at e
      have e' : wid α (m' j) (α i) = h i * y i := by linarith
      rw [e', show ℓ i * (h i * y i) ^ 2 / h i = ℓ i * (h i * y i ^ 2) by field_simp]
      exact mul_le_mul_of_nonneg_right (H.len_le j i) (by positivity)
  linarith

lemma abs_pol_sub_le (j : Fin M) : |pol α ℓ (m' j) - pol α ℓ m| ≤ 2 * R * δ := by
  have e : pol α ℓ (m' j) - pol α ℓ m = ∑ i, (ℓ i - ℓ' j i) * (wid α (m' j) (α i) - wid α m (α i)) := by
    rw [pol, pol, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases (H.len_nonneg j i).eq_or_lt with a | a
    · rw [← a]; ring
    · have e := H.active j i a
      rw [wid_sub] at e
      rw [show wid α (m' j) (α i) = wid α m (α i) by linarith]; ring
  rw [e]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ i, (ℓ i - ℓ' j i) * (2 * R) := Finset.sum_le_sum fun i _ => by
        rw [abs_mul, abs_of_nonneg (H.sub_nonneg j i)]
        refine mul_le_mul_of_nonneg_left ?_ (H.sub_nonneg j i)
        have := abs_sub (wid α (m' j) (α i)) (wid α m (α i)); have := H.bound j i; have := H.bound' i; linarith
    _ = (∑ i, (ℓ i - ℓ' j i)) * (2 * R) := by rw [Finset.sum_mul]
    _ ≤ δ * (2 * R) := mul_le_mul_of_nonneg_right (H.sum_len j) (by linarith [H.R_nonneg])
    _ = _ := by ring

lemma sq_error_le (j : Fin M) : ∑ i, ℓ i * (wid α (m' j) (α i) - wid α m (α i)) ^ 2 / h i ≤ 4 * R ^ 2 * δ / k := by
  have R0 := H.R_nonneg
  have k0 := H.k_pos
  calc _ ≤ ∑ i, (ℓ i - ℓ' j i) * (4 * R ^ 2 / k) := Finset.sum_le_sum fun i _ => by
        have hi := H.h_pos i
        rcases (H.len_nonneg j i).eq_or_lt with a | a
        · rw [← a, sub_zero, mul_div_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (H.len0 i)
          have b := abs_sub (wid α (m' j) (α i)) (wid α m (α i))
          have b1 := H.bound j i
          have b2 := H.bound' i
          have : (wid α (m' j) (α i) - wid α m (α i)) ^ 2 ≤ 4 * R ^ 2 := by
            rw [← sq_abs, show 4 * R ^ 2 = (2 * R) ^ 2 by ring]
            exact pow_le_pow_left₀ (abs_nonneg _) (by linarith) 2
          exact div_le_div₀ (by positivity) this k0 (H.le_h i)
        · have e := H.active j i a
          rw [wid_sub] at e
          rw [show wid α (m' j) (α i) - wid α m (α i) = 0 by linarith]
          have := H.sub_nonneg j i
          simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_div]
          positivity
    _ = (∑ i, (ℓ i - ℓ' j i)) * (4 * R ^ 2 / k) := by rw [Finset.sum_mul]
    _ ≤ δ * (4 * R ^ 2 / k) := mul_le_mul_of_nonneg_right (H.sum_len j) (by positivity)
    _ = _ := by ring

lemma cover_energy : ∑ j, (∫ θ in (0 : ℝ)..Real.pi, wid1 α (m - m' j) θ ^ 2) ≤
    2 * (1 + M) * ∑ j, ∫ θ in (0 : ℝ)..Real.pi, wid1 α (m' j - avgVec m') θ ^ 2 := by
  have ii : ∀ x : ι → ℝ, IntervalIntegrable (fun θ => wid1 α x θ ^ 2) volume 0 Real.pi := fun x => by
    simpa only [pow_two] using intervalIntegrable_wid1_mul (α := α) (x := x) (y := x)
  have is : ∀ f : Fin M → ι → ℝ, IntervalIntegrable (fun θ => ∑ j, wid1 α (f j) θ ^ 2) volume 0 Real.pi := fun f => by
    have h := IntervalIntegrable.sum Finset.univ fun j _ => ii (f j)
    convert h using 1
    ext θ; rw [Finset.sum_apply]
  rw [← intervalIntegral.integral_finsetSum fun j _ => ii _, ← intervalIntegral.integral_finsetSum fun j _ => ii _,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_ae Real.pi_pos.le (is fun j => m - m' j) ((is fun j => m' j - avgVec m').const_mul _) ?_
  filter_upwards [H.cover] with θ ⟨j₀, hj⟩
  rw [wid1_sub] at hj
  have a : ∀ j, wid1 α (m - m' j) θ ^ 2 ≤ 2 * wid1 α (m' j - avgVec m') θ ^ 2 + 2 * wid1 α (m' j₀ - avgVec m') θ ^ 2 := fun j => by
    rw [wid1_sub, wid1_sub, wid1_sub, show wid1 α m θ = wid1 α (m' j₀) θ by linarith]
    nlinarith [sq_nonneg ((wid1 α (m' j) θ - wid1 α (avgVec m') θ) + (wid1 α (m' j₀) θ - wid1 α (avgVec m') θ))]
  have b := Finset.single_le_sum (f := fun j => wid1 α (m' j - avgVec m') θ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ j₀)
  refine (Finset.sum_le_sum fun j _ => a j).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have M0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have := mul_le_mul_of_nonneg_left b (by positivity : (0 : ℝ) ≤ 2 * M)
  linarith

/-- **The averaged lower bound.** -/
theorem sum_ge : c₁ * (M * (-pol α m m - ∑ i, ℓ i * (h i * y i ^ 2))) -
      2 * (1 + M) * M * (C₁ * (2 * pol α ℓ m ^ 2 + 12 * R ^ 2 * δ ^ 2) + 4 * R ^ 2 * δ / k) ≤
    (c₁ + 2 * (1 + M)) * ∑ j, (-pol α (m' j) (m' j) - ∑ i, ℓ' j i * (h i * y i ^ 2)) := by
  have M0 : (0 : ℝ) < M := by exact_mod_cast H.M_pos
  set T := -pol α m m - ∑ i, ℓ i * (h i * y i ^ 2)
  set U := ∑ j, (-pol α (m' j) (m' j) - ∑ i, ℓ' j i * (h i * y i ^ 2)) with hU
  set D := ∑ j, (∫ θ in (0 : ℝ)..Real.pi, wid1 α (m - m' j) θ ^ 2) with hD
  set X := ∑ j, ∫ θ in (0 : ℝ)..Real.pi, wid1 α (m' j - avgVec m') θ ^ 2 with hX
  have f1 : M * T - D ≤ U := by
    have := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => H.first j
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    exact this
  have f2 : ∑ j, (-pol α (m' j) (m' j) - ∑ i, ℓ i * wid α (m' j) (α i) ^ 2 / h i) ≤ U :=
    Finset.sum_le_sum fun j _ => H.second j
  have s1 : ∑ j, ∑ i, ℓ i * wid α (m' j) (α i) ^ 2 / h i = M * ∑ i, ℓ i * wid α (avgVec m') (α i) ^ 2 / h i +
      ∑ j, ∑ i, ℓ i * wid α (m' j - avgVec m') (α i) ^ 2 / h i := by
    rw [Finset.sum_comm, Finset.sum_comm (f := fun j i => ℓ i * wid α (m' j - avgVec m') (α i) ^ 2 / h i), Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e : ∑ j, wid α (m' j) (α i) = M * wid α (avgVec m') (α i) := by rw [wid_mean]; field_simp
    simp only [wid_sub]
    have : ∑ j, ℓ i * (wid α (m' j) (α i) - wid α (avgVec m') (α i)) ^ 2 / h i =
        ℓ i / h i * (∑ j, wid α (m' j) (α i) ^ 2 - 2 * wid α (avgVec m') (α i) * ∑ j, wid α (m' j) (α i) + M * wid α (avgVec m') (α i) ^ 2) := by
      simp only [Finset.mul_sum, mul_add, mul_sub, ← Finset.sum_sub_distrib]
      rw [show ℓ i / h i * (↑M * wid α (avgVec m') (α i) ^ 2) = ∑ j : Fin M, ℓ i / h i * wid α (avgVec m') (α i) ^ 2 by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [this, e, show ∑ j, ℓ i * wid α (m' j) (α i) ^ 2 / h i = ℓ i / h i * ∑ j, wid α (m' j) (α i) ^ 2 by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring]
    ring
  have s2 : ∑ j, ∑ i, ℓ i * wid α (m' j - avgVec m') (α i) ^ 2 / h i ≤ M * (4 * R ^ 2 * δ / k) := by
    calc _ ≤ ∑ j, ∑ i, ℓ i * (wid α (m' j) (α i) - wid α m (α i)) ^ 2 / h i := by
          rw [Finset.sum_comm, Finset.sum_comm (f := fun j i => ℓ i * (wid α (m' j) (α i) - wid α m (α i)) ^ 2 / h i)]
          refine Finset.sum_le_sum fun i _ => ?_
          have := sum_sq_sub_mean_le (fun j => wid α (m' j) (α i)) (wid α m (α i)) H.M_pos
          simp only [wid_sub, wid_mean, mul_div_right_comm, ← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left this (div_nonneg (H.len0 i) (H.h_pos i).le)
      _ ≤ ∑ j : Fin M, 4 * R ^ 2 * δ / k := Finset.sum_le_sum fun j _ => H.sq_error_le j
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have p : ∀ j, (pol α ℓ (m' j) - pol α ℓ m) ^ 2 ≤ 4 * R ^ 2 * δ ^ 2 := fun j => by
    rw [← sq_abs, show 4 * R ^ 2 * δ ^ 2 = (2 * R * δ) ^ 2 by ring]
    exact pow_le_pow_left₀ (abs_nonneg _) (H.abs_pol_sub_le j) 2
  have s3 : ∑ j, pol α ℓ (m' j - avgVec m') ^ 2 ≤ M * (4 * R ^ 2 * δ ^ 2) := by
    have := sum_sq_sub_mean_le (fun j => pol α ℓ (m' j)) (pol α ℓ m) H.M_pos
    simp only [pol_sub_right, pol_mean]
    refine this.trans ((Finset.sum_le_sum fun j _ => p j).trans ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have s4 : pol α ℓ (avgVec m') ^ 2 ≤ 2 * pol α ℓ m ^ 2 + 8 * R ^ 2 * δ ^ 2 := by
    have a : |pol α ℓ (avgVec m') - pol α ℓ m| ≤ 2 * R * δ := by
      have e : pol α ℓ (avgVec m') - pol α ℓ m = (M : ℝ)⁻¹ * ∑ j, (pol α ℓ (m' j) - pol α ℓ m) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, pol_mean]; field_simp
      rw [e, abs_mul, abs_of_pos (inv_pos.2 M0), inv_mul_le_iff₀ M0]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ => H.abs_pol_sub_le j).trans ?_)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have b : (pol α ℓ (avgVec m') - pol α ℓ m) ^ 2 ≤ 4 * R ^ 2 * δ ^ 2 := by
      rw [← sq_abs, show 4 * R ^ 2 * δ ^ 2 = (2 * R * δ) ^ 2 by ring]
      exact pow_le_pow_left₀ (abs_nonneg _) a 2
    nlinarith [sq_nonneg (pol α ℓ (avgVec m') - 2 * pol α ℓ m)]
  have g1 := H.area (avgVec m')
  have g2 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => H.energy (m' j - avgVec m')
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← hX, Finset.sum_neg_distrib] at g2
  have f3 : c₁ * X - M * (C₁ * (2 * pol α ℓ m ^ 2 + 12 * R ^ 2 * δ ^ 2) + 4 * R ^ 2 * δ / k) ≤ U := by
    refine le_trans ?_ f2
    rw [Finset.sum_sub_distrib, s1, Finset.sum_neg_distrib, sum_pol_self H.M_pos]
    have h1 := mul_le_mul_of_nonneg_left g1 M0.le
    have h3 := mul_le_mul_of_nonneg_left s3 H.C_nonneg
    have h4 := mul_le_mul_of_nonneg_left s4 (mul_nonneg M0.le H.C_nonneg)
    linarith
  have f4 : D ≤ 2 * (1 + M) * X := H.cover_energy
  have c0 := H.c_pos
  have h5 := mul_le_mul_of_nonneg_left f1 c0.le
  have h6 := mul_le_mul_of_nonneg_left f3 (by positivity : (0 : ℝ) ≤ 2 * (1 + M))
  have h7 := mul_le_mul_of_nonneg_left f4 c0.le
  linarith

end CutFamily

end InverseConstants
