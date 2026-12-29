/-
Copyright (c) 2026 YK-math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: YK-math
-/
module


public import InverseConstants.ThreeNormal

/-!
# The neighbours of an edge

A polygon is a zonotope, and the signs of its edges describe its points. When a set of edges containing the edge `i` is short, the
nearest edges on both sides of `i` outside this set are close to the edge `i`.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal Pointwise

namespace InverseConstants

variable {ι : Type} [Fintype ι] {u : ι → Dir} {α c z x τ τ' : ι → ℝ} {k ε φ θ : ℝ} {i : ι}

/-- The point with prescribed signs of the edges. -/
noncomputable def zpt (α x τ : ι → ℝ) : Plane := (2⁻¹ : ℝ) • ∑ i, (x i * τ i) • along (α i)

lemma inner_zpt (φ : ℝ) : inner ℝ (unitVec φ) (zpt α x τ) = 2⁻¹ * ∑ i, x i * (-τ i * Real.sin (α i - φ)) := by
  rw [zpt, inner_smul_right, inner_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_smul_right, inner_unitVec_along, ← neg_sub φ (α i), Real.sin_neg]; ring

lemma IsNet.zpt_mem (H : IsNet α u c) (hτ : ∀ i, |τ i| ≤ 1) : zpt α (edgeLen α u c) τ ∈ wulff u c := by
  refine H.isBody.mem_of_forall fun φ => ?_
  induction φ using QuotientAddGroup.induction_on with
  | H φ =>
  rw [proj_coe_eq, inner_zpt, ← H.wid_eq, wid, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)) (by norm_num)
  rw [abs_mul, abs_of_nonneg (edgeLen_nonneg i), abs_mul, abs_neg]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg _) (hτ i)) (edgeLen_nonneg i)

lemma norm_zpt_sub (hx : ∀ i, 0 ≤ x i) : ‖zpt α x τ - zpt α x τ'‖ ≤ 2⁻¹ * ∑ i, x i * |τ i - τ' i| := by
  have e : zpt α x τ - zpt α x τ' = (2⁻¹ : ℝ) • ∑ i, (x i * (τ i - τ' i)) • along (α i) := by
    rw [zpt, zpt, ← smul_sub, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun i _ => ?_
    rw [← sub_smul]; congr 1; ring
  rw [e, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)) (by norm_num)
  rw [norm_smul, norm_along, mul_one, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hx i)]

lemma ctc_eq_zpt (θ : ℝ) : ctc α x θ = zpt α x fun i => -sg (Real.sin (α i - θ)) := rfl

/-- The point of support in a second direction is close when the edges between the two directions are short. -/
lemma IsNet.exists_near (H : IsNet α u c) (s : Finset ι) (φ θ : ℝ)
    (hs : ∀ j ∉ s, sg (Real.sin (α j - θ)) * Real.sin (α j - φ) = |Real.sin (α j - φ)|) :
    ∃ Y ∈ wulff u c, inner ℝ (unitVec φ) Y = supp (wulff u c) φ ∧ ‖Y - ctc α (edgeLen α u c) θ‖ ≤ ∑ j ∈ s, edgeLen α u c j := by
  classical
  set τ : ι → ℝ := fun j => if j ∈ s then -sg (Real.sin (α j - φ)) else -sg (Real.sin (α j - θ)) with hτ
  have t1 : ∀ j, |τ j| = 1 := fun j => by simp only [hτ]; split_ifs <;> rw [abs_neg, abs_sg]
  refine ⟨zpt α (edgeLen α u c) τ, H.zpt_mem fun j => (t1 j).le, ?_, ?_⟩
  · rw [inner_zpt, ← H.wid_eq, wid]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    simp only [hτ]
    split_ifs with h
    · rw [neg_neg, sg_mul_self]
    · rw [neg_neg, hs j h]
  · rw [ctc_eq_zpt]
    refine (norm_zpt_sub fun j => edgeLen_nonneg j).trans ?_
    rw [Finset.mul_sum, ← Finset.sum_subset (Finset.subset_univ s) fun j _ hj => by simp [hτ, hj]]
    refine Finset.sum_le_sum fun j _ => ?_
    have h1 : |τ j - -sg (Real.sin (α j - θ))| ≤ 2 := by
      refine (abs_sub _ _).trans ?_
      rw [t1, abs_neg, abs_sg]; norm_num
    have := mul_le_mul_of_nonneg_left h1 (edgeLen_nonneg (α := α) (u := u) (c := c) j)
    linarith

omit [Fintype ι] in
/-- The angle back from the normal `i` to the normal `j`. -/
lemma exists_back (hu : Function.Injective u) (hα : ∀ k, (α k : Dir) = u k) (i j : ι) : ∃ τ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ 0 ≤ τ ∧ τ < Real.pi ∧
    (j ≠ i → 0 < τ) ∧ (∀ φ, Real.sin (α j - φ) = σ * Real.sin (α i - τ - φ)) ∧ ((α i - τ : ℝ) : Dir) = u j := by
  have hp := Real.pi_pos
  set n := ⌊(α i - α j) / Real.pi⌋ with hn
  have n1 := Int.floor_le ((α i - α j) / Real.pi)
  have n2 := Int.lt_floor_add_one ((α i - α j) / Real.pi)
  rw [← hn, le_div_iff₀ hp] at n1
  rw [← hn, div_lt_iff₀ hp] at n2
  refine ⟨α i - α j - n * Real.pi, (-1) ^ n, ?_, by linarith, by linarith, fun h => ?_, fun φ => ?_, ?_⟩
  · rcases Int.even_or_odd n with h | h
    · exact Or.inl h.neg_one_zpow
    · exact Or.inr h.neg_one_zpow
  · refine lt_of_le_of_ne (by linarith) fun h0 => sin_sub_ne hu hα h.symm ?_
    rw [show α i - α j = n * Real.pi by linarith, Real.sin_int_mul_pi]
  · rw [← Real.sin_sub_int_mul_pi]; congr 1; ring
  · rw [← hα, ← sub_eq_zero, ← AddCircle.coe_sub]
    exact (AddCircle.coe_eq_zero_iff Real.pi).2 ⟨n, by rw [zsmul_eq_mul]; ring⟩

lemma sg_mul_eq_abs {σ s t : ℝ} (hσ : σ = 1 ∨ σ = -1) (hs : 0 < s) (ht : 0 ≤ t) : sg (-(σ * s)) * -(σ * t) = |-(σ * t)| := by
  rcases hσ with rfl | rfl
  · rw [sg, ite_eq_right (by linarith), one_mul, abs_neg, abs_of_nonneg ht]; ring
  · rw [sg, ite_eq_left (by linarith), show -(-1 * t) = t by ring, abs_of_nonneg ht, one_mul]

variable [DecidableEq ι]

namespace NetData

variable (D : NetData α u c z k)

include D

lemma sum_len_le : ∑ i, edgeLen α u c i ≤ Real.pi := by
  have hp := Real.pi_pos
  rw [← integral_wid (α := α)]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := Real.pi) (f := wid α (edgeLen α u c)) (C := 1)
    fun θ _ => by rw [D.net.wid_eq, Real.norm_of_nonneg (D.poly.isBody.supp_pos _).le]; exact D.supp_le _
  rw [sub_zero, abs_of_pos hp, one_mul] at this
  exact (le_abs_self _).trans this

lemma two_mul_le_sum_len : 2 * k ≤ ∑ i, edgeLen α u c i := by
  have h := D.net.wid_eq 0
  have h1 := D.le_supp ((0 : ℝ) : Dir)
  rw [← h, wid] at h1
  have : ∑ i, edgeLen α u c i * |Real.sin (α i - 0)| ≤ ∑ i, edgeLen α u c i :=
    Finset.sum_le_sum fun i _ => mul_le_of_le_one_right (edgeLen_nonneg i) (Real.abs_sin_le_one _)
  linarith

/-- **The neighbours of an edge** outside a set of short edges. -/
theorem exists_neighbours (s : Finset ι) (hi : i ∈ s) (hs : ∑ j ∈ s, edgeLen α u c j ≤ ε) (hε : 2 * ε ≤ k) :
    ∃ X ∈ wulff u c, inner ℝ (unitVec (α i)) X = Real.exp (c i) ∧ ∃ A ∉ s, ∃ B ∉ s, ∃ YA ∈ wulff u c, ∃ YB ∈ wulff u c,
      proj (u A) YA = Real.exp (c A) ∧ proj (u B) YB = Real.exp (c B) ∧ ‖YA - X‖ ≤ ε ∧ ‖YB - X‖ ≤ ε ∧ ∃ a b S : ℝ, 0 ≤ a ∧ 0 ≤ b ∧
        a + b ≤ 2 / k ∧ |Real.sin (α i - α A)| = b * S ∧ |Real.sin (α i - α B)| = a * S ∧ |Real.sin (α A - α B)| = S ∧
        Real.exp (c i) ≤ a * Real.exp (c A) + b * Real.exp (c B) ∧
        a * Real.exp (c A) + b * Real.exp (c B) ≤ Real.exp (c i) + (a + b) * ε := by
  have hk := D.k_pos
  have H := D.net
  have hB := D.poly.isBody
  have hp := Real.pi_pos
  -- the angles
  choose τ σ hσ t0 t1 t2 t3 t4 using exists_back H.inj D.ang i
  have tpos : ∀ j ∉ s, 0 < τ j := fun j hj => t2 j (by rintro rfl; exact hj hi)
  have ne : (Finset.univ \ s).Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    intro h
    have : ∑ j, edgeLen α u c j ≤ ∑ j ∈ s, edgeLen α u c j :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.sdiff_eq_empty_iff_subset.1 h) fun j _ _ => edgeLen_nonneg j
    linarith [D.two_mul_le_sum_len]
  obtain ⟨A, hA, hAm⟩ := Finset.exists_min_image _ τ ne
  obtain ⟨B, hB', hBm⟩ := Finset.exists_max_image _ τ ne
  have hAs : A ∉ s := by simpa using hA
  have hBs : B ∉ s := by simpa using hB'
  replace hAm : ∀ j ∉ s, τ A ≤ τ j := fun j hj => hAm j (by simpa using hj)
  replace hBm : ∀ j ∉ s, τ j ≤ τ B := fun j hj => hBm j (by simpa using hj)
  set X := ctc α (edgeLen α u c) (α i) with hX
  have iX : inner ℝ (unitVec (α i)) X = Real.exp (c i) := by rw [hX, inner_ctc_self, H.wid_ang, ← D.exp_eq]
  have si : ∀ j, Real.sin (α j - α i) = -(σ j * Real.sin (τ j)) := fun j => by
    rw [t3, show α i - τ j - α i = -τ j by ring, Real.sin_neg]; ring
  have spos : ∀ j ∉ s, 0 < Real.sin (τ j) := fun j hj => Real.sin_pos_of_pos_of_lt_pi (tpos j hj) (t1 j)
  obtain ⟨YA, mA, eA, dA⟩ := H.exists_near s (α i - τ A) (α i) fun j hj => by
    rw [si, t3, show α i - τ j - (α i - τ A) = -(τ j - τ A) by ring, Real.sin_neg, mul_neg]
    exact sg_mul_eq_abs (hσ j) (spos j hj) (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hAm j hj]) (by linarith [t0 A, t1 j]))
  obtain ⟨YB, mB, eB, dB⟩ := H.exists_near s (α i + Real.pi - τ B) (α i) fun j hj => by
    rw [si, t3, show α i - τ j - (α i + Real.pi - τ B) = τ B - τ j - Real.pi by ring, Real.sin_sub_pi, mul_neg]
    exact sg_mul_eq_abs (hσ j) (spos j hj) (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hBm j hj]) (by linarith [t0 j, t1 B]))
  have uB : ((α i + Real.pi - τ B : ℝ) : Dir) = u B := by
    rw [← t4 B, show α i + Real.pi - τ B = α i - τ B + Real.pi by ring, AddCircle.coe_add_period]
  rw [t4, ← D.exp_eq] at eA
  rw [uB, ← D.exp_eq] at eB
  replace dA := dA.trans hs
  replace dB := dB.trans hs
  have near : ∀ {φ : ℝ} {Y : Plane}, ‖Y - X‖ ≤ ε → inner ℝ (unitVec φ) Y - ε ≤ inner ℝ (unitVec φ) X := fun {φ Y} h => by
    have := (abs_le.1 (abs_real_inner_le_norm (unitVec φ) (Y - X))).2
    rw [norm_unitVec, one_mul, inner_sub_right] at this
    linarith
  have iA := near (φ := α i - τ A) dA
  have iB := near (φ := α i + Real.pi - τ B) dB
  rw [eA] at iA
  rw [eB] at iB
  have mX : X ∈ wulff u c := H.ctc_mem _
  have iA' : inner ℝ (unitVec (α i - τ A)) X ≤ Real.exp (c A) := by
    have := hB.proj_le_supp mX (u A)
    rw [← D.exp_eq, ← t4 A, proj_coe_eq] at this
    exact (le_abs_self _).trans this
  have iB' : inner ℝ (unitVec (α i + Real.pi - τ B)) X ≤ Real.exp (c B) := by
    have := hB.proj_le_supp mX (u B)
    rw [← D.exp_eq, ← uB, proj_coe_eq] at this
    exact (le_abs_self _).trans this
  have hτ : τ A < τ B := by
    refine lt_of_le_of_ne (hAm B hBs) fun h0 => ?_
    have : unitVec (α i + Real.pi - τ B) = -unitVec (α i - τ A) := by
      rw [← h0, show α i + Real.pi - τ A = α i - τ A + Real.pi by ring]
      ext l; fin_cases l <;> simp [unitVec]
    rw [this, inner_neg_left] at iB
    linarith [D.le_exp A, D.le_exp B]
  have Sp : 0 < Real.sin (τ B - τ A) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [t0 A, t1 B])
  have vec : Real.sin (τ B - τ A) * inner ℝ (unitVec (α i)) X =
      Real.sin (τ B) * inner ℝ (unitVec (α i - τ A)) X + Real.sin (τ A) * inner ℝ (unitVec (α i + Real.pi - τ B)) X := by
    rw [← real_inner_smul_left, ← real_inner_smul_left, ← real_inner_smul_left, ← inner_add_left]
    congr 1
    ext l; fin_cases l
    · simp only [unitVec, Fin.zero_eta, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, PiLp.toLp_apply, Matrix.cons_val_zero]
      rw [show α i + Real.pi - τ B = α i - τ B + Real.pi by ring, Real.cos_add_pi, Real.cos_sub, Real.cos_sub, Real.sin_sub]; ring
    · simp only [unitVec, Fin.mk_one, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, PiLp.toLp_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [show α i + Real.pi - τ B = α i - τ B + Real.pi by ring, Real.sin_add_pi, Real.sin_sub, Real.sin_sub, Real.sin_sub]; ring
  have pA := spos A hAs
  have pB := spos B hBs
  set S := Real.sin (τ B - τ A) with hS
  have ab : ∀ j, |σ j| = 1 := fun j => by rcases hσ j with h | h <;> rw [h] <;> simp
  rw [iX] at vec
  have vec' : Real.exp (c i) = Real.sin (τ B) / S * inner ℝ (unitVec (α i - τ A)) X + Real.sin (τ A) / S * inner ℝ (unitVec (α i + Real.pi - τ B)) X := by
    field_simp; linarith
  have a0 : 0 ≤ Real.sin (τ B) / S := by positivity
  have b0 : 0 ≤ Real.sin (τ A) / S := by positivity
  have g1 := mul_le_mul_of_nonneg_left iA a0
  have g2 := mul_le_mul_of_nonneg_left iB b0
  have g3 := mul_le_mul_of_nonneg_left iA' a0
  have g4 := mul_le_mul_of_nonneg_left iB' b0
  refine ⟨X, mX, iX, A, hAs, B, hBs, YA, mA, YB, mB, ?_, ?_, dA, dB, Real.sin (τ B) / S, Real.sin (τ A) / S, S, a0, b0, ?_, ?_, ?_, ?_, by linarith, by linarith⟩
  · rw [← t4 A, proj_coe_eq, eA, abs_of_pos (Real.exp_pos _)]
  · rw [← uB, proj_coe_eq, eB, abs_of_pos (Real.exp_pos _)]
  · rw [le_div_iff₀ hk]
    have h1 := mul_le_mul_of_nonneg_left (show k / 2 ≤ Real.exp (c A) - ε by linarith [D.le_exp A]) a0
    have h2 := mul_le_mul_of_nonneg_left (show k / 2 ≤ Real.exp (c B) - ε by linarith [D.le_exp B]) b0
    have := D.exp_le i
    linarith
  · rw [abs_sin_sub_comm, si, abs_neg, abs_mul, ab, one_mul, abs_of_pos pA]; field_simp
  · rw [abs_sin_sub_comm, si, abs_neg, abs_mul, ab, one_mul, abs_of_pos pB]; field_simp
  · rw [t3, abs_mul, ab, one_mul, abs_sin_sub_comm, t3, abs_mul, ab, one_mul, show α i - τ B - (α i - τ A) = -(τ B - τ A) by ring, Real.sin_neg, abs_neg,
      abs_of_pos Sp]

end NetData

end InverseConstants
