module

public import Mathlib
public import InverseConstants.Defs

@[expose] public section

/-!
# Concentration on two normals

A symmetric positive semidefinite form is minimized over the vectors of half oscillation one. At a minimizer the gradient
is carried by two indices, one where the vector is largest and one where it is smallest. Repeated extreme values and the
value zero are allowed.
-/

open Matrix Finset

namespace InverseConstants

section Finite

variable {ι : Type*} [Fintype ι]

lemma le_halfOsc (z : ι → ℝ) (i j : ι) : (z i - z j) / 2 ≤ halfOsc z := by
  have h₁ := le_ciSup (Set.finite_range z).bddAbove i
  have h₂ := ciInf_le (Set.finite_range z).bddBelow j
  unfold halfOsc
  linarith

lemma exists_halfOsc_eq [Nonempty ι] (z : ι → ℝ) :
    ∃ i j, (∀ k, z k ≤ z i) ∧ (∀ k, z j ≤ z k) ∧ halfOsc z = (z i - z j) / 2 := by
  obtain ⟨i, hi⟩ := Finite.exists_max z
  obtain ⟨j, hj⟩ := Finite.exists_min z
  refine ⟨i, j, hi, hj, ?_⟩
  have h₁ : (⨆ k, z k) = z i := le_antisymm (ciSup_le hi) (le_ciSup (Set.finite_range z).bddAbove i)
  have h₂ : (⨅ k, z k) = z j := le_antisymm (ciInf_le (Set.finite_range z).bddBelow j) (le_ciInf hj)
  rw [halfOsc, h₁, h₂]

lemma halfOsc_nonneg [Nonempty ι] (z : ι → ℝ) : 0 ≤ halfOsc z := by
  simpa using le_halfOsc z (Classical.arbitrary ι) (Classical.arbitrary ι)

lemma halfOsc_smul [Nonempty ι] {r : ℝ} (hr : 0 ≤ r) (z : ι → ℝ) : halfOsc (r • z) = r * halfOsc z := by
  obtain ⟨i, j, hi, hj, h⟩ := exists_halfOsc_eq z
  obtain ⟨i', j', hi', hj', h'⟩ := exists_halfOsc_eq (r • z)
  have h₁ : (r • z) i' = r * z i := le_antisymm (by simpa using mul_le_mul_of_nonneg_left (hi i') hr) (hi' i)
  have h₂ : (r • z) j' = r * z j := le_antisymm (hj' j) (by simpa using mul_le_mul_of_nonneg_left (hj j') hr)
  rw [h, h', h₁, h₂]
  ring

lemma halfOsc_sub_const [Nonempty ι] (z : ι → ℝ) (a : ℝ) : halfOsc (fun i => z i - a) = halfOsc z := by
  obtain ⟨i, j, hi, hj, h⟩ := exists_halfOsc_eq z
  obtain ⟨i', j', hi', hj', h'⟩ := exists_halfOsc_eq (fun i => z i - a)
  have := hi' i; have := hi i'; have := hj' j; have := hj j'
  rw [h, h']
  linarith

variable [DecidableEq ι]

/-- A quadratic polynomial that is nonnegative on the line has no linear term. -/
lemma linear_eq_zero {b d : ℝ} (h : ∀ s : ℝ, 0 ≤ 2 * s * b + s ^ 2 * d) : b = 0 := by
  by_contra hb
  have hd : 0 ≤ d := by nlinarith [h 1, h (-1)]
  have h1 := h (-b / (d + 1))
  have hd' : 0 < d + 1 := by linarith
  have : 2 * (-b / (d + 1)) * b + (-b / (d + 1)) ^ 2 * d = -(b ^ 2 * (d + 2)) / (d + 1) ^ 2 := by
    field_simp; ring
  rw [this] at h1
  have hb2 : 0 < b ^ 2 := by positivity
  have : -(b ^ 2 * (d + 2)) / (d + 1) ^ 2 < 0 := div_neg_of_neg_of_pos (by nlinarith) (by positivity)
  linarith

/-- **Concentration on two normals.** Let `A` be positive semidefinite and let `z` minimize `z ⬝ A z` among the vectors
of half oscillation one. Then `A z = (m / 2) (e_i - e_j)`, where `m` is the minimum, for indices with `z i - z j = 2`, and
the sum of the absolute values of `A z` is `m`. -/
theorem twoNormals [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.PosSemidef) {z : ι → ℝ} (hz : halfOsc z = 1)
    (hmin : ∀ w, halfOsc w = 1 → z ⬝ᵥ A *ᵥ z ≤ w ⬝ᵥ A *ᵥ w) :
    ∃ i j, i ≠ j ∧ z i - z j = 2 ∧
      A *ᵥ z = ((z ⬝ᵥ A *ᵥ z) / 2) • (Pi.single i 1 - Pi.single j 1) ∧
      ∑ k, |(A *ᵥ z) k| = z ⬝ᵥ A *ᵥ z := by
  obtain ⟨i, j, -, -, h⟩ := exists_halfOsc_eq z
  have hij2 : z i - z j = 2 := by linarith
  have hij : i ≠ j := by rintro rfl; simp at hij2
  set m := z ⬝ᵥ A *ᵥ z with hm
  have psd : ∀ w : ι → ℝ, 0 ≤ w ⬝ᵥ A *ᵥ w := fun w => by simpa using hA.dotProduct_mulVec_nonneg w
  have hm0 : 0 ≤ m := psd z
  have sym : ∀ v w : ι → ℝ, v ⬝ᵥ A *ᵥ w = w ⬝ᵥ A *ᵥ v := fun v w => by
    have hT : Aᵀ = A := by simpa using hA.isHermitian.eq
    rw [dotProduct_mulVec, ← mulVec_transpose, hT, dotProduct_comm]
  -- `z` is minimal on the whole hyperplane
  have key : ∀ w : ι → ℝ, w i - w j = 2 → m ≤ w ⬝ᵥ A *ᵥ w := by
    intro w hw
    have h1 : 1 ≤ halfOsc w := by have := le_halfOsc w i j; linarith
    have hpos : 0 < halfOsc w := by linarith
    have h2 := hmin ((halfOsc w)⁻¹ • w) (by
      rw [halfOsc_smul (inv_nonneg.2 hpos.le)]; exact inv_mul_cancel₀ hpos.ne')
    rw [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul] at h2
    have h3 : (halfOsc w) ^ 2 * m ≤ w ⬝ᵥ A *ᵥ w := by
      calc (halfOsc w) ^ 2 * m
          ≤ (halfOsc w) ^ 2 * ((halfOsc w)⁻¹ * ((halfOsc w)⁻¹ * (w ⬝ᵥ A *ᵥ w))) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = w ⬝ᵥ A *ᵥ w := by field_simp
    have h4 : 1 ≤ (halfOsc w) ^ 2 := one_le_pow₀ h1
    have := mul_le_mul_of_nonneg_right h4 hm0
    linarith
  have stat : ∀ w : ι → ℝ, w i = w j → w ⬝ᵥ A *ᵥ z = 0 := by
    intro w hw
    refine linear_eq_zero (d := w ⬝ᵥ A *ᵥ w) fun s => ?_
    have h1 := key (z + s • w) (by simp [hw]; linarith)
    simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct,
      smul_eq_mul] at h1
    rw [sym z w, ← hm] at h1
    linarith
  have h0 : ∀ k, k ≠ i → k ≠ j → (A *ᵥ z) k = 0 := fun k hki hkj => by
    simpa using stat (Pi.single k 1) (by simp [hki.symm, hkj.symm])
  have h1 : (A *ᵥ z) i + (A *ᵥ z) j = 0 := by
    have h := stat (Pi.single i 1 + Pi.single j 1) (by simp [hij, hij.symm])
    rwa [add_dotProduct, single_one_dotProduct, single_one_dotProduct] at h
  have expand : ∀ f : ι → ℝ, (∀ k, k ≠ i → k ≠ j → f k = 0) → ∑ k, f k = f i + f j := fun f hf => by
    rw [← Finset.sum_pair hij]
    refine (Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_).symm
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    exact hf k hk.1 hk.2
  have h2 : m = 2 * (A *ᵥ z) i := by
    have : m = z i * (A *ᵥ z) i + z j * (A *ᵥ z) j :=
      expand (fun k => z k * (A *ᵥ z) k) fun k a b => by simp [h0 k a b]
    rw [this]; linear_combination (A *ᵥ z) i * hij2 + z j * h1
  refine ⟨i, j, hij, hij2, ?_, ?_⟩
  · funext k
    by_cases hki : k = i
    · subst hki; simp [hij]; linarith
    by_cases hkj : k = j
    · subst hkj; simp [hij.symm]; linarith
    simp [h0 k hki hkj, hki, hkj]
  · rw [expand (fun k => |(A *ᵥ z) k|) fun k a b => by simp [h0 k a b],
      show (A *ᵥ z) j = -(A *ᵥ z) i by linarith, abs_neg, abs_of_nonneg (by linarith)]
    linarith

/-- The minimum exists as soon as constant vectors are in the kernel and there are two indices. -/
theorem exists_minimizer [Nontrivial ι] {A : Matrix ι ι ℝ} (hsymm : A.IsSymm) (h1 : A *ᵥ (fun _ => 1) = 0) :
    ∃ z : ι → ℝ, halfOsc z = 1 ∧ ∀ w, halfOsc w = 1 → z ⬝ᵥ A *ᵥ z ≤ w ⬝ᵥ A *ᵥ w := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne ι
  -- vectors with minimum `0` and maximum `2`
  let S : Set (ι → ℝ) := Set.Icc 0 2 ∩ ⋃ i, ⋃ j, {z | z i - z j = 2}
  have hS : IsCompact S := by
    refine isCompact_Icc.inter_right ?_
    refine isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite fun j => ?_
    exact isClosed_eq (by fun_prop) continuous_const
  have hne : S.Nonempty := by
    refine ⟨Pi.single a 2, ⟨?_, ?_⟩, ?_⟩
    · intro k; by_cases h : k = a
      · subst h; simp
      · simp [h]
    · intro k; by_cases h : k = a
      · subst h; simp
      · simp [h]
    · simp only [Set.mem_iUnion]; exact ⟨a, b, by simp [hab.symm]⟩
  obtain ⟨z, hzS, hz⟩ := hS.exists_isMinOn hne
    (f := fun w : ι → ℝ => w ⬝ᵥ A *ᵥ w) (by unfold dotProduct mulVec dotProduct; fun_prop)
  have osc_of_mem : ∀ w ∈ S, halfOsc w = 1 := by
    rintro w ⟨⟨h0, h2⟩, h⟩
    simp only [Set.mem_iUnion] at h
    obtain ⟨i, j, hij⟩ := h
    have hij : w i - w j = 2 := hij
    obtain ⟨i', j', -, -, h'⟩ := exists_halfOsc_eq w
    have := le_halfOsc w i j
    have a1 := h2 i'; have a2 := h0 j'
    simp only [Pi.ofNat_apply] at a1 a2
    linarith
  refine ⟨z, osc_of_mem z hzS, fun w hw => ?_⟩
  obtain ⟨i, j, hi, hj, h⟩ := exists_halfOsc_eq w
  have hshift : (fun k => w k - w j) = w - w j • (fun _ => (1 : ℝ)) := by funext k; simp
  have hq : (fun k => w k - w j) ⬝ᵥ A *ᵥ (fun k => w k - w j) = w ⬝ᵥ A *ᵥ w := by
    have h2 : (fun _ : ι => (1 : ℝ)) ⬝ᵥ A *ᵥ w = 0 := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hsymm.eq, h1, zero_dotProduct]
    rw [hshift, mulVec_sub, mulVec_smul, h1, smul_zero, sub_zero, sub_dotProduct, smul_dotProduct, h2]
    simp
  rw [← hq]
  refine hz (a := fun k => w k - w j) ⟨⟨fun k => ?_, fun k => ?_⟩, ?_⟩
  · simpa using hj k
  · have := hi k; simp only [Pi.ofNat_apply]; linarith
  · simp only [Set.mem_iUnion]; exact ⟨i, j, by show _ = _; ring_nf; linarith⟩

end Finite

end InverseConstants
