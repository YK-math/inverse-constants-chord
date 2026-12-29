module

public import InverseConstants.Vertex
public import InverseConstants.ConeChord

@[expose] public section

/-!
# The edges of a polygon and the chords through their points
-/

open Set Filter Topology MeasureTheory
open scoped Pointwise

namespace InverseConstants

lemma inner_unitVec_along (a θ : ℝ) : inner ℝ (unitVec a) (along θ) = Real.sin (a - θ) := by
  rw [along, inner_unitVec, ← sub_sub, Real.cos_sub_pi_div_two]

lemma proj_along (a θ : ℝ) : proj (a : Dir) (along θ) = |Real.sin (a - θ)| := by
  rw [proj_coe_eq, inner_unitVec_along]

lemma along_ne_zero (θ : ℝ) : along θ ≠ 0 := fun h => by
  have := norm_along θ; rw [h, norm_zero] at this; norm_num at this

lemma dir_eq_of_sin {a b : ℝ} (h : Real.sin (a - b) = 0) : (a : Dir) = (b : Dir) :=
  dir_eq_of_proj_eq_zero (along_ne_zero b) (by rw [proj_along, h, abs_zero]) (by rw [proj_along]; simp)

section Edge

variable {ι : Type} {u : ι → Dir} {α : ι → ℝ} {a c : ι → ℝ}

/-- The coordinates of the normals with respect to the normal `i`. -/
noncomputable def kap (α : ι → ℝ) (i k : ι) : ℝ := Real.cos (α k - α i)

/-- The coordinates of the normals with respect to the direction of the edge `i`. -/
noncomputable def muu (α : ι → ℝ) (i k : ι) : ℝ := Real.sin (α k - α i)

lemma config_of_polygon [Finite ι] (hP : IsPolygon u c) (hinj : Function.Injective u) (hα : ∀ k, (α k : Dir) = u k)
    (i : ι) : Config i (kap α i) (muu α i) c where
  κi := by simp [kap]
  μi := by simp [muu]
  μ0 j hj h := hj (hinj (by rw [← hα, ← hα]; exact dir_eq_of_sin h))
  det j k hjk h := hjk (hinj (by
    rw [← hα, ← hα]; refine (dir_eq_of_sin (a := α k) (b := α j) ?_).symm
    have e : α k - α j = (α k - α i) - (α j - α i) := by ring
    rw [e, Real.sin_sub]; unfold kap muu at h; linarith))
  edge k := by
    obtain ⟨x, h1, h2⟩ := hP.edge k
    obtain ⟨s, τ, rfl⟩ := exists_linePt (α i) x
    refine ⟨s, τ, fun j hj => ?_, ?_⟩
    · have := h1 j hj; rwa [← hα, proj_coe_eq, inner_unitVec_linePt] at this
    · rwa [← hα, proj_coe_eq, inner_unitVec_linePt] at h2
  ex := by
    by_contra! hall
    obtain ⟨R, hR⟩ := hP.bounded.exists_norm_le
    have h1 : (|R| + 1) • along (α i) ∈ wulff u c := fun j => by
      rw [hall j, ← hα, proj_smul, proj_along]; simp [(Real.exp_pos _).le]
    have := hR _ h1
    rw [norm_smul, norm_along, mul_one, Real.norm_of_nonneg (by positivity)] at this
    linarith [le_abs_self R]

/-- The point with coordinate `X` on the line of the edge `i`. -/
noncomputable def pt (α : ι → ℝ) (i : ι) (a : ι → ℝ) (X : ℝ) : Plane := linePt (α i) (Real.exp (a i)) X

lemma inner_pt (i k : ι) (X : ℝ) :
    inner ℝ (unitVec (α k)) (pt α i a X) = Real.exp (a i) * kap α i k + X * muu α i k := by
  rw [pt, inner_unitVec_linePt, kap, muu]

/-- The edge is the interval between the two smallest bounds. -/
lemma pt_mem_iff (hα : ∀ k, (α k : Dir) = u k) {i jp jm : ι} (hμ : ∀ j, j ≠ i → muu α i j ≠ 0) (hjp : jp ≠ i) (hjm : jm ≠ i)
    (hp : ∀ k, k ≠ i → bnd (kap α i) (muu α i) i jp a ≤ bnd (kap α i) (muu α i) i k a)
    (hm : ∀ k, k ≠ i → bnd (kap α i) (fun k => -muu α i k) i jm a ≤ bnd (kap α i) (fun k => -muu α i k) i k a) {X : ℝ} :
    pt α i a X ∈ wulff u a ↔
      X ∈ Icc (-bnd (kap α i) (fun k => -muu α i k) i jm a) (bnd (kap α i) (muu α i) i jp a) := by
  have key : ∀ k, k ≠ i → (proj (u k) (pt α i a X) ≤ Real.exp (a k) ↔ X ≤ bnd (kap α i) (muu α i) i k a ∧
      -X ≤ bnd (kap α i) (fun k => -muu α i k) i k a) := fun k hk => by
    rw [← hα, proj_coe_eq, inner_pt, abs_le_iff_sg (muu α i k), sg_le_iff (hμ k hk),
      ← sg_le_iff (μ := fun k => -muu α i k) (neg_ne_zero.2 (hμ k hk))]
    rw [sg_neg (hμ k hk), neg_mul_neg, neg_mul]
  constructor
  · intro h
    have h1 := (key jp hjp).1 (h jp)
    have h2 := (key jm hjm).1 (h jm)
    exact ⟨by linarith, h1.1⟩
  · intro h k
    by_cases hk : k = i
    · rw [hk, ← hα, pt, proj_linePt_self, abs_of_pos (Real.exp_pos _)]
    · exact (key k hk).2 ⟨h.2.trans (hp k hk), by linarith [h.1, hm k hk]⟩

variable [Fintype ι]

/-- The length of the chord through a point `x` of the edge `i`. -/
lemma chord_through (hα : ∀ k, (α k : Dir) = u k) {i : ι} (hne : (Finset.univ : Finset ι).Nonempty) {x : Plane}
    (hx : x ∈ wulff u a) (hi : inner ℝ (unitVec (α i)) x = Real.exp (a i)) {θ : ℝ} (hθ : ∀ k, Real.sin (α k - θ) ≠ 0) :
    chord (wulff u a) θ (inner ℝ (unitVec θ) x) = Finset.univ.inf' hne fun k =>
      (Real.exp (a k) - sg (-sg (Real.sin (α i - θ)) * Real.sin (α k - θ)) * inner ℝ (unitVec (α k)) x) /
        |Real.sin (α k - θ)| := by
  set D := -sg (Real.sin (α i - θ)) with hD
  have hDD : D * D = 1 := by rw [hD, neg_mul_neg, sg_sq]
  have hD1 : D = 1 ∨ D = -1 := by rcases sg_eq (Real.sin (α i - θ)) with h | h <;> rw [hD, h] <;> simp
  have habsD : |D| = 1 := by rcases hD1 with h | h <;> rw [h] <;> simp
  set ℓ := Finset.univ.inf' hne fun k => (Real.exp (a k) - sg (D * Real.sin (α k - θ)) * inner ℝ (unitVec (α k)) x) /
        |Real.sin (α k - θ)| with hℓ
  obtain ⟨s, r₀, hxs⟩ := exists_linePt θ x
  have hs : inner ℝ (unitVec θ) x = s := by rw [hxs, inner_unitVec_linePt]; simp
  rw [hs]
  have hxk : ∀ k, |inner ℝ (unitVec (α k)) x| ≤ Real.exp (a k) := fun k => by rw [← proj_coe_eq, hα]; exact hx k
  have hmem : ∀ r, linePt θ s r ∈ wulff u a ↔ 0 ≤ D * (r - r₀) ∧ D * (r - r₀) ≤ ℓ := fun r => by
    have e : linePt θ s r = x + (r - r₀) • along θ := by rw [hxs, ← linePt_add]; congr 1; ring
    set t := D * (r - r₀) with ht
    have hr : r - r₀ = D * t := by rw [ht, ← mul_assoc, hDD, one_mul]
    have hin : ∀ k, proj (u k) (linePt θ s r) =
        |inner ℝ (unitVec (α k)) x + t * (D * Real.sin (α k - θ))| := fun k => by
      rw [← hα, proj_coe_eq, e, inner_add_right, inner_smul_right, inner_unitVec_along, hr]; congr 1; ring
    have hle : t ≤ ℓ ↔ ∀ k, t * |Real.sin (α k - θ)| ≤
        Real.exp (a k) - sg (D * Real.sin (α k - θ)) * inner ℝ (unitVec (α k)) x := by
      rw [hℓ, Finset.le_inf'_iff]
      simp only [Finset.mem_univ, true_implies]
      exact forall_congr' fun k => le_div_iff₀ (abs_pos.2 (hθ k))
    have hsg : ∀ k, sg (D * Real.sin (α k - θ)) * (D * Real.sin (α k - θ)) = |Real.sin (α k - θ)| := fun k => by
      rw [sg_mul_self, abs_mul, habsD, one_mul]
    rw [hle]
    constructor
    · intro h
      constructor
      · have h1 := h i
        rw [hin, hi] at h1
        have h2 := (abs_le.1 h1).2
        have h3 : D * Real.sin (α i - θ) = -|Real.sin (α i - θ)| := by rw [hD, neg_mul, sg_mul_self]
        rw [h3] at h2
        have h4 : 0 < |Real.sin (α i - θ)| := abs_pos.2 (hθ i)
        by_contra hneg
        have := mul_pos (neg_pos.2 (not_le.1 hneg)) h4
        linarith
      · intro k
        have h1 := h k
        rw [hin, abs_le_iff_sg (D * Real.sin (α k - θ))] at h1
        have h2 := h1.1
        rw [mul_add, mul_left_comm, hsg] at h2
        linarith
    · rintro ⟨h0, h⟩ k
      rw [hin, abs_le_iff_sg (D * Real.sin (α k - θ)), mul_add, mul_left_comm, hsg]
      have h1 := (abs_le_iff_sg (D * Real.sin (α k - θ)) _ _).1 (hxk k)
      have h2 := mul_nonneg h0 (abs_nonneg (Real.sin (α k - θ)))
      exact ⟨by linarith [h k], by linarith [h1.2]⟩
  have hℓ0 : 0 ≤ ℓ := by
    have := (hmem r₀).1 (hxs ▸ hx)
    simpa using this.2
  rw [chord]
  rcases hD1 with h | h
  · have : {τ | linePt θ s τ ∈ wulff u a} = Icc r₀ (r₀ + ℓ) := by
      ext r; rw [mem_ofPred_eq, hmem, h, mem_Icc]; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    rw [this, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]; ring
  · have : {τ | linePt θ s τ ∈ wulff u a} = Icc (r₀ - ℓ) r₀ := by
      ext r; rw [mem_ofPred_eq, hmem, h, mem_Icc]; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    rw [this, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]; ring

end Edge

/-- A nonzero vector is orthogonal to the lines of a normal `θ` only for countably many `θ`. -/
lemma countable_inner_along {v : Plane} (hv : v ≠ 0) : {θ : ℝ | inner ℝ v (along θ) = 0}.Countable := by
  obtain ⟨β, hβ⟩ := exists_proj_eq_norm v
  induction β using QuotientAddGroup.induction_on with
  | H b =>
    obtain ⟨s, τ, rfl⟩ := exists_linePt b v
    have h1 := norm_sq_linePt b s τ
    change proj (b : Dir) _ = _ at hβ
    rw [proj_linePt_self] at hβ
    rw [← hβ, sq_abs] at h1
    have hτ : τ = 0 := by nlinarith [sq_nonneg τ, pow_eq_zero_iff (two_ne_zero) (a := τ)]
    subst hτ
    have hs : s ≠ 0 := by rintro rfl; apply hv; simp [linePt]
    refine ((countable_range fun n : ℤ => b - n * Real.pi)).mono fun θ hθ => ?_
    rw [mem_ofPred_eq, linePt, zero_smul, add_zero, real_inner_smul_left, inner_unitVec_along] at hθ
    obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 ((mul_eq_zero.1 hθ).resolve_left hs)
    exact ⟨n, by dsimp only; linarith⟩

lemma ae_inner_along {v : Plane} (hv : v ≠ 0) : ∀ᵐ θ : ℝ, inner ℝ v (along θ) ≠ 0 := by
  rw [ae_iff]; simpa using (countable_inner_along hv).measure_zero volume

lemma unitVec_ne_zero (θ : ℝ) : unitVec θ ≠ 0 := fun h => by
  have := norm_unitVec θ; rw [h, norm_zero] at this; norm_num at this

lemma ae_sin_ne (a : ℝ) : ∀ᵐ θ : ℝ, Real.sin (a - θ) ≠ 0 := by
  filter_upwards [ae_inner_along (unitVec_ne_zero a)] with θ h
  rwa [inner_unitVec_along] at h

end InverseConstants
