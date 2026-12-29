module

public import InverseConstants.CurvForm

@[expose] public section

/-!
# The second end point of a chord near the unit circle
-/

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace InverseConstants

variable {K : Set Plane} {e : ℝ}

lemma chord_closedBall {r : ℝ} (hr : 0 ≤ r) (θ s : ℝ) : chord (Metric.closedBall 0 r) θ s = 2 * √(r ^ 2 - s ^ 2) := by
  have hs : {τ | linePt θ s τ ∈ Metric.closedBall 0 r} = {τ | τ ^ 2 ≤ r ^ 2 - s ^ 2} := by
    ext τ
    change linePt θ s τ ∈ Metric.closedBall 0 r ↔ τ ^ 2 ≤ r ^ 2 - s ^ 2
    rw [mem_closedBall_zero_iff, ← sq_le_sq₀ (norm_nonneg _) hr, norm_sq_linePt]
    constructor <;> intro h <;> linarith
  rw [chord, hs]
  rcases le_or_gt 0 (r ^ 2 - s ^ 2) with h | h
  · have : {τ : ℝ | τ ^ 2 ≤ r ^ 2 - s ^ 2} = Icc (-√(r ^ 2 - s ^ 2)) √(r ^ 2 - s ^ 2) := by
      ext τ; rw [mem_ofPred_eq, mem_Icc, ← abs_le, ← Real.sqrt_sq_eq_abs, Real.sqrt_le_sqrt_iff h]
    rw [this, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith [Real.sqrt_nonneg (r ^ 2 - s ^ 2)])]; ring
  · have : {τ : ℝ | τ ^ 2 ≤ r ^ 2 - s ^ 2} = ∅ := eq_empty_of_forall_notMem fun τ hτ => by
      have : τ ^ 2 ≤ r ^ 2 - s ^ 2 := hτ
      nlinarith [sq_nonneg τ]
    rw [this, Real.sqrt_eq_zero_of_nonpos h.le]; simp

/-- The chords through a point `ρ • u_φ` of a set that contains the ball of radius `r`. -/
lemma le_chord_sq {r R ρ φ θ : ℝ} (hr : 0 ≤ r) (hR : ∀ x ∈ K, ‖x‖ ≤ R) (hK : Metric.closedBall 0 r ⊆ K)
    (h : ρ ^ 2 - r ^ 2 ≤ e) (hρ : 1 ≤ ρ ^ 2 ∨ ρ ^ 2 ≤ 1 ∧ 1 - r ^ 2 ≤ e) :
    Real.sin (θ - φ) ^ 2 - e ≤ (chord K θ (inner ℝ (unitVec θ) (ρ • unitVec φ)) / 2) ^ 2 := by
  have hs : inner ℝ (unitVec θ) (ρ • unitVec φ) = ρ * Real.cos (θ - φ) := by rw [inner_smul_right, inner_unitVec]
  have h1 := chord_mono hK hR θ (inner ℝ (unitVec θ) (ρ • unitVec φ))
  rw [chord_closedBall hr, hs] at h1
  rw [hs]
  have h2 : √(r ^ 2 - (ρ * Real.cos (θ - φ)) ^ 2) ≤ chord K θ (ρ * Real.cos (θ - φ)) / 2 := by linarith
  have h3 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h2 2
  refine le_trans ?_ h3
  have h4 : r ^ 2 - (ρ * Real.cos (θ - φ)) ^ 2 ≤ √(r ^ 2 - (ρ * Real.cos (θ - φ)) ^ 2) ^ 2 := by
    rcases le_or_gt 0 (r ^ 2 - (ρ * Real.cos (θ - φ)) ^ 2) with h | h
    · rw [Real.sq_sqrt h]
    · exact h.le.trans (sq_nonneg _)
  refine le_trans ?_ h4
  have h5 := Real.sin_sq_add_cos_sq (θ - φ)
  rw [mul_pow]
  rcases hρ with h6 | ⟨h6, h7⟩ <;> nlinarith [sq_nonneg (Real.sin (θ - φ)), sq_nonneg (Real.cos (θ - φ))]

lemma chord_sq_le {ρ φ θ : ℝ} (hK : K ⊆ Metric.closedBall 0 1) (h : 1 - ρ ^ 2 ≤ e) (hρ : ρ ^ 2 ≤ 1) :
    (chord K θ (inner ℝ (unitVec θ) (ρ • unitVec φ)) / 2) ^ 2 ≤ Real.sin (θ - φ) ^ 2 + e := by
  have hs : inner ℝ (unitVec θ) (ρ • unitVec φ) = ρ * Real.cos (θ - φ) := by rw [inner_smul_right, inner_unitVec]
  have h1 := chord_mono hK (fun x hx => mem_closedBall_zero_iff.1 hx) θ (inner ℝ (unitVec θ) (ρ • unitVec φ))
  rw [chord_closedBall zero_le_one, hs, one_pow] at h1
  rw [hs]
  have h2 : chord K θ (ρ * Real.cos (θ - φ)) / 2 ≤ √(1 - (ρ * Real.cos (θ - φ)) ^ 2) := by linarith
  have h3 := pow_le_pow_left₀ (div_nonneg (chord_nonneg _ _ _) two_pos.le) h2 2
  refine h3.trans ?_
  have h5 := Real.sin_sq_add_cos_sq (θ - φ)
  have h4 : 0 ≤ 1 - (ρ * Real.cos (θ - φ)) ^ 2 := by
    rw [mul_pow]; nlinarith [sq_nonneg (Real.sin (θ - φ)), sq_nonneg (Real.cos (θ - φ)), sq_nonneg ρ]
  rw [Real.sq_sqrt h4, mul_pow]
  nlinarith [sq_nonneg (Real.sin (θ - φ)), sq_nonneg (Real.cos (θ - φ))]

lemma unitVec_reflect (θ ψ : ℝ) : unitVec (θ + ψ) = unitVec (θ - ψ) + (2 * Real.sin ψ) • along θ := by
  rw [along, unitVec, unitVec, unitVec]
  ext j; fin_cases j
  · simp [Real.cos_add, Real.cos_sub]; ring
  · simp [Real.sin_add, Real.sin_sub]; ring

variable {ι : Type} [Fintype ι] {u : ι → Dir} {α : ι → ℝ} {c : ι → ℝ}

lemma farEnd_mem (hα : ∀ k, (α k : Dir) = u k) {i : ι} {x : Plane} (hx : x ∈ wulff u c)
    (hi : inner ℝ (unitVec (α i)) x = Real.exp (c i)) {θ : ℝ} (hθ : ∀ k, Real.sin (α k - θ) ≠ 0) :
    farEnd α i (wulff u c) x θ ∈ wulff u c := fun k => by
  have hne : (Finset.univ : Finset ι).Nonempty := ⟨i, Finset.mem_univ i⟩
  rw [← hα, proj_coe_eq]
  set D := -sg (Real.sin (α i - θ)) with hD
  set ℓ := chord (wulff u c) θ (inner ℝ (unitVec θ) x) with hℓ
  have hℓ0 := chord_through hα hne hx hi hθ
  rw [← hD, ← hℓ] at hℓ0
  have pos : 0 < |Real.sin (α k - θ)| := abs_pos.2 (hθ k)
  have habsD : |D| = 1 := by rcases sg_eq (Real.sin (α i - θ)) with h | h <;> rw [hD, h] <;> simp
  have h1 : ℓ ≤ (Real.exp (c k) - sg (D * Real.sin (α k - θ)) * inner ℝ (unitVec (α k)) x) / |Real.sin (α k - θ)| := by
    rw [hℓ0]; exact Finset.inf'_le _ (Finset.mem_univ k)
  rw [le_div_iff₀ pos] at h1
  have hxk : |inner ℝ (unitVec (α k)) x| ≤ Real.exp (c k) := by rw [← proj_coe_eq, hα]; exact hx k
  have l0 : 0 ≤ ℓ * |Real.sin (α k - θ)| := mul_nonneg (chord_nonneg _ _ _) pos.le
  have e : |Real.sin (α k - θ)| = sg (D * Real.sin (α k - θ)) * (D * Real.sin (α k - θ)) := by
    rw [sg_mul_self, abs_mul, habsD, one_mul]
  rw [farEnd, ← hD, ← hℓ, inner_add_right, inner_smul_right, inner_unitVec_along, ← abs_sg_mul (D * Real.sin (α k - θ))]
  have e2 : sg (D * Real.sin (α k - θ)) * (inner ℝ (unitVec (α k)) x + D * ℓ * Real.sin (α k - θ)) =
      sg (D * Real.sin (α k - θ)) * inner ℝ (unitVec (α k)) x + ℓ * |Real.sin (α k - θ)| := by rw [e]; ring
  rw [e2, abs_le]
  have h2 : |sg (D * Real.sin (α k - θ)) * inner ℝ (unitVec (α k)) x| ≤ Real.exp (c k) := by rwa [abs_sg_mul]
  constructor <;> linarith [abs_le.1 h2]

lemma norm_sq_split (a : ℝ) (y : Plane) :
    ‖y‖ ^ 2 = (inner ℝ (unitVec a) y) ^ 2 + (inner ℝ (along a) y) ^ 2 := by
  obtain ⟨s, τ, hs⟩ := exists_linePt a y
  rw [hs, norm_sq_linePt, inner_unitVec_linePt, linePt]
  change _ = _ + (inner ℝ (along a) (s • unitVec a + τ • along a)) ^ 2
  rw [inner_add_right, inner_smul_right, inner_smul_right, real_inner_comm, inner_unitVec_along, real_inner_self_eq_norm_sq, norm_along]
  simp

/-- A point of the unit disk on a line at distance almost one. -/
lemma abs_inner_along_le {κ a : ℝ} {y : Plane} (hκ : 0 ≤ κ) (he : 1 - κ ^ 2 ≤ e) (hy : ‖y‖ ≤ 1) (h : κ ≤ |inner ℝ (unitVec a) y|) :
    |inner ℝ (along a) y| ≤ √e := by
  have h1 := norm_sq_split a y
  have h2 : κ ^ 2 ≤ (inner ℝ (unitVec a) y) ^ 2 := by rw [← sq_abs (inner ℝ _ _)]; exact pow_le_pow_left₀ hκ h 2
  refine Real.abs_le_sqrt ?_
  nlinarith [norm_nonneg y]

/-- The second end point of a chord, compared with the reflected point. -/
lemma reflect_eq (ρ φ θ s : ℝ) : ρ • unitVec φ + s • along θ = ρ • unitVec (2 * θ - φ) + (2 * ρ * Real.sin (φ - θ) + s) • along θ := by
  have hv : unitVec φ = unitVec (2 * θ - φ) + (2 * Real.sin (φ - θ)) • along θ := by
    have := unitVec_reflect θ (φ - θ)
    rwa [add_sub_cancel, show θ - (φ - θ) = 2 * θ - φ by ring] at this
  nth_rw 1 [hv]
  module

lemma norm_sq_reflect (ρ φ θ s : ℝ) : ‖ρ • unitVec φ + s • along θ‖ ^ 2 = ρ ^ 2 + s * (2 * ρ * Real.sin (φ - θ) + s) := by
  rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right]
  simp only [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_unitVec, norm_along,
    real_inner_comm (unitVec φ) (along θ), inner_unitVec_along, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  ring

lemma inner_along_unitVec (a b : ℝ) : inner ℝ (along a) (unitVec b) = -Real.sin (a - b) := by
  rw [real_inner_comm, inner_unitVec_along, ← neg_sub, Real.sin_neg]

lemma inner_along_along (a b : ℝ) : inner ℝ (along a) (along b) = Real.cos (a - b) := by
  rw [along, along, inner_unitVec]; congr 1; ring

/-- The normal at the second end point of a chord. -/
lemma sin_far_le {κ η ρ φ θ s a : ℝ} (hκ : 1 / 2 ≤ κ) (he : 1 - κ ^ 2 ≤ e) (he0 : 0 ≤ e) (hη : 0 < η) (hρ : κ ≤ ρ) (hρ1 : ρ ≤ 1)
    (hs : η ≤ |s|) (hy : ‖ρ • unitVec φ + s • along θ‖ ≤ 1) (h : κ ≤ |inner ℝ (unitVec a) (ρ • unitVec φ + s • along θ)|) :
    |Real.sin (a - (2 * θ - φ))| ≤ 2 * (√e + e / η) := by
  have h1 := abs_inner_along_le (by linarith) he hy h
  have h2 := norm_sq_reflect ρ φ θ s
  have h3 : κ ^ 2 ≤ ‖ρ • unitVec φ + s • along θ‖ ^ 2 := by
    rw [norm_sq_split a, ← sq_abs (inner ℝ (unitVec a) _)]
    have := pow_le_pow_left₀ (by linarith) h 2
    nlinarith [sq_nonneg (inner ℝ (along a) (ρ • unitVec φ + s • along θ))]
  have h4 : ‖ρ • unitVec φ + s • along θ‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hy
  rw [reflect_eq, inner_add_right, inner_smul_right, inner_smul_right, inner_along_unitVec, inner_along_along] at h1
  rw [h2] at h3 h4
  set r := 2 * ρ * Real.sin (φ - θ) + s with hr
  have hr1 : |r| ≤ e / η := by
    rw [le_div_iff₀ hη]
    have h5 : |s * r| ≤ e := by rw [abs_le]; constructor <;> nlinarith
    rw [abs_mul] at h5
    nlinarith [abs_nonneg r]
  have h5 : ρ * |Real.sin (a - (2 * θ - φ))| ≤ √e + e / η := by
    have e1 : ρ * Real.sin (a - (2 * θ - φ)) =
        r * Real.cos (a - θ) - (ρ * -Real.sin (a - (2 * θ - φ)) + r * Real.cos (a - θ)) := by ring
    rw [← abs_of_pos (by linarith : 0 < ρ), ← abs_mul, e1]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    have := mul_le_of_le_one_right (abs_nonneg r) (Real.abs_cos_le_one (a - θ))
    linarith
  nlinarith [abs_nonneg (Real.sin (a - (2 * θ - φ)))]

omit [Fintype ι] in
lemma le_exp_of_ball {κ : ℝ} (hα : ∀ k, (α k : Dir) = u k) (hκ : 0 ≤ κ) (hlow : Metric.closedBall 0 κ ⊆ wulff u c) (i : ι) :
    κ ≤ Real.exp (c i) := by
  have h : κ • unitVec (α i) ∈ wulff u c := hlow (by
    rw [mem_closedBall_zero_iff, norm_smul, norm_unitVec, mul_one, Real.norm_of_nonneg hκ])
  have := h i
  rwa [← hα, proj_coe_eq, inner_smul_right, real_inner_self_eq_norm_sq, norm_unitVec, one_pow, mul_one, abs_of_nonneg hκ] at this

omit [Fintype ι] in
/-- A point of an edge in polar coordinates. -/
lemma edge_point {κ : ℝ} (hα : ∀ k, (α k : Dir) = u k) (hκ : 1 / 2 ≤ κ) (he : 1 - κ ^ 2 ≤ e)
    (hlow : Metric.closedBall 0 κ ⊆ wulff u c) (hup : wulff u c ⊆ Metric.closedBall 0 1) {i : ι} {ρ φ : ℝ}
    (hρ : 0 < ρ) (hx : ρ • unitVec φ ∈ wulff u c) (hi : inner ℝ (unitVec (α i)) (ρ • unitVec φ) = Real.exp (c i)) :
    κ ≤ ρ ∧ ρ ≤ 1 ∧ |Real.sin (α i - φ)| ≤ 2 * √e := by
  have nx := mem_closedBall_zero_iff.1 (hup hx)
  have hex := le_exp_of_ball hα (by linarith) hlow i
  have h1 := abs_inner_along_le (a := α i) (by linarith) he nx (by rw [hi]; exact hex.trans (le_abs_self _))
  rw [norm_smul, norm_unitVec, mul_one, Real.norm_of_nonneg hρ.le] at nx
  have hcos : Real.exp (c i) = ρ * Real.cos (α i - φ) := by rw [← hi, inner_smul_right, inner_unitVec]
  have hρκ : κ ≤ ρ := hex.trans (by rw [hcos]; nlinarith [Real.cos_le_one (α i - φ)])
  refine ⟨hρκ, nx, ?_⟩
  rw [inner_smul_right, inner_along_unitVec, abs_mul, abs_neg, abs_of_pos hρ] at h1
  nlinarith [abs_nonneg (Real.sin (α i - φ))]

/-- The normals at the second end of a chord. -/
lemma sin_normals_le {κ η : ℝ} (hα : ∀ k, (α k : Dir) = u k) (hκ : 1 / 2 ≤ κ) (hκ1 : κ ≤ 1) (he : 1 - κ ^ 2 ≤ e) (hη : 0 < η)
    (heη : 4 * e ≤ η ^ 2) (hlow : Metric.closedBall 0 κ ⊆ wulff u c) (hup : wulff u c ⊆ Metric.closedBall 0 1) {i : ι} {ρ φ : ℝ}
    (hρ : 0 < ρ) (hx : ρ • unitVec φ ∈ wulff u c) (hi : inner ℝ (unitVec (α i)) (ρ • unitVec φ) = Real.exp (c i)) {θ : ℝ}
    (hθ : ∀ k, Real.sin (α k - θ) ≠ 0) (hS : η ≤ |Real.sin (θ - φ)|) {k : ι}
    (hk : |inner ℝ (unitVec (α k)) (farEnd α i (wulff u c) (ρ • unitVec φ) θ)| = Real.exp (c k)) :
    |Real.sin (α k - (2 * θ - φ))| ≤ 2 * (√e + e / η) := by
  have he0 : 0 ≤ e := le_trans (by nlinarith) he
  obtain ⟨h1, h2, -⟩ := edge_point hα hκ he hlow hup hρ hx hi
  refine sin_far_le (e := e) hκ he he0 hη h1 h2 ?_ (mem_closedBall_zero_iff.1 (hup (farEnd_mem hα hx hi hθ)))
    ((le_exp_of_ball hα (by linarith) hlow k).trans hk.ge)
  have hD : |-sg (Real.sin (α i - θ))| = 1 := by rcases sg_eq (Real.sin (α i - θ)) with h | h <;> rw [h] <;> simp
  have l0 := chord_nonneg (wulff u c) θ (inner ℝ (unitVec θ) (ρ • unitVec φ))
  rw [abs_mul, hD, one_mul, abs_of_nonneg l0]
  have h3 := le_chord_sq (e := e) (ρ := ρ) (φ := φ) (θ := θ) (by linarith : 0 ≤ κ)
    (fun x hx => mem_closedBall_zero_iff.1 (hup hx)) hlow (by nlinarith) (Or.inr ⟨by nlinarith, he⟩)
  have S2 : η ^ 2 ≤ Real.sin (θ - φ) ^ 2 := by rw [← sq_abs (Real.sin _)]; exact pow_le_pow_left₀ hη.le hS 2
  exact (sq_le_sq₀ hη.le l0).1 (by nlinarith)

end InverseConstants
