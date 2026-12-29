module

public import InverseConstants.Edge

@[expose] public section

/-!
# The bounds along an edge as logarithmically Lipschitz functions
-/

open Set Filter Topology MeasureTheory

namespace InverseConstants

/-- The sign attached to a Boolean. -/
def sb (b : Bool) : ℝ := cond b 1 (-1)

lemma sg_eq_sb (x : ℝ) : sg x = sb (decide (0 < x)) := by
  unfold sg sb; by_cases h : 0 < x <;> simp [h]

section

variable {ι : Type} [Fintype ι] {c : ι → ℝ}

/-- Finitely many functions that are positive at `c` or vanish identically. -/
lemma exists_logLip_fin {J : Type*} [Finite J] {f : J → (ι → ℝ) → ℝ} (h : ∀ k, ContDiff ℝ 1 (f k))
    (h0 : ∀ k, 0 < f k c ∨ ∀ x, f k x = 0) :
    ∃ M, 0 ≤ M ∧ ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ k, LogLip (Metric.ball c r) M (f k) := by
  have key : ∀ k, ∃ M, 0 ≤ M ∧ ∀ᶠ r in 𝓝[>] (0 : ℝ), LogLip (Metric.ball c r) M (f k) := fun k => by
    rcases h0 k with hk | hk
    · exact exists_logLip (h k) hk
    · exact ⟨0, le_rfl, Eventually.of_forall fun r => ⟨fun x _ => (hk x).ge, fun x _ y _ => by simp [hk]⟩⟩
  choose M _ hM using key
  obtain ⟨B, hB⟩ := (finite_range M).bddAbove
  refine ⟨max B 0, le_max_right _ _, eventually_all.2 fun k => (hM k).mono fun r hr => hr.mono ?_⟩
  exact (hB (mem_range_self k)).trans (le_max_left _ _)

lemma logLip_exp_apply (U : Set (ι → ℝ)) (i : ι) : LogLip U 1 fun c' => Real.exp (c' i) := by
  refine ⟨fun x _ => (Real.exp_pos _).le, fun x _ y _ => ?_⟩
  rw [← Real.exp_add]
  have := (le_abs_self _).trans ((Real.dist_eq (x i) (y i)).symm.le.trans (dist_le_pi_dist x y i))
  exact Real.exp_le_exp.2 (by linarith)

/-- The minimum of finitely many differentiable functions with different values. -/
lemma differentiableAt_inf' {F : ι → (ι → ℝ) → ℝ} (hne : (Finset.univ : Finset ι).Nonempty)
    (hd : ∀ k, DifferentiableAt ℝ (F k) c) (h : ∀ j k, j ≠ k → F j c ≠ F k c) :
    DifferentiableAt ℝ (fun x => Finset.univ.inf' hne fun k => F k x) c := by
  obtain ⟨j, -, hj⟩ := Finset.univ.exists_min_image (fun k => F k c) hne
  have ev : ∀ᶠ x in 𝓝 c, ∀ k, F j x ≤ F k x := by
    refine eventually_all.2 fun k => ?_
    by_cases hk : j = k
    · subst hk; exact Eventually.of_forall fun _ => le_rfl
    · exact ((hd j).continuousAt.eventually_lt (hd k).continuousAt
        (lt_of_le_of_ne (hj k (Finset.mem_univ k)) (h j k hk))).mono fun _ => le_of_lt
  refine (hd j).congr_of_eventuallyEq (ev.mono fun x hx => ?_)
  exact le_antisymm (Finset.inf'_le _ (Finset.mem_univ j)) ((Finset.le_inf'_iff _ _).2 fun k _ => hx k)

end

variable {ι : Type} {i : ι} {κ μ : ι → ℝ} {c : ι → ℝ}

/-- The point dividing the edge in the ratio `σ`. -/
noncomputable def edgeCoord (κ μ : ι → ℝ) (i jp jm : ι) (c : ι → ℝ) (σ : ℝ) : ℝ :=
  -bnd κ (fun k => -μ k) i jm c + σ * (bnd κ μ i jp c - -bnd κ (fun k => -μ k) i jm c)

/-- The distance of the dividing point to the lines of the constraint `k`. -/
noncomputable def num (κ μ : ι → ℝ) (i jp jm : ι) (b : Bool) (k : ι) (σ : ℝ) (c : ι → ℝ) : ℝ :=
  Real.exp (c k) - sb b * (Real.exp (c i) * κ k + edgeCoord κ μ i jp jm c σ * μ k)

lemma edgeCoord_neg (jp jm : ι) (σ : ℝ) :
    edgeCoord κ (fun k => -μ k) i jm jp c (1 - σ) = -edgeCoord κ μ i jp jm c σ := by
  simp only [edgeCoord, neg_neg]; ring

variable [Fintype ι]

lemma Config.exists_bound (C : Config i κ μ c) {jp jm : ι} (hjm : jm ≠ i)
    (hp : ∀ k, k ≠ i → k ≠ jp → bnd κ μ i jp c < bnd κ μ i k c) :
    ∃ M, 0 ≤ M ∧ (∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ k, k ≠ i → ∀ σ ∈ Ioo (0 : ℝ) 1,
      LogLip (Metric.ball c r) M fun c' => bnd κ μ i k c' - edgeCoord κ μ i jp jm c' σ) ∧
      ∀ k, k ≠ i → ∀ σ ∈ Ioo (0 : ℝ) 1, 0 < bnd κ μ i k c - edgeCoord κ μ i jp jm c σ := by
  obtain ⟨τ, hτ⟩ := C.exists_between
  set f : {k // k ≠ i} × Bool → (ι → ℝ) → ℝ := fun p c' =>
    bnd κ μ i p.1 c' - cond p.2 (-bnd κ (fun k => -μ k) i jm c') (bnd κ μ i jp c') with hf
  have h1 : ∀ k, k ≠ i → 0 < bnd κ μ i k c - -bnd κ (fun k => -μ k) i jm c := fun k hk => by
    linarith [(hτ k hk).1, (hτ jm hjm).2]
  have h2 : ∀ k, k ≠ i → 0 ≤ bnd κ μ i k c - bnd κ μ i jp c := fun k hk => by
    by_cases h : k = jp
    · rw [h, sub_self]
    · exact (sub_pos.2 (hp k hk h)).le
  have e : ∀ k c' σ, bnd κ μ i k c' - edgeCoord κ μ i jp jm c' σ =
      (1 - σ) * (bnd κ μ i k c' - -bnd κ (fun k => -μ k) i jm c') + σ * (bnd κ μ i k c' - bnd κ μ i jp c') :=
    fun k c' σ => by rw [edgeCoord]; ring
  have hcd : ∀ p, ContDiff ℝ 1 (f p) := by
    rintro ⟨k, b⟩
    cases b
    · exact (contDiff_bnd κ μ i k).sub (contDiff_bnd κ μ i jp)
    · exact (contDiff_bnd κ μ i k).sub (contDiff_bnd κ (fun k => -μ k) i jm).neg
  obtain ⟨M, hM0, hM⟩ := exists_logLip_fin (c := c) hcd (by
    rintro ⟨⟨k, hk⟩, b⟩
    cases b
    · by_cases h : k = jp
      · right; intro x; simp [hf, h]
      · left; exact sub_pos.2 (hp k hk h)
    · left; exact h1 k hk)
  refine ⟨M, hM0, hM.mono fun r hr k hk σ hσ => ?_, fun k hk σ hσ => ?_⟩
  · have a1 := (hr (⟨k, hk⟩, true)).const_mul (sub_nonneg.2 hσ.2.le)
    have a2 := (hr (⟨k, hk⟩, false)).const_mul hσ.1.le
    exact (a1.add a2).congr fun x _ => e k x σ
  · rw [e]
    have := mul_pos (sub_pos.2 hσ.2) (h1 k hk)
    have := mul_nonneg hσ.1.le (h2 k hk)
    linarith

omit [Fintype ι] in
lemma num_eq {jp jm k : ι} (hk : μ k ≠ 0) (σ : ℝ) (b : Bool) (c : ι → ℝ) :
    (num κ μ i jp jm b k σ c = |μ k| * (bnd κ μ i k c - edgeCoord κ μ i jp jm c σ) ∧ sb b = sg (μ k)) ∨
      (num κ μ i jp jm b k σ c = |μ k| * (bnd κ (fun k => -μ k) i k c - edgeCoord κ (fun k => -μ k) i jm jp c (1 - σ)) ∧
        sb b = -sg (μ k)) := by
  have h : sb b = sg (μ k) ∨ sb b = -sg (μ k) := by
    rcases sg_eq (μ k) with h | h <;> cases b <;> simp [sb, h]
  rcases h with h | h
  · left; refine ⟨?_, h⟩; rw [abs_mul_bnd_sub hk, num, h]
  · right; refine ⟨?_, h⟩
    have := abs_mul_bnd_sub (κ := κ) (i := i) (μ := fun k => -μ k) (neg_ne_zero.2 hk) c
      (edgeCoord κ (fun k => -μ k) i jm jp c (1 - σ))
    rw [abs_neg] at this
    rw [this, edgeCoord_neg, sg_neg hk, num, h]; ring

lemma Config.exists_num (C : Config i κ μ c) {jp jm : ι} (hjp : jp ≠ i) (hjm : jm ≠ i)
    (hp : ∀ k, k ≠ i → k ≠ jp → bnd κ μ i jp c < bnd κ μ i k c)
    (hm : ∀ k, k ≠ i → k ≠ jm → bnd κ (fun k => -μ k) i jm c < bnd κ (fun k => -μ k) i k c) :
    ∃ M, 0 ≤ M ∧ (∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ k b, (k = i → b = false) → ∀ σ ∈ Ioo (0 : ℝ) 1,
      LogLip (Metric.ball c r) M (num κ μ i jp jm b k σ)) ∧
      ∀ k b, (k = i → b = false) → ∀ σ ∈ Ioo (0 : ℝ) 1, 0 < num κ μ i jp jm b k σ c := by
  obtain ⟨M₁, h10, h1, h1'⟩ := C.exists_bound hjm hp
  obtain ⟨M₂, h20, h2, h2'⟩ := C.neg.exists_bound hjp hm
  have hσ' : ∀ {σ : ℝ}, σ ∈ Ioo (0 : ℝ) 1 → 1 - σ ∈ Ioo (0 : ℝ) 1 := fun h => ⟨by linarith [h.2], by linarith [h.1]⟩
  have hi : ∀ σ c', num κ μ i jp jm false i σ c' = 2 * Real.exp (c' i) := fun σ c' => by
    simp only [num, sb, C.κi, C.μi, Bool.cond_false]; ring
  refine ⟨max 1 (max M₁ M₂), by positivity, ?_, fun k b hb σ hσ => ?_⟩
  · filter_upwards [h1, h2] with r hr1 hr2 k b hb σ hσ
    by_cases hk : k = i
    · rw [hb hk, hk]
      exact (((logLip_exp_apply _ i).const_mul (by norm_num)).congr fun x _ => hi σ x).mono (le_max_left _ _)
    · have hμ := C.μ0 k hk
      have hs : sg (μ k) ≠ -sg (μ k) := by rcases sg_eq (μ k) with h | h <;> rw [h] <;> norm_num
      by_cases h : sb b = sg (μ k)
      · refine (((hr1 k hk σ hσ).const_mul (abs_nonneg (μ k))).congr fun x _ => ?_).mono
          ((le_max_left _ _).trans (le_max_right _ _))
        rcases num_eq (κ := κ) (i := i) (jp := jp) (jm := jm) hμ σ b x with h' | h'
        · exact h'.1
        · exact absurd (h.symm.trans h'.2) hs
      · refine (((hr2 k hk (1 - σ) (hσ' hσ)).const_mul (abs_nonneg (μ k))).congr fun x _ => ?_).mono
          ((le_max_right _ _).trans (le_max_right _ _))
        rcases num_eq (κ := κ) (i := i) (jp := jp) (jm := jm) hμ σ b x with h' | h'
        · exact absurd h'.2 h
        · exact h'.1
  · by_cases hk : k = i
    · rw [hb hk, hk, hi]; positivity
    · have hμ := C.μ0 k hk
      rcases num_eq (κ := κ) (i := i) (jp := jp) (jm := jm) hμ σ b c with h' | h'
      · rw [h'.1]; exact mul_pos (abs_pos.2 hμ) (h1' k hk σ hσ)
      · rw [h'.1]; exact mul_pos (abs_pos.2 hμ) (h2' k hk _ (hσ' hσ))

lemma contDiff_num (jp jm : ι) (b : Bool) (k : ι) (σ : ℝ) : ContDiff ℝ 1 (num κ μ i jp jm b k σ) := by
  have h1 := contDiff_bnd κ μ i jp
  have h2 := contDiff_bnd κ (fun k => -μ k) i jm
  unfold num edgeCoord; fun_prop

end InverseConstants
