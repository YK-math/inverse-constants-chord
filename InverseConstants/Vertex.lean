module

public import InverseConstants.LogLip

@[expose] public section

/-!
# The end points of an edge

Coordinates `(s, τ)` are taken with respect to the normal and the direction of one edge `i`. The constraint `k` reads
`|s * κ k + τ * μ k| ≤ exp (c k)`. On the line `s = exp (c i)` the constraint `k` bounds `τ` from above by `bnd κ μ i k c`,
and at an irredundant configuration exactly one of these bounds is the smallest one.
-/

open Set Filter Topology

namespace InverseConstants

/-- The sign, with value `-1` at `0`. -/
noncomputable def sg (x : ℝ) : ℝ := if 0 < x then 1 else -1

lemma sg_mul_self (x : ℝ) : sg x * x = |x| := by
  unfold sg; split_ifs with h
  · rw [one_mul, abs_of_pos h]
  · rw [abs_of_nonpos (not_lt.1 h)]; ring

lemma sg_eq (x : ℝ) : sg x = 1 ∨ sg x = -1 := by unfold sg; split_ifs <;> simp

lemma sg_sq (x : ℝ) : sg x * sg x = 1 := by rcases sg_eq x with h | h <;> rw [h] <;> norm_num

lemma sg_neg {x : ℝ} (hx : x ≠ 0) : sg (-x) = -sg x := by
  unfold sg
  rcases lt_or_gt_of_ne hx with h | h
  · rw [ite_eq_left (by linarith), ite_eq_right (by linarith)]; norm_num
  · rw [ite_eq_right (by linarith), ite_eq_left h]

lemma abs_sg_mul (x y : ℝ) : |sg x * y| = |y| := by rcases sg_eq x with h | h <;> rw [h] <;> simp

lemma abs_le_iff_sg (x y b : ℝ) : |y| ≤ b ↔ sg x * y ≤ b ∧ -(sg x * y) ≤ b := by
  rw [← abs_sg_mul x y, abs_le]; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- An irredundant configuration in the coordinates of the edge `i`. -/
structure Config {ι : Type*} (i : ι) (κ μ : ι → ℝ) (c : ι → ℝ) : Prop where
  κi : κ i = 1
  μi : μ i = 0
  μ0 : ∀ j, j ≠ i → μ j ≠ 0
  det : ∀ j k, j ≠ k → κ j * μ k - κ k * μ j ≠ 0
  edge : ∀ k, ∃ s τ, (∀ j, j ≠ k → |s * κ j + τ * μ j| ≤ Real.exp (c j)) ∧ Real.exp (c k) < |s * κ k + τ * μ k|
  ex : ∃ j, j ≠ i

variable {ι : Type} {i : ι} {κ μ : ι → ℝ} {c : ι → ℝ}

lemma Config.neg (C : Config i κ μ c) : Config i κ (fun k => -μ k) c where
  κi := C.κi
  μi := by simp [C.μi]
  μ0 j hj := neg_ne_zero.2 (C.μ0 j hj)
  det j k h := by
    have := C.det j k h
    intro h'; apply this; linarith
  edge k := by
    obtain ⟨s, τ, h1, h2⟩ := C.edge k
    exact ⟨s, -τ, fun j hj => by simpa using h1 j hj, by simpa using h2⟩
  ex := C.ex

/-- The upper bound for `τ` on the line `s = exp (c i)` from the constraint `k`. -/
noncomputable def bnd (κ μ : ι → ℝ) (i k : ι) (c : ι → ℝ) : ℝ :=
  (Real.exp (c k) - sg (μ k) * κ k * Real.exp (c i)) / |μ k|

lemma contDiff_bnd (κ μ : ι → ℝ) (i k : ι) [Fintype ι] : ContDiff ℝ 1 (bnd κ μ i k) := by
  unfold bnd; fun_prop

lemma abs_mul_bnd_sub {k : ι} (hk : μ k ≠ 0) (c : ι → ℝ) (τ : ℝ) :
    |μ k| * (bnd κ μ i k c - τ) = Real.exp (c k) - sg (μ k) * (Real.exp (c i) * κ k + τ * μ k) := by
  have h : |μ k| ≠ 0 := abs_ne_zero.2 hk
  rw [bnd, mul_sub, mul_div_cancel₀ _ h]
  linear_combination τ * sg_mul_self (μ k)

lemma sg_le_iff {k : ι} (hk : μ k ≠ 0) (c : ι → ℝ) (τ : ℝ) :
    sg (μ k) * (Real.exp (c i) * κ k + τ * μ k) ≤ Real.exp (c k) ↔ τ ≤ bnd κ μ i k c := by
  have h : 0 < |μ k| := abs_pos.2 hk
  rw [← sub_nonneg, ← abs_mul_bnd_sub hk, mul_nonneg_iff_of_pos_left h, sub_nonneg]

lemma sg_lt_iff {k : ι} (hk : μ k ≠ 0) (c : ι → ℝ) (τ : ℝ) :
    sg (μ k) * (Real.exp (c i) * κ k + τ * μ k) < Real.exp (c k) ↔ τ < bnd κ μ i k c := by
  have h : 0 < |μ k| := abs_pos.2 hk
  rw [← sub_pos, ← abs_mul_bnd_sub hk, mul_pos_iff_of_pos_left h, sub_pos]

lemma Config.no_triple_aux (C : Config i κ μ c) {j k : ι} (hj : j ≠ i) (hk : k ≠ i) (hjk : j ≠ k)
    (h : bnd κ μ i j c = bnd κ μ i k c) (hlt : sg (μ j) * κ j * |μ k| < sg (μ k) * κ k * |μ j|) : False := by
  have pj : 0 < |μ j| := abs_pos.2 (C.μ0 j hj)
  have pk : 0 < |μ k| := abs_pos.2 (C.μ0 k hk)
  obtain ⟨s, τ, h1, h2⟩ := C.edge k
  have hi := h1 i hk.symm
  rw [C.κi, C.μi, mul_one, mul_zero, add_zero] at hi
  have hj' := h1 j hjk
  rw [bnd, bnd, div_eq_div_iff pj.ne' pk.ne'] at h
  rw [← abs_sg_mul (μ j)] at hj'
  rw [← abs_sg_mul (μ k)] at h2
  set γ := sg (μ k) * κ k * |μ j| - sg (μ j) * κ j * |μ k| with hγ
  have hγ0 : 0 < γ := by linarith
  have e : |μ j| * (sg (μ k) * (s * κ k + τ * μ k)) = |μ k| * (sg (μ j) * (s * κ j + τ * μ j)) + γ * s := by
    have e1 := sg_mul_self (μ k)
    have e2 := sg_mul_self (μ j)
    rw [hγ]; linear_combination τ * |μ j| * e1 - τ * |μ k| * e2
  have h3 : |μ j| * |sg (μ k) * (s * κ k + τ * μ k)| ≤ |μ k| * Real.exp (c j) + γ * Real.exp (c i) := by
    have e3 : |μ j| * |sg (μ k) * (s * κ k + τ * μ k)| = |(|μ j| * (sg (μ k) * (s * κ k + τ * μ k)))| := by
      rw [abs_mul (|μ j|), abs_abs]
    rw [e3, e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul (|μ k|), abs_abs, abs_mul γ, abs_of_pos hγ0]
    gcongr
  have h4 : |μ k| * Real.exp (c j) + γ * Real.exp (c i) = |μ j| * Real.exp (c k) := by
    rw [hγ]; linear_combination h
  rw [h4] at h3
  exact absurd (le_of_mul_le_mul_left h3 pj) (not_le.2 h2)

lemma Config.bnd_ne (C : Config i κ μ c) {j k : ι} (hj : j ≠ i) (hk : k ≠ i) (hjk : j ≠ k) :
    bnd κ μ i j c ≠ bnd κ μ i k c := fun h => by
  rcases lt_trichotomy (sg (μ j) * κ j * |μ k|) (sg (μ k) * κ k * |μ j|) with hlt | heq | hlt
  · exact C.no_triple_aux hj hk hjk h hlt
  · refine C.det j k hjk ?_
    rw [← sg_mul_self (μ k), ← sg_mul_self (μ j)] at heq
    have e1 := sg_sq (μ j)
    have e2 := sg_sq (μ k)
    have : (sg (μ j) * sg (μ k)) * (κ j * μ k - κ k * μ j) = 0 := by linear_combination heq
    rcases mul_eq_zero.1 this with h0 | h0
    · exfalso
      have : (sg (μ j) * sg (μ k)) * (sg (μ j) * sg (μ k)) = 1 := by
        linear_combination sg (μ k) * sg (μ k) * e1 + e2
      rw [h0] at this; norm_num at this
    · exact h0
  · exact C.no_triple_aux hk hj hjk.symm h.symm hlt

/-- One constraint gives the smallest bound, strictly smaller than all others. -/
lemma Config.exists_first [Fintype ι] (C : Config i κ μ c) :
    ∃ j, j ≠ i ∧ ∀ k, k ≠ i → k ≠ j → bnd κ μ i j c < bnd κ μ i k c := by
  classical
  obtain ⟨j₁, hj₁⟩ := C.ex
  obtain ⟨j, hj, hmin⟩ := (Finset.univ.erase i).exists_min_image (fun k => bnd κ μ i k c) ⟨j₁, by simp [hj₁]⟩
  have hj' : j ≠ i := Finset.ne_of_mem_erase hj
  exact ⟨j, hj', fun k hk hkj => lt_of_le_of_ne (hmin k (by simp [hk])) (C.bnd_ne hj' hk hkj.symm)⟩

lemma eventually_first [Fintype ι] {j : ι} (h : ∀ k, k ≠ i → k ≠ j → bnd κ μ i j c < bnd κ μ i k c) :
    ∀ᶠ c' in 𝓝 c, ∀ k, k ≠ i → bnd κ μ i j c' ≤ bnd κ μ i k c' := by
  refine eventually_all.2 fun k => ?_
  by_cases hk : k = i
  · simp [hk]
  by_cases hkj : k = j
  · subst hkj; exact Eventually.of_forall fun _ _ => le_rfl
  have h1 : Continuous fun c' => bnd κ μ i k c' - bnd κ μ i j c' :=
    (contDiff_bnd κ μ i k).continuous.sub (contDiff_bnd κ μ i j).continuous
  exact (h1.continuousAt.eventually (eventually_gt_nhds (sub_pos.2 (h k hk hkj)))).mono fun c' h' _ => (sub_pos.1 h').le

/-- The edge is not degenerate. -/
lemma Config.exists_between (C : Config i κ μ c) :
    ∃ τ, ∀ k, k ≠ i → τ < bnd κ μ i k c ∧ -τ < bnd κ (fun k => -μ k) i k c := by
  obtain ⟨s, τ, h1, h2⟩ := C.edge i
  rw [C.κi, C.μi, mul_one, mul_zero, add_zero] at h2
  have hs : 0 < |s| := (Real.exp_pos _).trans h2
  have hs0 : s ≠ 0 := abs_pos.1 hs
  have key : ∀ k, k ≠ i → |Real.exp (c i) * κ k + τ * (Real.exp (c i) / s) * μ k| < Real.exp (c k) := fun k hk => by
    have e : Real.exp (c i) * κ k + τ * (Real.exp (c i) / s) * μ k = Real.exp (c i) / s * (s * κ k + τ * μ k) := by
      field_simp
    rw [e, abs_mul, abs_div, abs_of_pos (Real.exp_pos _)]
    have h3 : Real.exp (c i) / |s| < 1 := (div_lt_one hs).2 h2
    calc _ ≤ Real.exp (c i) / |s| * Real.exp (c k) := mul_le_mul_of_nonneg_left (h1 k hk) (by positivity)
      _ < 1 * Real.exp (c k) := mul_lt_mul_of_pos_right h3 (Real.exp_pos _)
      _ = _ := one_mul _
  refine ⟨τ * (Real.exp (c i) / s), fun k hk => ⟨(sg_lt_iff (C.μ0 k hk) c _).1 ?_, (sg_lt_iff (μ := fun k => -μ k) (C.neg.μ0 k hk) c _).1 ?_⟩⟩
  · exact (le_abs_self _).trans_lt (by rw [abs_sg_mul]; exact key k hk)
  · exact (le_abs_self _).trans_lt (by rw [abs_sg_mul, neg_mul_neg]; exact key k hk)

end InverseConstants
