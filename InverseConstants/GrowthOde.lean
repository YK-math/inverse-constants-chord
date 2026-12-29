module

public import Mathlib

@[expose] public section

/-!
# A lower bound from a differential inequality
-/

open Set

namespace InverseConstants

/-- A function whose derivative is at least `-(α x + β x ^ 2)`. -/
lemma ge_of_deriv_ge {u G : ℝ → ℝ} {δ α β : ℝ} (h0 : u 0 = 0) (hd : ∀ x ∈ Icc 0 δ, HasDerivAt u (G x) x)
    (hG : ∀ x ∈ Icc 0 δ, -(α * x + β * x ^ 2) ≤ G x) {x : ℝ} (hx : x ∈ Icc 0 δ) : -(α * x ^ 2 / 2 + β * x ^ 3 / 3) ≤ u x := by
  have hd' : ∀ y ∈ Icc 0 δ, HasDerivAt (fun y => u y + (α * y ^ 2 / 2 + β * y ^ 3 / 3)) (G y + (α * y + β * y ^ 2)) y := fun y hy => by
    have e1 := (((hasDerivAt_pow 2 y).const_mul α).div_const 2).add (((hasDerivAt_pow 3 y).const_mul β).div_const 3)
    exact ((hd y hy).add e1).congr_deriv (by push_cast; ring)
  have hm : MonotoneOn (fun y => u y + (α * y ^ 2 / 2 + β * y ^ 3 / 3)) (Icc 0 δ) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (fun y hy => (hd' y hy).continuousAt.continuousWithinAt)
      (fun y hy => (hd' y (interior_subset hy)).differentiableAt.differentiableWithinAt) fun y hy => ?_
    rw [(hd' y (interior_subset hy)).deriv]
    linarith [hG y (interior_subset hy)]
  have := hm (left_mem_Icc.2 (hx.1.trans hx.2)) hx hx.1
  simp only [h0] at this
  norm_num at this
  linarith

/-- The second order lower bound. The constants depend only on the bounds `B`, `Q₀`, `C`. -/
theorem second_order_ge {B Q₀ C : ℝ} (hB : 1 ≤ B) (hQ₀ : 0 ≤ Q₀) (hC : 0 ≤ C) : ∃ δ > 0, δ * B ≤ 1 / 20 ∧ ∃ D ≥ 0, ∀ {u G : ℝ → ℝ} {p Q : ℝ},
    0 ≤ p → p ≤ 4 → 0 ≤ Q → Q ≤ Q₀ → u 0 = 0 → (∀ x ∈ Icc 0 δ, HasDerivAt u (G x) x) → (∀ x ∈ Icc 0 δ, -B ≤ G x) →
    (∀ x ∈ Icc 0 δ, B - Real.exp (-(p * u x)) * (B + x * Q + C * x ^ 2) ≤ G x) →
    ∀ x ∈ Icc 0 δ, -(Q * x ^ 2 / 2 + D * x ^ 3) ≤ u x := by
  set S := B + Q₀ + C with hS
  have hS1 : 1 ≤ S := by linarith
  -- the exponential
  have hexp : ∀ {z : ℝ}, 0 ≤ z → z ≤ 1 → Real.exp z ≤ 1 + 2 * z := fun {z} h h1 => by
    have := (abs_le.1 (Real.abs_exp_sub_one_le (x := z) (by rwa [abs_of_nonneg h]))).2
    rw [abs_of_nonneg h] at this; linarith
  refine ⟨1 / (48 * S), by positivity, by rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith, 72 * S ^ 3, by positivity, fun {u G p Q} hp0 hp4 hQ0 hQ h0 hd hG1 hG2 => ?_⟩
  have hδ : ∀ x ∈ Icc 0 (1 / (48 * S)), 48 * S * x ≤ 1 ∧ x ≤ 1 := fun x hx => by
    have h1 := (le_div_iff₀ (by positivity : 0 < 48 * S)).1 hx.2
    have : x ≤ S * x := by nlinarith [hx.1]
    exact ⟨by linarith, by nlinarith [hx.1]⟩
  have hT : ∀ x ∈ Icc 0 (1 / (48 * S)), B + x * Q + C * x ^ 2 ≤ S := fun x hx => by
    have h2 := (hδ x hx).2
    have : x * Q ≤ Q₀ := by nlinarith [hx.1]
    have : x ^ 2 ≤ 1 := by nlinarith [hx.1]
    nlinarith
  have hT0 : ∀ x ∈ Icc 0 (1 / (48 * S)), 0 ≤ B + x * Q + C * x ^ 2 := fun x hx => by
    have := hx.1; positivity
  -- first round
  have r1 : ∀ x ∈ Icc 0 (1 / (48 * S)), -(S * x) ≤ u x := fun x hx => by
    have hd' : ∀ y ∈ Icc 0 (1 / (48 * S)), HasDerivAt (fun y => u y + B * y) (G y + B) y := fun y hy =>
      ((hd y hy).add ((hasDerivAt_id' y).const_mul B)).congr_deriv (by ring)
    have hm : MonotoneOn (fun y => u y + B * y) (Icc 0 (1 / (48 * S))) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (fun y hy => (hd' y hy).continuousAt.continuousWithinAt)
        (fun y hy => (hd' y (interior_subset hy)).differentiableAt.differentiableWithinAt) fun y hy => ?_
      rw [(hd' y (interior_subset hy)).deriv]
      linarith [hG1 y (interior_subset hy)]
    have := hm (left_mem_Icc.2 (hx.1.trans hx.2)) hx hx.1
    simp only [h0, mul_zero, add_zero] at this
    nlinarith [hx.1]
  -- the consequence of a lower bound for `u`
  have step : ∀ x ∈ Icc 0 (1 / (48 * S)), ∀ z, 0 ≤ z → 4 * z ≤ 1 → -z ≤ u x → -(x * Q + C * x ^ 2 + 8 * S * z) ≤ G x := by
    intro x hx z hz hz1 hu
    have e1 : Real.exp (-(p * u x)) ≤ 1 + 8 * z := by
      refine (Real.exp_le_exp.2 (show -(p * u x) ≤ 4 * z by nlinarith)).trans ((hexp (by linarith) hz1).trans_eq (by ring))
    have e2 := mul_le_mul_of_nonneg_right e1 (hT0 x hx)
    have e3 : 8 * z * (B + x * Q + C * x ^ 2) ≤ 8 * z * S := mul_le_mul_of_nonneg_left (hT x hx) (by linarith)
    have := hG2 x hx
    nlinarith
  -- second round
  have r2 : ∀ x ∈ Icc 0 (1 / (48 * S)), -(5 * S ^ 2 * x ^ 2) ≤ u x := fun x hx => by
    have := ge_of_deriv_ge (α := 10 * S ^ 2) (β := 0) h0 hd (fun y hy => ?_) hx
    · linarith
    · have h1 := step y hy (S * y) (by have := hy.1; positivity) (by linarith [(hδ y hy).1, mul_nonneg (by linarith : 0 ≤ S) hy.1]) (r1 y hy)
      have h2 : y * Q + C * y ^ 2 ≤ 2 * S ^ 2 * y := by
        have a1 : y * Q ≤ S * y := by nlinarith [hy.1]
        have a2 : C * y ^ 2 ≤ S * y := by
          have : y ^ 2 ≤ y := by nlinarith [hy.1, (hδ y hy).2]
          nlinarith [hy.1]
        have a3 : S * y ≤ S ^ 2 * y := by nlinarith [mul_nonneg (by linarith : 0 ≤ S) hy.1]
        linarith
      nlinarith
  -- third round
  intro x hx
  have := ge_of_deriv_ge (α := Q) (β := 41 * S ^ 3) h0 hd (fun y hy => ?_) hx
  · have h3 : 0 ≤ S ^ 3 * x ^ 3 := by have := hx.1; positivity
    linarith
  · have hy0 := hy.1
    have hs : 4 * (5 * S ^ 2 * y ^ 2) ≤ 1 := by
      have h1 := (hδ y hy).1
      have : 0 ≤ S * y := by positivity
      nlinarith
    have h1 := step y hy (5 * S ^ 2 * y ^ 2) (by positivity) hs (r2 y hy)
    have h2 : C * y ^ 2 ≤ S ^ 3 * y ^ 2 := by
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg y)
      have : S ≤ S ^ 3 := le_self_pow₀ hS1 (by norm_num)
      linarith
    nlinarith

end InverseConstants
