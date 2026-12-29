module

public import Mathlib

@[expose] public section

/-!
# Uniqueness for a moment problem in one variable

Two finite measures on the line, carried by a set on which a bounded function `φ` has a continuous left inverse, are equal if the
integrals of all powers of `φ` agree.
-/

open Set Filter Topology MeasureTheory

namespace InverseConstants

theorem ext_of_moments {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {S : Set ℝ} {φ ψ : ℝ → ℝ} {c d : ℝ}
    (hμ : ∀ᵐ x ∂μ, x ∈ S) (hν : ∀ᵐ x ∂ν, x ∈ S) (hφ : Measurable φ) (hm : MapsTo φ S (Icc c d))
    (hψ : ContinuousOn ψ (Icc c d)) (hinv : ∀ x ∈ S, ψ (φ x) = x) (h : ∀ n : ℕ, ∫ x, φ x ^ n ∂μ = ∫ x, φ x ^ n ∂ν) :
    μ = ν := by
  have hp : ∀ (μ : Measure ℝ) [IsFiniteMeasure μ], (∀ᵐ x ∂μ, x ∈ S) → ∀ p : Polynomial ℝ,
      Integrable (fun x => p.eval (φ x)) μ := by
    intro μ _ hμ p
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := c) (b := d)).exists_bound_of_continuousOn p.continuous.continuousOn
    exact Integrable.of_bound (p.continuous.measurable.comp hφ).aestronglyMeasurable C
      (hμ.mono fun x hx => hC _ (hm hx))
  have hq : ∀ p : Polynomial ℝ, ∫ x, p.eval (φ x) ∂μ = ∫ x, p.eval (φ x) ∂ν := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q h1 h2 =>
      simp only [Polynomial.eval_add]
      rw [integral_add (hp μ hμ p) (hp μ hμ q), integral_add (hp ν hν p) (hp ν hν q), h1, h2]
    | monomial n a => simp only [Polynomial.eval_monomial, integral_const_mul, h n]
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  have key : ∀ ε > 0, |∫ x, f x ∂μ - ∫ x, f x ∂ν| ≤ ε * (μ.real univ + ν.real univ) := by
    intro ε hε
    obtain ⟨p, hpε⟩ := exists_polynomial_near_of_continuousOn c d (f ∘ ψ) (f.continuous.comp_continuousOn hψ) ε hε
    have est : ∀ (μ : Measure ℝ) [IsFiniteMeasure μ], (∀ᵐ x ∂μ, x ∈ S) →
        |∫ x, p.eval (φ x) ∂μ - ∫ x, f x ∂μ| ≤ ε * μ.real univ := by
      intro μ _ hμ
      rw [← integral_sub (hp μ hμ p) (f.integrable μ), ← Real.norm_eq_abs]
      refine norm_integral_le_of_norm_le_const (hμ.mono fun x hx => ?_)
      have := hpε _ (hm hx)
      rw [Function.comp_apply, hinv x hx] at this
      exact this.le
    have h1 := abs_le.1 (est μ hμ)
    have h2 := abs_le.1 (est ν hν)
    rw [hq p] at h1
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have h0 : Tendsto (fun ε : ℝ => ε * (μ.real univ + ν.real univ)) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun ε : ℝ => ε * (μ.real univ + ν.real univ)) (𝓝 0) (𝓝 (0 * (μ.real univ + ν.real univ))) :=
      tendsto_id.mul_const _
    rw [zero_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  have := ge_of_tendsto h0 (eventually_nhdsWithin_of_forall fun ε hε => key ε hε)
  exact sub_eq_zero.1 (abs_nonpos_iff.1 this)

end InverseConstants
