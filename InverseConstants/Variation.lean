module

public import Mathlib
public import InverseConstants.Defs

@[expose] public section

/-!
# Total variation

The distance of two finite measures is the total mass of the variation of their difference.
-/

open MeasureTheory Set
open scoped ENNReal

namespace InverseConstants

variable {α : Type*} [MeasurableSpace α]

section

variable (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν]

lemma tvDist_nonneg : 0 ≤ tvDist μ ν := ENNReal.toReal_nonneg

lemma tvDist_eq_add : tvDist μ ν =
    (μ.toSignedMeasure - ν.toSignedMeasure).toJordanDecomposition.posPart.real univ +
      (μ.toSignedMeasure - ν.toSignedMeasure).toJordanDecomposition.negPart.real univ := by
  rw [tvDist, SignedMeasure.totalVariation, _root_.add_apply, ENNReal.toReal_add (measure_ne_top _ _)
    (measure_ne_top _ _)]
  rfl

/-- The variation is attained on a measurable set and its complement. -/
lemma exists_tvDist_eq : ∃ P, MeasurableSet P ∧
    tvDist μ ν = (μ.real Pᶜ - ν.real Pᶜ) - (μ.real P - ν.real P) := by
  set s := μ.toSignedMeasure - ν.toSignedMeasure with hs
  obtain ⟨P, hP, h1, h2⟩ := s.toJordanDecomposition.mutuallySingular
  have val : ∀ A, MeasurableSet A → s A = μ.real A - ν.real A := fun A hA => by
    rw [hs, _root_.sub_apply, Measure.toSignedMeasure_apply_measurable hA,
      Measure.toSignedMeasure_apply_measurable hA]
  refine ⟨P, hP, ?_⟩
  rw [← val P hP, ← val _ hP.compl, s.apply_eq_posPart_real_sub_negPart_real hP,
    s.apply_eq_posPart_real_sub_negPart_real hP.compl, tvDist_eq_add, ← hs]
  have e1 : s.toJordanDecomposition.posPart.real P = 0 := by simp [Measure.real, h1]
  have e2 : s.toJordanDecomposition.negPart.real Pᶜ = 0 := by simp [Measure.real, h2]
  have e3 := measureReal_add_measureReal_compl (μ := s.toJordanDecomposition.posPart) hP
  have e4 := measureReal_add_measureReal_compl (μ := s.toJordanDecomposition.negPart) hP
  linarith

lemma add_negPart_eq : μ + (μ.toSignedMeasure - ν.toSignedMeasure).toJordanDecomposition.negPart =
    ν + (μ.toSignedMeasure - ν.toSignedMeasure).toJordanDecomposition.posPart := by
  set s := μ.toSignedMeasure - ν.toSignedMeasure with hs
  ext A hA
  have h := s.apply_eq_posPart_real_sub_negPart_real hA
  rw [hs, _root_.sub_apply, Measure.toSignedMeasure_apply_measurable hA,
    Measure.toSignedMeasure_apply_measurable hA, ← hs] at h
  rw [_root_.add_apply, _root_.add_apply, ← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness),
    ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp only [Measure.real] at h
  linarith

end

/-- The pairing of a function with a difference of measures of equal mass is at most the deviation of the function from a
constant times the total variation. -/
lemma integral_sub_le_mul_tvDist {μ ν : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {v : α → ℝ}
    (hv : Measurable v) {a d : ℝ} (hd : ∀ x, |v x - a| ≤ d) :
    ∫ x, v x ∂μ - ∫ x, v x ∂ν ≤ d * tvDist μ ν := by
  set s := μ.toSignedMeasure - ν.toSignedMeasure with hs
  set w := fun x => v x - a with hw
  have hwm : Measurable w := hv.sub_const a
  have hint : ∀ (ρ : Measure α) [IsFiniteMeasure ρ], Integrable w ρ := fun ρ _ =>
    Integrable.of_bound hwm.aestronglyMeasurable d (ae_of_all _ fun x => by simpa using hd x)
  have hsub : ∀ (ρ : Measure α) [IsProbabilityMeasure ρ], ∫ x, v x ∂ρ = ∫ x, w x ∂ρ + a := fun ρ _ => by
    have : (fun x => v x) = fun x => w x + a := by funext x; simp [hw]
    rw [this, integral_add (hint ρ) (integrable_const a)]; simp
  have h := congrArg (fun ρ => ∫ x, w x ∂ρ) (add_negPart_eq μ ν)
  simp only [← hs] at h
  rw [integral_add_measure (hint _) (hint _), integral_add_measure (hint _) (hint _)] at h
  have bd : ∀ (ρ : Measure α) [IsFiniteMeasure ρ], |∫ x, w x ∂ρ| ≤ d * ρ.real univ := fun ρ _ => by
    simpa using norm_integral_le_of_norm_le_const (μ := ρ) (f := w) (C := d)
      (ae_of_all _ fun x => by simpa using hd x)
  have b1 := abs_le.1 (bd s.toJordanDecomposition.posPart)
  have b2 := abs_le.1 (bd s.toJordanDecomposition.negPart)
  rw [hsub μ, hsub ν, tvDist_eq_add, ← hs, mul_add]
  linarith

/-- Total variation of two finite sums of point masses at the same points. -/
lemma tvDist_sum_dirac_le {ι : Type*} [Fintype ι] {μ ν : Measure α} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {x : ι → α} {a b : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hμ : μ = ∑ i, ENNReal.ofReal (a i) • Measure.dirac (x i))
    (hν : ν = ∑ i, ENNReal.ofReal (b i) • Measure.dirac (x i)) :
    tvDist μ ν ≤ ∑ i, |a i - b i| := by
  classical
  have val : ∀ (ρ : Measure α) (c : ι → ℝ), (∀ i, 0 ≤ c i) →
      ρ = ∑ i, ENNReal.ofReal (c i) • Measure.dirac (x i) → ∀ A, MeasurableSet A →
      ρ.real A = ∑ i, c i * (if x i ∈ A then 1 else 0) := by
    intro ρ c hc hρ A hA
    rw [hρ, Measure.real, _root_.sum_apply, ENNReal.toReal_sum]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [_root_.smul_apply, Measure.dirac_apply' _ hA, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (hc i)]
      by_cases h : x i ∈ A <;> simp [h]
    · intro i _
      rw [_root_.smul_apply, smul_eq_mul]; finiteness
  obtain ⟨P, hP, h⟩ := exists_tvDist_eq μ ν
  rw [h, val μ a ha hμ P hP, val ν b hb hν P hP, val μ a ha hμ _ hP.compl, val ν b hb hν _ hP.compl,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hi : x i ∈ P
  · simp only [hi, mem_compl_iff, not_true_eq_false, ite_true, ite_false]
    linarith [neg_abs_le (a i - b i)]
  · simp only [hi, mem_compl_iff, not_false_eq_true, ite_true, ite_false]
    linarith [le_abs_self (a i - b i)]

end InverseConstants
