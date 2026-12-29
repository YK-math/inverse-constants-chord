module

public import InverseConstants.ConeChord
public import InverseConstants.Functional
public import Mathlib.Analysis.Calculus.Rademacher

@[expose] public section

/-!
# The gradient of the averaged functional in the support numbers

For finitely many normals the averaged logarithmic chord functional is differentiable in the logarithmic support numbers,
and its partial derivatives are the weights of the cone chord measure.
-/

open Set Filter Topology MeasureTheory
open scoped Pointwise

namespace InverseConstants

variable {ι : Type} [Fintype ι] {u : ι → Dir} {c : ι → ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]

omit [Fintype ι] in
lemma isBody_all [Finite ι] (h : Bornology.IsBounded (wulff u c)) (c' : ι → ℝ) : IsBody (wulff u c') := by
  obtain ⟨s, hs⟩ := (Set.finite_range fun i => c' i - c i).bddAbove
  exact isBody_of_finite (isBounded_wulff_of_le (s := s) h fun i => by
    have := hs (mem_range_self i); linarith)

omit [Fintype ι] in
lemma IsPolygon.injective (h : IsPolygon u c) : Function.Injective u := fun i j hij => by
  by_contra hne
  obtain ⟨x, hx, hi⟩ := h.edge i
  obtain ⟨y, hy, hj⟩ := h.edge j
  have h1 := hx j (Ne.symm hne)
  have h2 := hy i hne
  rw [hij] at hi h2
  linarith

omit [Fintype ι] in
lemma exists_bump [Finite ι] (hu : Function.Injective u) (i : ι) :
    ∃ b : Dir → ℝ, Continuous b ∧ b (u i) = 1 ∧ ∀ j, j ≠ i → b (u j) = 0 := by
  have h1 : IsClosed (u '' {i}ᶜ) := (Set.toFinite _).isClosed
  have h2 : IsClosed ({u i} : Set Dir) := isClosed_singleton
  have hd : Disjoint (u '' {i}ᶜ) {u i} := by
    rw [Set.disjoint_singleton_right]
    rintro ⟨j, hj, e⟩; exact hj (hu e)
  obtain ⟨f, hf0, hf1, -⟩ := exists_continuous_zero_one_of_isClosed h1 h2 hd
  exact ⟨f, f.continuous, hf1 rfl, fun j hj => hf0 ⟨j, hj, rfl⟩⟩

lemma lipschitzWith_logChord (hν : ∀ᵐ q ∂ν, q ∈ Icc (1 : ℝ) 3) (h : Bornology.IsBounded (wulff u c)) :
    LipschitzWith 1 fun c' : ι → ℝ => logChord ν (wulff u c') := by
  refine LipschitzWith.of_le_add fun x y => ?_
  rw [← logChord_exp_smul hν (isBody_all h y)]
  refine logChord_mono hν (isBody_all h x) ((isBody_all h y).smul (Real.exp_pos _)) ?_
  rw [smul_wulff]
  refine wulff_mono fun i => ?_
  have := (le_abs_self _).trans ((Real.dist_eq (x i) (y i)).symm.le.trans (dist_le_pi_dist x y i))
  linarith

/-- The differential of the averaged functional. -/
theorem hasFDerivAt_logChord (hν : ∀ᵐ q ∂ν, q ∈ Icc (1 : ℝ) 3) (h : Bornology.IsBounded (wulff u c)) {b : ι → Dir → ℝ}
    (hb : ∀ i, Continuous (b i)) (hb1 : ∀ i, b i (u i) = 1) (hb0 : ∀ i j, j ≠ i → b i (u j) = 0) (c' : ι → ℝ) :
    HasFDerivAt (fun c' : ι → ℝ => logChord ν (wulff u c'))
      (∑ i, (∫ φ, b i φ ∂coneChord ν (wulff u c')) • (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ)) c' := by
  refine LipschitzWith.hasFDerivAt_of_hasLineDerivAt_of_closure (lipschitzWith_logChord hν h) (s := univ) (by simp) fun z _ => ?_
  let _ : TopologicalSpace ι := ⊥
  have : DiscreteTopology ι := ⟨rfl⟩
  have hB := isBody_all h c'
  have := hB.isProbabilityMeasure_coneChord hν
  have hV : Continuous fun φ => ∑ i, z i * b i φ := by
    have := hb; fun_prop
  have hVu : ∀ j, ∑ i, z i * b i (u j) = z j := fun j => by
    rw [Finset.sum_eq_single j (fun i _ hi => by rw [hb0 i j hi.symm, mul_zero]) (by simp), hb1, mul_one]
  have hd := hasDerivAt_logChord hν (u := u) (c := c') continuous_of_discreteTopology continuous_of_discreteTopology hV hB
  simp only [hVu] at hd
  have hi : ∀ i, Integrable (b i) (coneChord ν (wulff u c')) := fun i => by
    obtain ⟨B, hB⟩ := (isCompact_range (hb i).norm).bddAbove
    exact Integrable.of_bound (hb i).aestronglyMeasurable B (ae_of_all _ fun φ => hB (mem_range_self φ))
  rw [integral_finsetSum _ fun i _ => (hi i).const_mul _] at hd
  simp only [integral_const_mul] at hd
  rw [HasLineDerivAt]
  convert hd using 1
  simp [mul_comm]

/-- Twice differentiability follows from the differentiability of the weights. -/
theorem twiceDiffAt_logChord (hν : ∀ᵐ q ∂ν, q ∈ Icc (1 : ℝ) 3) (h : Bornology.IsBounded (wulff u c)) {b : ι → Dir → ℝ}
    (hb : ∀ i, Continuous (b i)) (hb1 : ∀ i, b i (u i) = 1) (hb0 : ∀ i j, j ≠ i → b i (u j) = 0)
    (hw : ∀ i, DifferentiableAt ℝ (fun c' : ι → ℝ => ∫ φ, b i φ ∂coneChord ν (wulff u c')) c) :
    TwiceDiffAt (fun c' : ι → ℝ => logChord ν (wulff u c')) c := by
  have hd := hasFDerivAt_logChord hν h hb hb1 hb0
  refine ⟨Eventually.of_forall fun c' => (hd c').differentiableAt, ?_⟩
  have e : fderiv ℝ (fun c' : ι → ℝ => logChord ν (wulff u c')) = fun c' =>
      ∑ i, (∫ φ, b i φ ∂coneChord ν (wulff u c')) • (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ) :=
    funext fun c' => (hd c').fderiv
  rw [e]
  exact DifferentiableAt.fun_sum fun i _ => (hw i).smul_const _

/-- The chord integral is differentiable in the support numbers. -/
theorem differentiableAt_chordInt {q : ℝ} (hq : q ∈ Icc (1 : ℝ) 3) (h : IsPolygon u c) :
    DifferentiableAt ℝ (fun c' : ι → ℝ => chordInt q (wulff u c')) c := by
  choose b hb hb1 hb0 using exists_bump h.injective
  have hd := (hasFDerivAt_logChord (ν := Measure.dirac q) (by simpa using hq) h.bounded hb hb1 hb0 c).differentiableAt
  have hq1 : q + 1 ≠ 0 := by linarith [hq.1]
  have e : (fun c' : ι → ℝ => chordInt q (wulff u c')) = fun c' =>
      Real.exp ((q + 1) * logChord (Measure.dirac q) (wulff u c')) := by
    funext c'
    rw [logChord, integral_dirac, mul_div_cancel₀ _ hq1, Real.exp_log ((isBody_all h.bounded c').chordInt_pos hq)]
  rw [e]
  exact (hd.const_mul _).exp

/-- The chord integral is logarithmically Lipschitz in the support numbers. -/
lemma chordInt_le_exp {q : ℝ} (hq : q ∈ Icc (1 : ℝ) 3) (h : Bornology.IsBounded (wulff u c)) (x y : ι → ℝ) :
    chordInt q (wulff u x) ≤ Real.exp (4 * dist x y) * chordInt q (wulff u y) := by
  have hl := lipschitzWith_logChord (ν := Measure.dirac q) (by simpa using hq) h
  have h1 := hl.dist_le_mul x y
  rw [Real.dist_eq, NNReal.coe_one, one_mul, logChord, logChord, integral_dirac, integral_dirac, ← sub_div] at h1
  have h2 := (abs_le.1 h1).2
  have hq1 : 0 < q + 1 := by linarith [hq.1]
  have p1 := (isBody_all h x).chordInt_pos hq
  have p2 := (isBody_all h y).chordInt_pos hq
  rw [div_le_iff₀ hq1] at h2
  have h3 : dist x y * (q + 1) ≤ 4 * dist x y := by nlinarith [dist_nonneg (x := x) (y := y), hq.2]
  calc _ = Real.exp (Real.log (chordInt q (wulff u x))) := (Real.exp_log p1).symm
    _ ≤ Real.exp (4 * dist x y + Real.log (chordInt q (wulff u y))) := Real.exp_le_exp.2 (by linarith)
    _ = _ := by rw [Real.exp_add, Real.exp_log p2]

end InverseConstants
