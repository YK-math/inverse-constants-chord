module

public import InverseConstants.EdgeGrowth
public import InverseConstants.Concrete
public import InverseConstants.Law

@[expose] public section

/-!
# The second variation as a sum over pairs of edges
-/

open Set Filter Topology MeasureTheory
open scoped Pointwise ENNReal Matrix

namespace InverseConstants

variable {ι : Type} [Fintype ι] {u : ι → Dir} {c : ι → ℝ}

/-- The squares of the differences from the value at `i`. -/
def sqDiff (z : ι → ℝ) (i j : ι) : ℝ := (z i - z j) ^ 2

section General

variable [DecidableEq ι] {Φ : Set Plane → ℝ} {η : Set Plane → Measure Dir} (H : LogFunctional Φ η)
include H

lemma LogFunctional.two_curv (hP : IsPolygon u c) (z : ι → ℝ) :
    2 * curv Φ u c z = ∑ i, -(hess Φ u c *ᵥ sqDiff z i) i := by
  have h1 : ∀ i, ∑ j, hess Φ u c i j = 0 := fun i => by
    have := congrFun (H.hess_one hP) i
    simpa [Matrix.mulVec, dotProduct] using this
  have hs : ∀ i j, hess Φ u c j i = hess Φ u c i j := fun i j => (H.hess_symm hP).apply i j
  have h2 : ∀ j, ∑ i, hess Φ u c i j = 0 := fun j => by
    rw [← h1 j]; exact Finset.sum_congr rfl fun i _ => hs j i
  have e1 : ∑ i, ∑ j, hess Φ u c i j * z i ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← Finset.sum_mul, h1, zero_mul]
  have e2 : ∑ i, ∑ j, hess Φ u c i j * z j ^ 2 = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← Finset.sum_mul, h2, zero_mul]
  rw [H.curv_eq hP]
  simp only [Matrix.mulVec, dotProduct, sqDiff]
  have e3 : ∑ i, -∑ j, hess Φ u c i j * (z i - z j) ^ 2 = 2 * ∑ i, z i * ∑ j, hess Φ u c i j * z j -
      ∑ i, ∑ j, hess Φ u c i j * z i ^ 2 - ∑ i, ∑ j, hess Φ u c i j * z j ^ 2 := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [e3, e1, e2]; ring

end General

section Single

variable (q : Icc (1 : ℝ) 3) {b : ι → Dir → ℝ}

/-- The unnormalized weight of an edge. -/
noncomputable def rateSum (q : ℝ) (u : ι → Dir) (b : ι → Dir → ℝ) (i : ι) (c : ι → ℝ) : ℝ :=
  ∫ p in lines (wulff u c), rate q (wulff u c) (b i) p

lemma single_mem (q : Icc (1 : ℝ) 3) : ∀ᵐ x ∂(ExpLaw.single q).law, x ∈ Icc (1 : ℝ) 3 := (ExpLaw.single q).mem

lemma rateSum_eq [DecidableEq ι] (hbd : Bornology.IsBounded (wulff u c)) (hb : ∀ i, Continuous (b i))
    (hb1 : ∀ i, b i (u i) = 1) (hb0 : ∀ i j, j ≠ i → b i (u j) = 0) (i : ι) (c' : ι → ℝ) :
    rateSum q u b i c' = ((q + 1) * chordInt q (wulff u c')) * weight (logChord (ExpLaw.single q).law) u c' i := by
  have hB := isBody_all hbd c'
  have hE := hB.chordInt_pos q.2
  have hq := q.2.1
  have h1 : weight (logChord (ExpLaw.single q).law) u c' i = ∫ φ, b i φ ∂coneChord (ExpLaw.single q).law (wulff u c') := by
    rw [weight, (hasFDerivAt_logChord (single_mem q) hbd hb hb1 hb0 c').fderiv]
    simp [Pi.single_apply]
  rw [h1, ← hB.integral_rate_law (single_mem q) (hb i)]
  change _ = _ * ∫ q', _ ∂Measure.dirac (q : ℝ)
  rw [integral_dirac, rateSum, mul_div_cancel₀ _ (by positivity)]

omit [Fintype ι] in
lemma chordInt_eq_exp (hB : IsBody (wulff u c)) :
    chordInt q (wulff u c) = Real.exp ((q + 1) * logChord (ExpLaw.single q).law (wulff u c)) := by
  have := q.2.1
  rw [logChord_single, mul_div_cancel₀ _ (by positivity), Real.exp_log (hB.chordInt_pos q.2)]

variable [DecidableEq ι] (hBM : ∀ q ∈ Icc (1 : ℝ) 3, LogBrunnMinkowski q)
include hBM

lemma hasDerivAt_rateSum (hP : IsPolygon u c) (hb : ∀ i, Continuous (b i))
    (hb1 : ∀ i, b i (u i) = 1) (hb0 : ∀ i j, j ≠ i → b i (u j) = 0) (i : ι) (v : ι → ℝ) :
    HasDerivAt (fun t : ℝ => rateSum q u b i fun k => c k + t * v k)
      ((q + 1) * chordInt q (wulff u c) * (-(hess (logChord (ExpLaw.single q).law) u c *ᵥ v) i +
        (q + 1) * weight (logChord (ExpLaw.single q).law) u c i *
          ∑ j, weight (logChord (ExpLaw.single q).law) u c j * v j)) 0 := by
  set Φ := logChord (ExpLaw.single q).law with hΦ
  have H := logFunctional_logChord (ExpLaw.single q) hBM
  have hbd := hP.bounded
  have h1 := H.hasDerivAt_weight hP v i
  have hline : HasDerivAt (fun t : ℝ => fun k => c k + t * v k) v 0 := by
    rw [hasDerivAt_pi]; intro k
    simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (v k)).const_add (c k)
  have h2 : HasDerivAt (fun t : ℝ => Φ (wulff u fun k => c k + t * v k)) (∑ j, weight Φ u c j * v j) 0 := by
    have hd := hasFDerivAt_logChord (single_mem q) hbd hb hb1 hb0 (fun k => c k + 0 * v k)
    have := hd.comp_hasDerivAt (0 : ℝ) hline
    have e : ∑ j, weight Φ u c j * v j = fderiv ℝ (fun c' => Φ (wulff u c')) (fun k => c k + 0 * v k) v := by
      have e0 : (fun k => c k + 0 * v k) = c := by funext k; simp
      rw [clm_eq_sum, e0]; exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [e, hΦ, hd.fderiv]; exact this
  have h3 : HasDerivAt (fun t : ℝ => (q + 1) * chordInt q (wulff u fun k => c k + t * v k))
      ((q + 1) * (chordInt q (wulff u c) * ((q + 1) * ∑ j, weight Φ u c j * v j))) 0 := by
    have := ((h2.const_mul ((q : ℝ) + 1)).exp).const_mul ((q : ℝ) + 1)
    simp only [zero_mul, add_zero, hΦ, ← chordInt_eq_exp q (isBody_all hbd _)] at this
    exact this
  have h4 := h3.mul h1
  have e : (fun t : ℝ => rateSum q u b i fun k => c k + t * v k) = (fun t : ℝ => (q + 1) * chordInt q (wulff u fun k => c k + t * v k)) *
      fun t : ℝ => weight Φ u (fun k => c k + t * v k) i := by
    funext t; exact rateSum_eq q hbd hb hb1 hb0 i _
  rw [e]
  convert h4 using 1
  simp only [zero_mul, add_zero]; ring

/-- A lower bound for the second variation from lower bounds for the derivatives of the weights. -/
theorem sum_le_curv (hP : IsPolygon u c) (hb : ∀ i, Continuous (b i))
    (hb1 : ∀ i, b i (u i) = 1) (hb0 : ∀ i j, j ≠ i → b i (u j) = 0) (z : ι → ℝ) {L : ι → ℝ}
    (hL : ∀ i W', HasDerivAt (fun t : ℝ => rateSum q u b i fun k => c k + t * sqDiff z i k) W' 0 → L i ≤ W') :
    ∑ i, L i ≤ (q + 1) * chordInt q (wulff u c) * (2 * curv (logChord (ExpLaw.single q).law) u c z +
      (q + 1) * ∑ i, ∑ j, weight (logChord (ExpLaw.single q).law) u c i *
        weight (logChord (ExpLaw.single q).law) u c j * sqDiff z i j) := by
  refine (Finset.sum_le_sum fun i _ => hL i _ (hasDerivAt_rateSum q hBM hP hb hb1 hb0 i _)).trans (le_of_eq ?_)
  rw [(logFunctional_logChord (ExpLaw.single q) hBM).two_curv hP, ← Finset.mul_sum, Finset.sum_add_distrib]
  congr 2
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_assoc, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by ring

end Single

end InverseConstants
