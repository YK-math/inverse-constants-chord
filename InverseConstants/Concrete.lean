module

public import InverseConstants.Smooth
public import InverseConstants.Defs
public import InverseConstants.Mixture
public import InverseConstants.Infima

@[expose] public section

/-!
# The three infima for averaged chord integrals

The averaged logarithmic chord integral `logChord ν` of a probability law `ν` on the exponents `[1, 3]`, together with its
normalized cone chord measure, has all properties of a `LogFunctional`. The only external input is the logarithmic
Brunn–Minkowski inequality `LogBrunnMinkowski q` for the chord integrals of the single exponents `q`.
-/

open Set Filter Topology MeasureTheory
open scoped Pointwise

namespace InverseConstants

open Classical in
/-- The normalized cone chord measure of a planar body; the zero measure for other sets. -/
noncomputable def ExpLaw.cone (P : ExpLaw) (K : Set Plane) : Measure Dir := if IsBody K then coneChord P.law K else 0

lemma ExpLaw.cone_eq (P : ExpLaw) {K : Set Plane} (hK : IsBody K) : P.cone K = coneChord P.law K := ite_eq_left hK

instance (P : ExpLaw) (K : Set Plane) : IsFiniteMeasure (P.cone K) := by
  by_cases hK : IsBody K
  · rw [P.cone_eq hK]
    have := hK.isProbabilityMeasure_coneChord P.mem
    infer_instance
  · rw [ExpLaw.cone, ite_eq_right hK]; infer_instance

/-- The averaged chord functional and its cone chord measures. -/
theorem logFunctional_logChord (P : ExpLaw) (hBM : ∀ q ∈ Icc (1 : ℝ) 3, LogBrunnMinkowski q) :
    LogFunctional (logChord P.law) P.cone where
  mono hK hL h := logChord_mono P.mem hK hL h
  dilate hK s := logChord_exp_smul P.mem hK s
  concave hK hL _ h0 h1 := logChord_concave P.mem hBM hK hL h0 h1
  prob hK := by rw [P.cone_eq hK]; exact hK.isProbabilityMeasure_coneChord P.mem
  deriv {K} hK v hv := by
    rw [P.cone_eq hK]
    have h := hasDerivAt_logChord (u := id) (V := v) P.mem continuous_id hK.continuous_logSupp hv
      (by rw [hK.wulff_logSupp]; exact hK)
    rw [hK.wulff_logSupp] at h
    exact h
  smooth hP := twiceDiffAt_logChord_polygon P.mem hP

/-- The best constant in the total variation inverse estimate for the normalized cone chord measures, the best constant in
the midpoint estimate and the smallest second variation on polygons agree. -/
theorem tripleInfimum_chord (P : ExpLaw) (hBM : ∀ q ∈ Icc (1 : ℝ) 3, LogBrunnMinkowski q) {κ : ℝ} (hκ : 0 ≤ κ)
    (hκ1 : κ < 1) :
    sInf (tvValues P.cone κ) = sInf (polygonValues (logChord P.law) κ) ∧
      sInf (deficitValues (logChord P.law) κ) = sInf (polygonValues (logChord P.law) κ) :=
  tripleInfimum (logFunctional_logChord P hBM) hκ hκ1

end InverseConstants
