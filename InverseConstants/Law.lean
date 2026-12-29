module

public import InverseConstants.Observation
public import InverseConstants.Defs

@[expose] public section

/-!
# Dependence of the best constant on the law of the exponent

The midpoint quotient of a fixed pair of bodies is linear in the law of the exponent. Hence the best constant is a concave
function of the law and it is at least the average of the best constants of the single exponents.
-/

open Set Filter Topology MeasureTheory

namespace InverseConstants

variable {K L : Set Plane} {κ : ℝ}

/-- The chord integral depends continuously on the exponent. -/
lemma continuous_chordInt (hK : IsBody K) : Continuous fun q : Icc (1 : ℝ) 3 => chordInt q K := by
  obtain ⟨R, hR0, hR⟩ := hK.exists_norm_le
  refine continuous_of_dominated (fun q => ((measurable_chord hK.measurableSet).pow_const _).aestronglyMeasurable)
    (bound := (univ ×ˢ Icc (-R) R).indicator fun _ => (2 * R + 1) ^ (3 : ℝ)) (fun q => ae_of_all _ fun p => ?_)
    (integrableOn_bound R _) (ae_of_all _ fun p => ?_)
  · have hq : (0 : ℝ) < q := by linarith [q.2.1]
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (chord_nonneg _ _ _) _)]
    refine (chord_rpow_le hq hR0.le hR p).trans (indicator_le_indicator ?_)
    exact (Real.rpow_le_rpow (by positivity) (by linarith) hq.le).trans
      (Real.rpow_le_rpow_of_exponent_le (by linarith) q.2.2)
  · refine continuous_iff_continuousAt.2 fun q => ?_
    exact ContinuousAt.rpow continuousAt_const continuous_subtypeVal.continuousAt (Or.inr (by linarith [q.2.1]))

lemma logChord_single (q : Icc (1 : ℝ) 3) (K : Set Plane) :
    logChord (ExpLaw.single q).law K = Real.log (chordInt q K) / ((q : ℝ) + 1) := by
  simp [logChord, ExpLaw.single, integral_dirac]

lemma continuous_deficit_single (hK : IsBody K) (hL : IsBody L) :
    Continuous fun q => deficit (logChord (ExpLaw.single q).law) K L := by
  have h : ∀ {M : Set Plane}, IsBody M → Continuous fun q : Icc (1 : ℝ) 3 => logChord (ExpLaw.single q).law M := by
    intro M hM
    simp only [logChord_single]
    exact ((continuous_chordInt hM).log fun q => (hM.chordInt_pos q.2).ne').div (by fun_prop) fun q => by
      linarith [q.2.1]
  have hB := isBody_wulff_id (continuous_interp hK.continuous_logSupp hL.continuous_logSupp (1 / 2))
  exact (h hB).sub (((h hK).add (h hL)).div_const 2)

lemma expProj_eq {q : ℝ} (hq : q ∈ Icc (1 : ℝ) 3) : (expProj q : ℝ) = q := by rw [expProj, projIcc_of_mem _ hq]

lemma continuous_expProj : Continuous expProj := by unfold expProj; exact continuous_projIcc

lemma integrable_deficit (P : ExpLaw) (hK : IsBody K) (hL : IsBody L) :
    Integrable (fun q => deficit (logChord (ExpLaw.single (expProj q)).law) K L) P.law := by
  obtain ⟨C, hC⟩ := (isCompact_range (continuous_deficit_single hK hL)).isBounded.exists_norm_le
  exact Integrable.of_bound ((continuous_deficit_single hK hL).comp continuous_expProj).aestronglyMeasurable
    (C := C) (ae_of_all _ fun q => hC _ ⟨_, rfl⟩)

/-- The midpoint deficit is the average of the midpoint deficits of the single exponents. -/
lemma deficit_logChord (P : ExpLaw) (hK : IsBody K) (hL : IsBody L) :
    deficit (logChord P.law) K L = ∫ q, deficit (logChord (ExpLaw.single (expProj q)).law) K L ∂P.law := by
  have hB := isBody_wulff_id (continuous_interp hK.continuous_logSupp hL.continuous_logSupp (1 / 2))
  have e : ∀ᵐ q ∂P.law, deficit (logChord (ExpLaw.single (expProj q)).law) K L =
      Real.log (chordInt q (wulff id (interp (logSupp K) (logSupp L) (1 / 2)))) / (q + 1) -
        (Real.log (chordInt q K) / (q + 1) + Real.log (chordInt q L) / (q + 1)) / 2 :=
    P.mem.mono fun q hq => by simp only [deficit, logChord_single, expProj_eq hq]
  have i1 := integrable_logChord P.mem hB
  have i2 := integrable_logChord P.mem hK
  have i3 := integrable_logChord P.mem hL
  have i4 : Integrable (fun q => (Real.log (chordInt q K) / (q + 1) + Real.log (chordInt q L) / (q + 1)) / 2) P.law :=
    (i2.add i3).div_const 2
  rw [integral_congr_ae e, integral_sub i1 i4, integral_div, integral_add i2 i3]
  rfl

lemma deficit_mix (P Q : ExpLaw) (t : Icc (0 : ℝ) 1) (hK : IsBody K) (hL : IsBody L) :
    deficit (logChord (P.mix Q t).law) K L =
      (1 - t) * deficit (logChord P.law) K L + t * deficit (logChord Q.law) K L := by
  rw [deficit_logChord _ hK hL, deficit_logChord P hK hL, deficit_logChord Q hK hL, ExpLaw.mix,
    integral_add_measure ((integrable_deficit P hK hL).smul_measure ENNReal.ofReal_ne_top)
      ((integrable_deficit Q hK hL).smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal (by linarith [t.2.2]), ENNReal.toReal_ofReal t.2.1, smul_eq_mul, smul_eq_mul]

section BrunnMinkowski

variable (hBM : ∀ q ∈ Icc (1 : ℝ) 3, LogBrunnMinkowski q)
include hBM

lemma nonempty_deficitValues (P : ExpLaw) (hκ : 0 ≤ κ) (hκ1 : κ < 1) : (deficitValues (logChord P.law) κ).Nonempty := by
  obtain ⟨_, ι, _, u, c, z, hP, hr, hz, rfl⟩ := nonempty_polygonValues (Φ := logChord P.law) hκ hκ1
  obtain ⟨L, hL, rL, hδ, -, -⟩ := (logFunctional_logChord P hBM).exists_pair hκ hP hr hz (lt_add_one _)
  exact ⟨_, _, _, ⟨hP.isBody, hL, fun θ φ => (hr θ φ).le, rL, hδ⟩, rfl⟩

lemma bestConst_eq_deficit (P : ExpLaw) (hκ : 0 ≤ κ) (hκ1 : κ < 1) :
    bestConst P κ = sInf (deficitValues (logChord P.law) κ) :=
  (threeInfima P hBM hκ hκ1).2.1

lemma deficit_nonneg (P : ExpLaw) (hK : IsBody K) (hL : IsBody L) : 0 ≤ deficit (logChord P.law) K L := by
  have h := (logFunctional_logChord P hBM).concave hK hL (t := 1 / 2) (by norm_num) (by norm_num)
  unfold deficit; linarith

lemma bestConst_nonneg (P : ExpLaw) (hκ : 0 ≤ κ) (hκ1 : κ < 1) : 0 ≤ bestConst P κ := by
  rw [bestConst_eq_deficit hBM P hκ hκ1]
  refine le_csInf (nonempty_deficitValues hBM P hκ hκ1) ?_
  rintro _ ⟨K, L, ⟨hK, hL, -, -, hδ⟩, rfl⟩
  have := deficit_nonneg hBM P hK hL
  positivity

/-- The midpoint estimate with the best constant. -/
theorem bestConst_mul_le (P : ExpLaw) (hκ : 0 ≤ κ) (hκ1 : κ < 1) (h : Admissible κ K L) :
    bestConst P κ * logDist K L ^ 2 ≤ 8 * deficit (logChord P.law) K L := by
  rw [bestConst_eq_deficit hBM P hκ hκ1, ← le_div_iff₀ (by have := h.2.2.2.2; positivity)]
  refine csInf_le ⟨0, ?_⟩ ⟨K, L, h, rfl⟩
  rintro _ ⟨K, L, ⟨hK, hL, -, -, hδ⟩, rfl⟩
  have := deficit_nonneg hBM P hK hL
  positivity

/-- A lower bound for all midpoint quotients is a lower bound for the best constant. -/
theorem le_bestConst (P : ExpLaw) (hκ : 0 ≤ κ) (hκ1 : κ < 1) {m : ℝ}
    (h : ∀ K L, Admissible κ K L → m * logDist K L ^ 2 ≤ 8 * deficit (logChord P.law) K L) : m ≤ bestConst P κ := by
  rw [bestConst_eq_deficit hBM P hκ hκ1]
  refine le_csInf (nonempty_deficitValues hBM P hκ hκ1) ?_
  rintro _ ⟨K, L, hA, rfl⟩
  rw [le_div_iff₀ (by have := hA.2.2.2.2; positivity)]
  exact h K L hA

/-- The best constant is a concave function of the law of the exponent. -/
theorem bestConst_concave (P Q : ExpLaw) (t : Icc (0 : ℝ) 1) (hκ : 0 ≤ κ) (hκ1 : κ < 1) :
    (1 - t) * bestConst P κ + t * bestConst Q κ ≤ bestConst (P.mix Q t) κ := by
  refine le_bestConst hBM _ hκ hκ1 fun K L h => ?_
  rw [deficit_mix P Q t h.1 h.2.1]
  have h1 := mul_le_mul_of_nonneg_left (bestConst_mul_le hBM P hκ hκ1 h) (by linarith [t.2.2] : (0 : ℝ) ≤ 1 - t)
  have h2 := mul_le_mul_of_nonneg_left (bestConst_mul_le hBM Q hκ hκ1 h) t.2.1
  linarith

/-- The best constant of a single exponent is an upper semicontinuous function of the exponent. -/
theorem upperSemicontinuous_bestConst (hκ : 0 ≤ κ) (hκ1 : κ < 1) :
    UpperSemicontinuous fun q => bestConst (ExpLaw.single q) κ := by
  have e : (fun q => bestConst (ExpLaw.single q) κ) = fun q => ⨅ p : {p : Set Plane × Set Plane // Admissible κ p.1 p.2},
      8 * deficit (logChord (ExpLaw.single q).law) p.1.1 p.1.2 / logDist p.1.1 p.1.2 ^ 2 := by
    funext q
    rw [bestConst_eq_deficit hBM _ hκ hκ1, iInf]
    congr 1
    ext r
    constructor
    · rintro ⟨K, L, h, rfl⟩; exact ⟨⟨(K, L), h⟩, rfl⟩
    · rintro ⟨⟨⟨K, L⟩, h⟩, rfl⟩; exact ⟨K, L, h, rfl⟩
  rw [e]
  refine upperSemicontinuous_ciInf (fun q => ⟨0, ?_⟩) fun p =>
    (((continuous_deficit_single p.2.1 p.2.2.1).const_mul 8).div_const _).upperSemicontinuous
  rintro _ ⟨p, rfl⟩
  have := deficit_nonneg hBM (ExpLaw.single q) p.2.1 p.2.2.1
  positivity

/-- The best constants of the single exponents are integrable. -/
theorem integrable_bestConst (P : ExpLaw) (hκ : 0 ≤ κ) (hκ1 : κ < 1) :
    Integrable (fun q => bestConst (ExpLaw.single (expProj q)) κ) P.law := by
  obtain ⟨_, K, L, h, -⟩ := nonempty_deficitValues hBM P hκ hκ1
  have hδ := h.2.2.2.2
  refine (((integrable_deficit P h.1 h.2.1).const_mul 8).div_const (logDist K L ^ 2)).mono'
    ((upperSemicontinuous_bestConst hBM hκ hκ1).measurable.comp continuous_expProj.measurable).aestronglyMeasurable
    (ae_of_all _ fun q => ?_)
  rw [Real.norm_of_nonneg (bestConst_nonneg hBM _ hκ hκ1), le_div_iff₀ (by positivity)]
  exact bestConst_mul_le hBM _ hκ hκ1 h

/-- The best constant of a law is at least the average of the best constants of the single exponents. -/
theorem integral_bestConst_le (P : ExpLaw) (hκ : 0 ≤ κ) (hκ1 : κ < 1) :
    ∫ q, bestConst (ExpLaw.single (expProj q)) κ ∂P.law ≤ bestConst P κ := by
  refine le_bestConst hBM _ hκ hκ1 fun K L h => ?_
  rw [deficit_logChord P h.1 h.2.1, ← integral_mul_const, ← integral_const_mul]
  exact integral_mono ((integrable_bestConst hBM P hκ hκ1).mul_const _) ((integrable_deficit P h.1 h.2.1).const_mul 8)
    fun q => bestConst_mul_le hBM _ hκ hκ1 h

end BrunnMinkowski

end InverseConstants
