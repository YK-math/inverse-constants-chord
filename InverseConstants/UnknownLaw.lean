/-
Copyright (c) 2026 YK-math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: YK-math
-/
module

public import InverseConstants.BoxHigh
public import InverseConstants.BoxCrit
public import InverseConstants.MeanExample

@[expose] public section

/-!
# An unknown law of the exponent

If the law of the exponent is not known, the normalized cone chord measure does not determine the body up to dilations. We give two
laws with the mean exponent `2` and two rectangles of different shape whose normalized cone chord measures for the two laws agree.
-/

open Set Filter Topology MeasureTheory
open scoped Pointwise

namespace InverseConstants

variable {p x t κ : ℝ}

/-! ### The normalized cone chord measures of rectangles -/

/-- The derivative of the averaged logarithm of the chord integrals of the rectangles. -/
noncomputable def boxSlope (P : ExpLaw) (x : ℝ) : ℝ := ∫ q, boxFun₁ (q - 1) x / boxFun (q - 1) x / (q - 1 + 2) ∂P.law

/-- The two normals of the rectangles. -/
noncomputable def boxNormals : Fin 2 → Dir := ![((0 : ℝ) : Dir), ((Real.pi / 2 : ℝ) : Dir)]

lemma wulff_boxNormals (a b : ℝ) : wulff boxNormals ![a, b] = Real.exp ((a + b) / 2) • box ((a - b) / 2) := by
  have h : ∀ t, box t = wulff boxNormals ![t, -t] := fun t => by
    ext x
    simp only [box, wulff, mem_ofPred_eq, Fin.forall_fin_two, boxNormals, Matrix.cons_val_zero, Matrix.cons_val_one, proj_coe,
      Real.cos_zero, Real.sin_zero, Real.cos_pi_div_two, Real.sin_pi_div_two, mul_one, mul_zero, add_zero, zero_add]
  rw [h, smul_wulff]
  congr 1
  funext i
  fin_cases i <;> simp <;> ring

lemma box_eq_wulff (t : ℝ) : box t = wulff boxNormals ![t, -t] := by
  rw [wulff_boxNormals]; simp

/-- The normalized cone chord measure of a rectangle is determined by one number. -/
lemma integral_cone_box (P : ExpLaw) (t : ℝ) {V : Dir → ℝ} (hV : Continuous V) :
    ∫ φ, V φ ∂P.cone (box t) = (V ((0 : ℝ) : Dir) + V ((Real.pi / 2 : ℝ) : Dir)) / 2 +
      (V ((0 : ℝ) : Dir) - V ((Real.pi / 2 : ℝ) : Dir)) * boxSlope P (2 * t) := by
  set v := V ((0 : ℝ) : Dir)
  set w := V ((Real.pi / 2 : ℝ) : Dir)
  have hK := isBody_box t
  rw [P.cone_eq hK]
  have h := hasDerivAt_logChord (u := boxNormals) (c := ![t, -t]) (V := V) P.mem continuous_of_discreteTopology
    continuous_of_discreteTopology hV (by rw [← box_eq_wulff]; exact hK)
  rw [← box_eq_wulff] at h
  set A := ∫ q, (q + 2) * Real.log 2 / (q + 1) ∂P.law
  have e : (fun s : ℝ => logChord P.law (wulff boxNormals fun i => (![t, -t] : Fin 2 → ℝ) i + s * V (boxNormals i))) =
      fun s => A + boxLog P (2 * t + (v - w) * s) + (v + w) / 2 * s := by
    funext s
    have : (fun i => (![t, -t] : Fin 2 → ℝ) i + s * V (boxNormals i)) = ![t + s * v, -t + s * w] := by
      funext i; fin_cases i <;> rfl
    rw [this, wulff_boxNormals, logChord_exp_smul P.mem (isBody_box _), logChord_box]
    congr 2
    · congr 1; ring
    · ring
  rw [e] at h
  have h1 : HasDerivAt (fun s : ℝ => 2 * t + (v - w) * s) (v - w) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (v - w)).const_add (2 * t)
  have h2 : HasDerivAt (boxLog P) (boxSlope P (2 * t)) (2 * t + (v - w) * 0) := by
    rw [mul_zero, add_zero]; exact hasDerivAt_boxLog P _
  have h3 := ((h2.comp (0 : ℝ) h1).const_add A).add ((hasDerivAt_id (0 : ℝ)).const_mul ((v + w) / 2))
  have h4 := h.unique h3
  rw [h4]; ring

/-- Rectangles with the same slope have the same normalized cone chord measure, also for different laws. -/
lemma cone_box_eq {P Q : ExpLaw} {s t : ℝ} (h : boxSlope P (2 * s) = boxSlope Q (2 * t)) : P.cone (box s) = Q.cone (box t) := by
  have p1 : IsProbabilityMeasure (P.cone (box s)) := by
    rw [P.cone_eq (isBody_box s)]; exact (isBody_box s).isProbabilityMeasure_coneChord P.mem
  have p2 : IsProbabilityMeasure (Q.cone (box t)) := by
    rw [Q.cone_eq (isBody_box t)]; exact (isBody_box t).isProbabilityMeasure_coneChord Q.mem
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  rw [integral_cone_box P s f.continuous, integral_cone_box Q t f.continuous, h]

/-! ### The sign of the slope -/

lemma profile_neg' (p s : ℝ) : profile p (-s) = profile p s := by simp only [profile, abs_neg]

lemma profile_lt {a b : ℝ} (hp : 0 < p) (h : |a| < |b|) : profile p b < profile p a := by
  have h1 : StrictAntiOn (profile p) (Ici 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici 0) (continuous_profile p).continuousOn fun s hs => ?_
    rw [interior_Ici] at hs
    have hs : 0 < s := hs
    rw [(hasDerivAt_profile hp.le s).deriv, profile₁, ite_eq_left hs.le]
    have : Real.exp (-((p + 2) / 2 * s)) < Real.exp (-(p / 2 * s)) := Real.exp_lt_exp.2 (by nlinarith)
    nlinarith
  have e : ∀ s, profile p s = profile p |s| := fun s => by simp only [profile, abs_abs]
  rw [e a, e b]
  exact h1 (abs_nonneg a) (abs_nonneg b) h

lemma tanhInt_eq (hp : p ∈ Icc (0 : ℝ) 2) (x : ℝ) :
    2 * tanhInt p x = ∫ u, Real.sinh u / Real.cosh u * (wt p u * (profile p (x + u) - profile p (x - u))) := by
  have h : tanhInt p x = ∫ u, -(Real.sinh u / Real.cosh u * (wt p u * profile p (x - u))) := by
    rw [tanhInt, ← integral_neg_eq_self]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    simp only [Real.sinh_neg, Real.cosh_neg, wt, ← sub_eq_add_neg]; ring
  have i := integrable_tanhInt hp x
  have i' : Integrable fun u => -(Real.sinh u / Real.cosh u * (wt p u * profile p (x - u))) := by
    refine i.comp_neg.congr (ae_of_all _ fun u => ?_)
    simp only [Real.sinh_neg, Real.cosh_neg, wt, ← sub_eq_add_neg]; ring
  rw [two_mul]
  nth_rewrite 2 [h]
  rw [tanhInt, ← integral_add i i']
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  ring

lemma tanhInt_zero (hp : p ∈ Icc (0 : ℝ) 2) : tanhInt p 0 = 0 := by
  have h := tanhInt_eq hp 0
  simp only [zero_add, zero_sub, profile_neg', sub_self, mul_zero, integral_zero] at h
  linarith

lemma tanhInt_neg (hp : p ∈ Ioc (0 : ℝ) 2) (hx : 0 < x) : tanhInt p x < 0 := by
  have hp' : p ∈ Icc (0 : ℝ) 2 := ⟨hp.1.le, hp.2⟩
  have key : ∀ u, u ≠ 0 → 0 < -(Real.sinh u / Real.cosh u * (wt p u * (profile p (x + u) - profile p (x - u)))) := fun u hu => by
    have hc := Real.cosh_pos u
    have hw := wt_pos p u
    rcases lt_or_gt_of_ne hu with h | h
    · have h1 : Real.sinh u / Real.cosh u < 0 := div_neg_of_neg_of_pos (Real.sinh_neg_iff.2 h) hc
      have h2 : profile p (x - u) < profile p (x + u) := profile_lt hp.1 (sq_lt_sq.1 (by nlinarith))
      exact neg_pos.2 (mul_neg_of_neg_of_pos h1 (mul_pos hw (sub_pos.2 h2)))
    · have h1 : 0 < Real.sinh u / Real.cosh u := div_pos (Real.sinh_pos_iff.2 h) hc
      have h2 : profile p (x + u) < profile p (x - u) := profile_lt hp.1 (sq_lt_sq.1 (by nlinarith))
      exact neg_pos.2 (mul_neg_of_pos_of_neg h1 (mul_neg_of_pos_of_neg hw (sub_neg.2 h2)))
  have hi : Integrable fun u => -(Real.sinh u / Real.cosh u * (wt p u * (profile p (x + u) - profile p (x - u)))) := by
    have i := integrable_tanhInt hp' x
    refine (i.add i.comp_neg).neg.congr (ae_of_all _ fun u => ?_)
    simp only [Pi.neg_apply, Pi.add_apply, Real.sinh_neg, Real.cosh_neg, wt, ← sub_eq_add_neg]; ring
  have h : 0 < ∫ u, -(Real.sinh u / Real.cosh u * (wt p u * (profile p (x + u) - profile p (x - u)))) := by
    refine (integral_pos_iff_support_of_nonneg (fun u => ?_) hi).2 ?_
    · rcases eq_or_ne u 0 with rfl | hu
      · simp
      · exact (key u hu).le
    · refine lt_of_lt_of_le ?_ (measure_mono (show Ioi (0 : ℝ) ⊆ _ from fun u hu => (key u (ne_of_gt hu)).ne'))
      simp
  rw [integral_neg, ← tanhInt_eq hp'] at h
  linarith

/-! ### The two laws -/

/-- The exponent `2`. -/
noncomputable def middleLaw : ExpLaw := ExpLaw.single ⟨2, by norm_num, by norm_num⟩

/-- The exponent `2` with the weight one half and the exponents `1` and `3` with the weight one quarter each. -/
noncomputable def spreadLaw : ExpLaw :=
  middleLaw.mix ((ExpLaw.single ⟨1, by norm_num, by norm_num⟩).mix (ExpLaw.single ⟨3, by norm_num, by norm_num⟩) halfWeight) halfWeight

lemma integral_mix_half (P Q : ExpLaw) {f : ℝ → ℝ} (hP : Integrable f P.law) (hQ : Integrable f Q.law) :
    ∫ q, f q ∂(P.mix Q halfWeight).law = (∫ q, f q ∂P.law + ∫ q, f q ∂Q.law) / 2 := by
  rw [ExpLaw.mix, integral_add_measure (hP.smul_measure ENNReal.ofReal_ne_top) (hQ.smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal (by norm_num [halfWeight]),
    ENNReal.toReal_ofReal (by norm_num [halfWeight])]
  simp only [halfWeight, smul_eq_mul]; ring

lemma integral_middleLaw : ∫ q, q ∂middleLaw.law = 2 := by rw [middleLaw, ExpLaw.single, integral_dirac]

lemma integral_spreadLaw : ∫ q, q ∂spreadLaw.law = 2 := by
  have i : ∀ P : ExpLaw, Integrable (fun x : ℝ => x) P.law := fun P => integrable_of_continuousOn P.mem continuousOn_id
  rw [spreadLaw, integral_mix_half _ _ (i _) (i _), integral_mix_half _ _ (i _) (i _), integral_middleLaw, ExpLaw.single, ExpLaw.single,
    integral_dirac, integral_dirac]
  norm_num

lemma boxSlope_middle (x : ℝ) : boxSlope middleLaw x = tanhInt 1 x / (6 * boxFun 1 x) := by
  rw [boxSlope, middleLaw, ExpLaw.single, integral_dirac]
  norm_num only
  rw [boxFun₁_eq (by norm_num)]
  ring

lemma boxSlope_spread (x : ℝ) : boxSlope spreadLaw x = boxSlope middleLaw x / 2 := by
  have h1 : boxFun₁ 0 x = 0 := by simp [boxFun₁, profile₁]
  have h3 : boxFun₁ 2 x = 0 := by rw [boxFun₁_eq (by norm_num)]; norm_num
  rw [boxSlope, spreadLaw, integral_mix_half _ _ (integrable_boxLog₁ _ x) (integrable_boxLog₁ _ x),
    integral_mix_half _ _ (integrable_boxLog₁ _ x) (integrable_boxLog₁ _ x), ExpLaw.single, ExpLaw.single, integral_dirac, integral_dirac,
    ← boxSlope]
  norm_num [h1, h3]

lemma continuous_boxSlope (P : ExpLaw) : Continuous (boxSlope P) :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_boxLog₁ P x).continuousAt

/-- For every rectangle that is not a square there is a rectangle between it and the square that has the same normalized cone chord
measure for the other law. -/
theorem exists_same_cone (ht : 0 < t) : ∃ s ∈ Ioo 0 t, middleLaw.cone (box s) = spreadLaw.cone (box t) := by
  have p1 : (1 : ℝ) ∈ Icc (0 : ℝ) 2 := by norm_num
  have h0 : boxSlope middleLaw (2 * 0) = 0 := by rw [boxSlope_middle, mul_zero, tanhInt_zero p1, zero_div]
  have h1 : boxSlope middleLaw (2 * t) < 0 := by
    rw [boxSlope_middle]
    exact div_neg_of_neg_of_pos (tanhInt_neg (by norm_num) (by linarith)) (mul_pos (by norm_num) (boxFun_pos p1 _))
  have hc : ContinuousOn (fun s => boxSlope middleLaw (2 * s)) (Icc 0 t) :=
    ((continuous_boxSlope _).comp (by fun_prop)).continuousOn
  obtain ⟨s, hs, e⟩ := intermediate_value_Ioo' ht.le hc (show boxSlope middleLaw (2 * t) / 2 ∈ Ioo _ _ from
    ⟨by linarith, by simp only [h0]; linarith⟩)
  exact ⟨s, hs, cone_box_eq (by rw [boxSlope_spread]; exact e)⟩

/-- **An unknown law of the exponent.** Two laws have the same mean exponent `2`, and in every class with a ratio smaller than
`1 / √2` there are two bodies of different shape such that the normalized cone chord measure of the first for the first law is the
normalized cone chord measure of the second for the second law. -/
theorem exists_unknown_law :
    ∃ P Q : ExpLaw, ∫ q, q ∂P.law = 2 ∧ ∫ q, q ∂Q.law = 2 ∧ ∀ κ, 0 < κ → κ < 1 / √2 →
      ∃ (K L : Set Plane) (η : Measure Dir), Admissible κ K L ∧ IsProbabilityMeasure η ∧
        IsFirstVariation P.law K η ∧ IsFirstVariation Q.law L η := by
  refine ⟨middleLaw, spreadLaw, integral_middleLaw, integral_spreadLaw, fun κ h0 h1 => ?_⟩
  have hx := (exp_logRatio h0 h1).2
  have ht : 0 < logRatio κ / 2 := by linarith
  obtain ⟨s, hs, e⟩ := exists_same_cone ht
  have b1 := isBody_box s
  have b2 := isBody_box (logRatio κ / 2)
  refine ⟨box s, box (logRatio κ / 2), middleLaw.cone (box s), ⟨b1, b2, round_box_of_le h0 h1 ?_, round_box_of_le h0 h1 ?_, ?_⟩, ?_,
    isFirstVariation_cone _ b1, e ▸ isFirstVariation_cone _ b2⟩
  · rw [abs_of_pos hs.1]; linarith [hs.2]
  · rw [abs_of_pos ht]; linarith
  · exact lt_of_lt_of_le (abs_pos.2 (by linarith [hs.2])) (le_logDist_box s _)
  · rw [middleLaw.cone_eq b1]; exact b1.isProbabilityMeasure_coneChord middleLaw.mem

end InverseConstants
