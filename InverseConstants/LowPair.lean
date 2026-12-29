/-
Copyright (c) 2026 YK-math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: YK-math
-/
module

public import InverseConstants.LowPert

/-!
# The truncated energy of the square

The second difference of the energy of the square with the truncated kernel is bounded above by the coefficient of the lower end.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace InverseConstants

variable {a b m M t e θ H k : ℝ} {v w d : Plane}

/-- The double integral of a nonnegative kernel. -/
lemma lintegral_pair_eq_dbl {g : Plane → ℝ} {A : Set Plane} (hm : Measurable g) (h0 : ∀ v, 0 ≤ g v) (hk : 0 ≤ k)
    (hg : ∀ v, |g v| ≤ k * ‖v‖ ^ ((5 / 2 : ℝ) - 3)) (hA : MeasurableSet A) (hA4 : ∀ y ∈ A, ‖y‖ ≤ 4) :
    ∫⁻ x in A, ∫⁻ y in A, ENNReal.ofReal (g (x - y)) = ENNReal.ofReal (dbl g A) := by
  have h1 : ∀ x ∈ A, ∫⁻ y in A, ENNReal.ofReal (g (x - y)) = ENNReal.ofReal (pot g A x) := fun x hx =>
    (ofReal_integral_eq_lintegral_ofReal (integrableOn_pot hm hg hA hA4 (hA4 x hx)) (ae_of_all _ fun y => h0 _)).symm
  rw [setLIntegral_congr_fun hA h1, dbl,
    ofReal_integral_eq_lintegral_ofReal (integrableOn_pot' hm hg hk hA hA4 hA hA4) (ae_of_all _ fun x => integral_nonneg fun y => h0 _)]

lemma dbl_nonneg {g : Plane → ℝ} (h0 : ∀ v, 0 ≤ g v) (A : Set Plane) : 0 ≤ dbl g A :=
  integral_nonneg fun x => integral_nonneg fun y => h0 _

/-- The distribution of the differences of the square. -/
noncomputable def sqCov (d : Plane) : ℝ≥0∞ := ENNReal.ofReal (2 - |d 0|) * ENNReal.ofReal (2 - |d 1|)

lemma measurable_sqCov : Measurable sqCov := by unfold sqCov; fun_prop

lemma sqCov_second (ht : |t| ≤ 1 / 2) (hd : ‖d‖ ≤ 1) :
    2 * sqCov d ≤ sqCov (stretch t d) + sqCov (stretch (-t) d) + ENNReal.ofReal (8 * t ^ 2 * ‖d‖) := by
  have h0 : |d 0| ≤ ‖d‖ := PiLp.norm_apply_le d 0
  have h1 : |d 1| ≤ ‖d‖ := PiLp.norm_apply_le d 1
  set u := |d 0| with hu
  set w := |d 1| with hw
  have u0 : 0 ≤ u := abs_nonneg _
  have w0 : 0 ≤ w := abs_nonneg _
  have E := Real.exp_pos t
  have E' := Real.exp_pos (-t)
  have hE : ∀ s : ℝ, |s| ≤ 1 / 2 → Real.exp s ≤ 2 := fun s hs => by
    have := (abs_le.1 (abs_exp_sub_one_le (t := s) (by linarith))).2; linarith
  have E2 := hE t ht
  have E2' := hE (-t) (by rwa [abs_neg])
  have hEE : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
  have hc : Real.exp t + Real.exp (-t) ≤ 2 + 2 * t ^ 2 := by
    have := (cosh_sub_one_bd (x := t) (by linarith)).2
    rw [Real.cosh_eq] at this; linarith
  have a1 : |(stretch t d) 0| = Real.exp t * u := by rw [stretch_zero_apply, abs_mul, abs_of_pos E]
  have a2 : |(stretch t d) 1| = Real.exp (-t) * w := by rw [stretch_one_apply, abs_mul, abs_of_pos E']
  have a3 : |(stretch (-t) d) 0| = Real.exp (-t) * u := by rw [stretch_zero_apply, abs_mul, abs_of_pos E']
  have a4 : |(stretch (-t) d) 1| = Real.exp t * w := by rw [stretch_one_apply, neg_neg, abs_mul, abs_of_pos E]
  unfold sqCov
  rw [a1, a2, a3, a4]
  have b1 : 0 ≤ 2 - Real.exp t * u := by nlinarith
  have b2 : 0 ≤ 2 - Real.exp (-t) * w := by nlinarith
  have b3 : 0 ≤ 2 - Real.exp (-t) * u := by nlinarith
  have b4 : 0 ≤ 2 - Real.exp t * w := by nlinarith
  rw [← hu, ← hw, ← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul b1, ← ENNReal.ofReal_mul b3,
    ← ENNReal.ofReal_add (mul_nonneg b1 b2) (mul_nonneg b3 b4), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  have two : ∀ x : ℝ, 2 * ENNReal.ofReal x = ENNReal.ofReal (2 * x) := fun x => by rw [ENNReal.ofReal_mul (by norm_num)]; simp
  rw [two]
  refine ENNReal.ofReal_le_ofReal ?_
  have e1 : (2 - Real.exp t * u) * (2 - Real.exp (-t) * w) + (2 - Real.exp (-t) * u) * (2 - Real.exp t * w) =
      8 - 2 * (u + w) * (Real.exp t + Real.exp (-t)) + 2 * (u * w) := by linear_combination 2 * (u * w) * hEE
  rw [e1]
  have k1 : 2 * (u + w) * (Real.exp t + Real.exp (-t)) ≤ 2 * (u + w) * (2 + 2 * t ^ 2) := mul_le_mul_of_nonneg_left hc (by positivity)
  have k2 : (u + w) * t ^ 2 ≤ 2 * ‖d‖ * t ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg t)
  nlinarith

/-- The energy of the part cut off over the square. -/
noncomputable def lowW (e θ a b t : ℝ) : ℝ≥0∞ := ∫⁻ x in unitSq, ∫⁻ y in unitSq, ENNReal.ofReal (lowRes e θ a b (stretch t (x - y)))

/-- **The second difference of the part cut off.** -/
lemma lowW_second (hθ : 0 < θ) (hθ1 : θ ≤ 1) (he : 0 < e) (he1 : e ≤ 1) (F : Frm a b 1 m M) (hθm : θ ≤ m ^ 2) (ht : |t| ≤ 1 / 8) :
    2 * lowW e θ a b 0 ≤ lowW e θ a b t + lowW e θ a b (-t) +
      ENNReal.ofReal (8 * t ^ 2 * (θ ^ (1 / 4 : ℝ) * m ^ (-(5 / 2) : ℝ) * ballInt (3 / 2))) := by
  have mw := measurable_lowRes hθ hθ1 he he1 F
  have mw' : Measurable fun d => ENNReal.ofReal (lowRes e θ a b d) := mw.ennreal_ofReal
  have mt : ∀ t, Measurable fun d : Plane => sqCov (stretch t d) := fun t => measurable_sqCov.comp (continuous_stretch t).measurable
  have mm : ∀ t, Measurable fun d : Plane => sqCov (stretch t d) * ENNReal.ofReal (lowRes e θ a b d) := fun t => (mt t).mul mw'
  have mz : Measurable fun d : Plane => sqCov d * ENNReal.ofReal (lowRes e θ a b d) := measurable_sqCov.mul mw'
  have h1 : ∀ t, lowW e θ a b t = ∫⁻ d, sqCov (stretch (-t) d) * ENNReal.ofReal (lowRes e θ a b d) := fun t => by
    rw [lowW, lintegral_unitSq_pair (φ := fun v => ENNReal.ofReal (lowRes e θ a b (stretch t v))) (mw'.comp (continuous_stretch t).measurable),
      ← (measurePreserving_stretch t).lintegral_comp (mm (-t))]
    refine lintegral_congr fun d => ?_
    rw [stretch_neg_stretch]; rfl
  have h0 : ∀ d : Plane, stretch (-0) d = d := fun d => by ext i; fin_cases i <;> simp
  rw [h1, h1, h1, neg_neg]
  simp only [h0]
  rw [← lintegral_const_mul _ mz, ← lintegral_add_left (mm (-t))]
  have k1 := mul_le_mul_right (lintegral_norm_lowRes_le hθ hθ1 he he1 F (by nlinarith [sq_nonneg m])) (ENNReal.ofReal (8 * t ^ 2))
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← ENNReal.ofReal_mul (by positivity)] at k1
  refine le_trans ?_ (add_le_add le_rfl k1)
  have mp : Measurable fun d : Plane => sqCov (stretch (-t) d) * ENNReal.ofReal (lowRes e θ a b d) + sqCov (stretch t d) * ENNReal.ofReal (lowRes e θ a b d) := (mm (-t)).add (mm t)
  rw [← lintegral_add_left mp]
  refine lintegral_mono fun d => ?_
  by_cases hd : lowRes e θ a b d = 0
  · simp [hd]
  have hd1 := norm_le_of_lowRes_ne (κ := 1) he1 F (by linarith) zero_le_one hd
  have := mul_le_mul_left (sqCov_second (t := t) (by linarith) hd1) (ENNReal.ofReal (lowRes e θ a b d))
  simp only [Pi.add_apply]
  calc 2 * (sqCov d * ENNReal.ofReal (lowRes e θ a b d)) = 2 * sqCov d * ENNReal.ofReal (lowRes e θ a b d) := by ring
    _ ≤ _ := this
    _ = _ := by
      rw [ENNReal.ofReal_mul (p := ‖d‖) (norm_nonneg _), ENNReal.ofReal_mul (p := 8 * t ^ 2) (by positivity)]; ring

set_option maxHeartbeats 1000000 in
-- the double integrals are unfolded several times
/-- The splitting of the energy. -/
lemma lowEn_split (hθ : 0 < θ) (hθ1 : θ ≤ 1) (he : 0 < e) (he1 : e ≤ 1) (F : Frm a b 1 m M) (ht : |t| ≤ 1 / 8) :
    lowEn e a b t = ENNReal.ofReal (dbl (fun v => lowKer e θ a b (stretch t v)) unitSq) + lowW e θ a b t := by
  have K := ker_lowKer hθ hθ1 he he1 F
  have hC := kerConst_nonneg (k := 2 / θ ^ 2) (by positivity) F
  have h4 : ∀ y ∈ unitSq, ‖y‖ ≤ 4 := fun y hy => (norm_le_of_unitSq hy).trans (by norm_num)
  have ms := (continuous_stretch t).measurable
  have mf : Measurable fun v => lowKer e θ a b (stretch t v) := K.meas.comp ms
  have bd : ∀ v, |lowKer e θ a b (stretch t v)| ≤ 2 * kerConst (2 / θ ^ 2) m M * ‖v‖ ^ ((5 / 2 : ℝ) - 3) := fun v => by
    have h1 := K.abs_stretch_sub_le hC ht v
    have h2 := K.abs_le v
    have h3 := abs_add_le (lowKer e θ a b (stretch t v) - lowKer e θ a b v) (lowKer e θ a b v)
    rw [sub_add_cancel] at h3
    have h4 : 0 ≤ ‖v‖ ^ ((5 / 2 : ℝ) - 3) := Real.rpow_nonneg (norm_nonneg _) _
    have h5 : 8 * kerConst (2 / θ ^ 2) m M * |t| * ‖v‖ ^ ((5 / 2 : ℝ) - 3) ≤ kerConst (2 / θ ^ 2) m M * ‖v‖ ^ ((5 / 2 : ℝ) - 3) :=
      mul_le_mul_of_nonneg_right (by nlinarith) h4
    linarith
  rw [← lintegral_pair_eq_dbl mf (fun v => lowKer_nonneg hθ he1 _ _ _) (by positivity) bd measurableSet_unitSq h4, lowEn, lowW]
  have m2 : Measurable fun p : Plane × Plane => ENNReal.ofReal (lowKer e θ a b (stretch t (p.1 - p.2))) :=
    (mf.comp (measurable_fst.sub measurable_snd)).ennreal_ofReal
  rw [← lintegral_add_left m2.lintegral_prod_right']
  refine lintegral_congr fun x => ?_
  have m3 : Measurable fun y => ENNReal.ofReal (lowKer e θ a b (stretch t (x - y))) := m2.comp measurable_prodMk_left
  simp only
  rw [← lintegral_add_left m3]
  refine lintegral_congr fun y => ?_
  rw [← ENNReal.ofReal_add (lowKer_nonneg hθ he1 _ _ _) (lowRes_nonneg _ _ _ _ _), lowKer_add_lowRes hθ he1 F]

/-- **The second difference of the truncated energy over the square.** -/
theorem dbl_lowKer_square (hθ : 0 < θ) (hθ1 : θ ≤ 1) (he : 0 < e) (he1 : e ≤ 1) (F : Frm a b 1 m M) (hθm : θ ≤ m ^ 2)
    (hab : 1 + b ^ 2 ≤ a ^ 2) (hH : a ≤ H) (ht0 : 0 ≤ t) (ht : t ≤ 1 / 8) :
    dbl (sdiff (lowKer e θ a b) t) unitSq ≤ 8 * Real.pi / a * t ^ 2 * (-(2 * dMinus H) + 4 * e + 6 * t + 4 * (a + |b| + 1) * e) +
      8 * t ^ 2 * (θ ^ (1 / 4 : ℝ) * m ^ (-(5 / 2) : ℝ) * ballInt (3 / 2)) := by
  have hat : |t| ≤ 1 / 8 := by rwa [abs_of_nonneg ht0]
  have hat' : |(-t)| ≤ 1 / 8 := by rwa [abs_neg]
  have hm := F.hm
  have K := ker_lowKer hθ hθ1 he he1 F
  have hC := kerConst_nonneg (k := 2 / θ ^ 2) (by positivity) F
  have h4 : ∀ y ∈ unitSq, ‖y‖ ≤ 4 := fun y hy => (norm_le_of_unitSq hy).trans (by norm_num)
  have B := ballInt_nonneg (3 / 2)
  rw [dbl_sdiff K hC hat measurableSet_unitSq h4]
  have h1 := lowEn_second he he1 F.ha hab hH ht0 ht
  have nn : ∀ t, 0 ≤ dbl (fun v => lowKer e θ a b (stretch t v)) unitSq := fun t => dbl_nonneg (fun v => lowKer_nonneg hθ he1 _ _ _) _
  have key : ∀ t, |t| ≤ 1 / 8 → lowW e θ a b t ≠ ∞ ∧ (lowEn e a b t).toReal = dbl (fun v => lowKer e θ a b (stretch t v)) unitSq + (lowW e θ a b t).toReal := fun t ht => by
    have s := lowEn_split hθ hθ1 he he1 F ht
    have f := (lowEn_real he he1 F.ha hab t).1
    have fw : lowW e θ a b t ≠ ∞ := fun h => f (by rw [s, h, add_top])
    refine ⟨fw, ?_⟩
    rw [s, ENNReal.toReal_add ENNReal.ofReal_ne_top fw, ENNReal.toReal_ofReal (nn t)]
  obtain ⟨f1, e1⟩ := key t hat
  obtain ⟨f2, e2⟩ := key (-t) hat'
  obtain ⟨f3, e3⟩ := key 0 (by norm_num)
  have s0 : (fun v => lowKer e θ a b (stretch 0 v)) = lowKer e θ a b := by
    funext v; congr 1; ext i; fin_cases i <;> simp
  rw [s0] at e3
  rw [e1, e2, e3] at h1
  have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨f1, f2⟩, ENNReal.ofReal_ne_top⟩) (lowW_second hθ hθ1 he he1 F hθm hat)
  rw [ENNReal.toReal_mul, ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨f1, f2⟩) ENNReal.ofReal_ne_top, ENNReal.toReal_add f1 f2,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofNat] at h2
  linarith

end InverseConstants
