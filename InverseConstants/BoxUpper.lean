/-
Copyright (c) 2026 YK-math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: YK-math
-/
module

public import InverseConstants.BoxDeriv
public import InverseConstants.OneExponentBound
public import InverseConstants.LawSeparation
public import InverseConstants.NetDefect

@[expose] public section

/-!
# The common test with rectangles

For every law of the exponent the best constant is at most the average of the second variations at the rectangle that uses the whole
ratio. The same pair of rectangles serves all exponents.
-/

open Set Filter Topology MeasureTheory

namespace InverseConstants

variable {p x t κ : ℝ}

/-! ### Continuity in the exponent -/

lemma continuousOn_integral_wt {f : ℝ → ℝ → ℝ} (hf : ∀ s, ContinuousOn (fun p => f p s) (Icc 0 2)) (hf' : ∀ p, Continuous (f p))
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ p ∈ Icc (0 : ℝ) 2, ∀ s, |f p s| ≤ C * profile p s) (x : ℝ) :
    ContinuousOn (fun p => ∫ u, wt p u * f p (x + u)) (Icc 0 2) := by
  refine continuousOn_of_dominated (bound := fun u => C * (Real.exp |x| * Real.exp (-|u|)))
    (fun p hp => ((continuous_wt p).mul ((hf' p).comp (by fun_prop))).aestronglyMeasurable) (fun p hp => ae_of_all _ fun u => ?_)
    ((integrable_exp_neg_abs.const_mul _).const_mul _) (ae_of_all _ fun u => ?_)
  · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (wt_pos p u)]
    calc wt p u * |f p (x + u)| ≤ wt p u * (C * Real.exp (-(p / 2 * |x + u|))) :=
          mul_le_mul_of_nonneg_left ((h p hp _).trans (mul_le_mul_of_nonneg_left (profile_le hp.1 _) hC)) (wt_pos p u).le
      _ = C * (wt p u * Real.exp (-(p / 2 * |x + u|))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (wt_mul_exp_le hp x u) hC
  · refine ContinuousOn.mul (Continuous.continuousOn ?_) (hf _)
    unfold wt
    exact continuous_const.rpow (by fun_prop) fun _ => Or.inl (two_cosh_pos u).ne'

lemma continuousOn_boxFun (x : ℝ) : ContinuousOn (fun p => boxFun p x) (Icc 0 2) :=
  continuousOn_integral_wt (f := profile) (fun s => by
    unfold profile
    refine ContinuousOn.sub (by fun_prop) (ContinuousOn.mul (ContinuousOn.div (by fun_prop) (by fun_prop) fun p hp => ?_) (by fun_prop))
    linarith [hp.1]) continuous_profile one_pos.le (fun _ hp => abs_profile_le hp) x

lemma continuousOn_boxFun₁ (x : ℝ) : ContinuousOn (fun p => boxFun₁ p x) (Icc 0 2) :=
  continuousOn_integral_wt (f := profile₁) (fun s => by
    unfold profile₁
    split_ifs <;> fun_prop) continuous_profile₁ two_pos.le
    (fun p hp s => (abs_profile₁_le hp s).trans (mul_le_mul_of_nonneg_right hp.2 (profile_pos hp s).le)) x

lemma continuousOn_boxFun₂ (x : ℝ) : ContinuousOn (fun p => boxFun₂ p x) (Icc 0 2) :=
  continuousOn_integral_wt (f := profile₂) (fun s => by unfold profile₂; fun_prop) continuous_profile₂ (by norm_num : (0 : ℝ) ≤ 4)
    (fun p hp s => (abs_profile₂_le hp s).trans (mul_le_mul_of_nonneg_right (by linarith [hp.2]) (profile_pos hp s).le)) x

lemma mapsTo_sub_one : MapsTo (fun q : ℝ => q - 1) (Icc 1 3) (Icc 0 2) := fun q hq =>
  ⟨by linarith [hq.1], by linarith [hq.2]⟩

lemma continuousOn_boxCurv (x : ℝ) : ContinuousOn (fun p => boxCurv p x) (Icc 0 2) := by
  have h : ∀ p ∈ Icc (0 : ℝ) 2, boxFun p x ≠ 0 := fun p hp => (boxFun_pos hp x).ne'
  unfold boxCurv
  exact ((continuousOn_const.div (by fun_prop) fun p hp => by linarith [hp.1]).mul
    ((((continuousOn_boxFun₁ x).div (continuousOn_boxFun x) h).pow 2).sub ((continuousOn_boxFun₂ x).div (continuousOn_boxFun x) h)))

lemma integrable_boxCurv (P : ExpLaw) (x : ℝ) : Integrable (fun q => boxCurv (q - 1) x) P.law :=
  integrable_of_continuousOn P.mem ((continuousOn_boxCurv x).comp (by fun_prop) mapsTo_sub_one)

/-- The averaged second variation at the rectangles. -/
noncomputable def boxAvg (P : ExpLaw) (x : ℝ) : ℝ := ∫ q, boxCurv (q - 1) x ∂P.law

/-- The averaged logarithm of the chord integrals of the rectangles, without the constant. -/
noncomputable def boxLog (P : ExpLaw) (x : ℝ) : ℝ := ∫ q, Real.log (boxFun (q - 1) x) / (q - 1 + 2) ∂P.law

lemma integrable_boxLog (P : ExpLaw) (x : ℝ) : Integrable (fun q => Real.log (boxFun (q - 1) x) / (q - 1 + 2)) P.law := by
  have h : ContinuousOn (fun p => Real.log (boxFun p x) / (p + 2)) (Icc 0 2) :=
    ((continuousOn_boxFun x).log fun p hp => (boxFun_pos hp x).ne').div (by fun_prop) fun p hp => by linarith [hp.1]
  exact integrable_of_continuousOn P.mem (h.comp (by fun_prop) mapsTo_sub_one)

lemma integrable_boxLog₁ (P : ExpLaw) (x : ℝ) :
    Integrable (fun q => boxFun₁ (q - 1) x / boxFun (q - 1) x / (q - 1 + 2)) P.law := by
  have h : ContinuousOn (fun p => boxFun₁ p x / boxFun p x / (p + 2)) (Icc 0 2) :=
    ((continuousOn_boxFun₁ x).div (continuousOn_boxFun x) fun p hp => (boxFun_pos hp x).ne').div (by fun_prop) fun p hp => by
      linarith [hp.1]
  exact integrable_of_continuousOn P.mem (h.comp (by fun_prop) mapsTo_sub_one)

/-- Differentiation of an average over the exponent. -/
lemma hasDerivAt_average (P : ExpLaw) {f f' : ℝ → ℝ → ℝ} {C : ℝ} (hf : ∀ p ∈ Icc (0 : ℝ) 2, ∀ x, HasDerivAt (f p) (f' p x) x)
    (i : ∀ x, Integrable (fun q => f (q - 1) x) P.law) (i' : ∀ x, Integrable (fun q => f' (q - 1) x) P.law)
    (h : ∀ p ∈ Icc (0 : ℝ) 2, ∀ x, |f' p x| ≤ C) (x : ℝ) :
    HasDerivAt (fun x => ∫ q, f (q - 1) x ∂P.law) (∫ q, f' (q - 1) x ∂P.law) x :=
  (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F' := fun x q => f' (q - 1) x) (bound := fun _ => C)
    (Metric.ball_mem_nhds x one_pos) (Eventually.of_forall fun y => (i y).aestronglyMeasurable) (i x) (i' x).aestronglyMeasurable
    (P.mem.mono fun _ hq y _ => h _ (mapsTo_sub_one hq) y) (integrable_const C)
    (P.mem.mono fun _ hq y _ => hf _ (mapsTo_sub_one hq) y)).2

lemma abs_boxLog₁_le (hp : p ∈ Icc (0 : ℝ) 2) (x : ℝ) : |boxFun₁ p x / boxFun p x / (p + 2)| ≤ 2 := by
  have h := boxFun_pos hp x
  have h1 : |boxFun₁ p x / boxFun p x| ≤ p := by
    rw [abs_div, abs_of_pos h, div_le_iff₀ h]; exact abs_boxFun₁_le hp x
  rw [abs_div, abs_of_pos (by linarith [hp.1] : 0 < p + 2), div_le_iff₀ (by linarith [hp.1])]
  linarith [hp.1]

lemma hasDerivAt_boxLog (P : ExpLaw) (x : ℝ) :
    HasDerivAt (boxLog P) (∫ q, boxFun₁ (q - 1) x / boxFun (q - 1) x / (q - 1 + 2) ∂P.law) x :=
  hasDerivAt_average P (f := fun p x => Real.log (boxFun p x) / (p + 2)) (f' := fun p x => boxFun₁ p x / boxFun p x / (p + 2))
    (fun _ hp => hasDerivAt_log_boxFun hp) (integrable_boxLog P) (integrable_boxLog₁ P) (fun _ hp => abs_boxLog₁_le hp) x

lemma hasDerivAt_boxLog₁ (P : ExpLaw) (x : ℝ) :
    HasDerivAt (fun x => ∫ q, boxFun₁ (q - 1) x / boxFun (q - 1) x / (q - 1 + 2) ∂P.law) (-(boxAvg P x) / 4) x := by
  have h := hasDerivAt_average P (C := 4) (f := fun p x => boxFun₁ p x / boxFun p x / (p + 2)) (f' := fun p x => -(boxCurv p x) / 4)
    (fun _ hp => hasDerivAt_log_boxFun₁ hp) (integrable_boxLog₁ P) (fun x => (integrable_boxCurv P x).neg.div_const 4)
    (fun p hp x => by
      have := abs_boxCurv_le hp x
      rw [abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      linarith [hp.2]) x
  refine h.congr_deriv ?_
  rw [integral_div, integral_neg, boxAvg]

lemma logChord_box (P : ExpLaw) (t : ℝ) :
    logChord P.law (box t) = ∫ q, (q + 2) * Real.log 2 / (q + 1) ∂P.law + boxLog P (2 * t) := by
  have i : Integrable (fun q : ℝ => (q + 2) * Real.log 2 / (q + 1)) P.law :=
    integrable_of_continuousOn P.mem (ContinuousOn.div (by fun_prop) (by fun_prop) fun q hq => by linarith [hq.1])
  rw [logChord, boxLog, ← integral_add i (integrable_boxLog P _)]
  refine integral_congr_ae (P.mem.mono fun q hq => ?_)
  simp only
  rw [chordInt_box hq.1, Real.log_mul (by positivity) (boxFun_pos (mapsTo_sub_one hq) _).ne', Real.log_rpow two_pos, add_div,
    show q - 1 + 2 = q + 1 by ring]

/-! ### The pairs of rectangles -/

lemma supp_box_zero (t : ℝ) : supp (box t) ((0 : ℝ) : Dir) = Real.exp t := by
  rw [box_eq]; exact supp_stretched_zero one_le_two t

lemma supp_box_half (t : ℝ) : supp (box t) ((Real.pi / 2 : ℝ) : Dir) = Real.exp (-t) := by
  rw [box_eq]; exact supp_stretched_half one_le_two t

lemma le_logDist_box (s t : ℝ) : |t - s| ≤ logDist (box s) (box t) := by
  have hK := isBody_box s
  have hL := isBody_box t
  have h1 := le_halfOsc_dir (hL.continuous_logSupp.sub hK.continuous_logSupp) ((Real.pi / 2 : ℝ) : Dir) ((0 : ℝ) : Dir)
  have h2 := le_halfOsc_dir (hL.continuous_logSupp.sub hK.continuous_logSupp) ((0 : ℝ) : Dir) ((Real.pi / 2 : ℝ) : Dir)
  have e : logDist (box s) (box t) = halfOsc (logSupp (box t) - logSupp (box s)) := rfl
  rw [← e] at h1 h2
  simp only [Pi.sub_apply, logSupp, supp_box_zero, supp_box_half, Real.log_exp] at h1 h2
  exact abs_le.2 ⟨by linarith, by linarith⟩

lemma midpoint_box_subset (s t : ℝ) : wulff id (interp (logSupp (box s)) (logSupp (box t)) (1 / 2)) ⊆ box ((s + t) / 2) := fun x hx => by
  have h0 := hx ((0 : ℝ) : Dir)
  have h1 := hx ((Real.pi / 2 : ℝ) : Dir)
  simp only [id_eq] at h0 h1
  rw [interp, logSupp, logSupp, supp_box_zero, supp_box_zero, Real.log_exp, Real.log_exp, proj_coe] at h0
  rw [interp, logSupp, logSupp, supp_box_half, supp_box_half, Real.log_exp, Real.log_exp, proj_coe] at h1
  refine ⟨?_, ?_⟩
  · refine le_trans (by simp) (h0.trans (le_of_eq ?_)); congr 1; ring
  · refine le_trans (by simp) (h1.trans (le_of_eq ?_)); congr 1; ring

lemma norm_sq_box_le {y : Plane} (hy : y ∈ box t) : ‖y‖ ^ 2 ≤ Real.exp (2 * |t|) + Real.exp (-(2 * |t|)) := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs]
  have h0 := pow_le_pow_left₀ (abs_nonneg _) hy.1 2
  have h1 := pow_le_pow_left₀ (abs_nonneg _) hy.2 2
  rw [← Real.exp_natCast_mul] at h0 h1
  push_cast at h0 h1
  rcases abs_cases t with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e]
  · refine (add_le_add h0 h1).trans (le_of_eq ?_); ring_nf
  · refine (add_le_add h0 h1).trans (le_of_eq ?_); ring_nf

lemma closedBall_subset_box (t : ℝ) : Metric.closedBall 0 (Real.exp (-|t|)) ⊆ box t := by
  rw [box_eq]
  exact closedBall_subset_stretched (closedBall_subset_cutSquare one_le_two (by norm_num)) t

/-- The ratio of a rectangle. -/
lemma round_box (hκ : 0 ≤ κ) (h : κ ^ 2 * (Real.exp (4 * |t|) + 1) ≤ 1) : Round κ (box t) := fun θ φ => by
  have hK := isBody_box t
  have e : Real.exp (2 * |t|) + Real.exp (-(2 * |t|)) = Real.exp (-(2 * |t|)) * (Real.exp (4 * |t|) + 1) := by
    rw [mul_add, ← Real.exp_add]; ring_nf
  have h1 : κ * supp (box t) θ ≤ Real.exp (-|t|) := by
    obtain ⟨y, hy, he⟩ := hK.exists_supp_eq θ
    have h2 : supp (box t) θ ≤ ‖y‖ := he.symm ▸ proj_le_norm θ y
    refine (mul_le_mul_of_nonneg_left h2 hκ).trans (abs_le_of_sq_le_sq ?_ (Real.exp_pos _).le |>.trans' (le_abs_self _))
    calc (κ * ‖y‖) ^ 2 = κ ^ 2 * ‖y‖ ^ 2 := by ring
      _ ≤ κ ^ 2 * (Real.exp (2 * |t|) + Real.exp (-(2 * |t|))) := mul_le_mul_of_nonneg_left (norm_sq_box_le hy) (sq_nonneg _)
      _ = κ ^ 2 * (Real.exp (4 * |t|) + 1) * Real.exp (-(2 * |t|)) := by rw [e]; ring
      _ ≤ 1 * Real.exp (-(2 * |t|)) := mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
      _ = Real.exp (-|t|) ^ 2 := by rw [← Real.exp_natCast_mul]; push_cast; ring_nf
  exact h1.trans (hK.le_supp (Real.exp_pos _).le (closedBall_subset_box t) φ)

/-- The logarithmic ratio of the sides of the most elongated rectangle of the class. -/
noncomputable def logRatio (κ : ℝ) : ℝ := Real.log (κ⁻¹ ^ 2 - 1) / 2

lemma exp_logRatio (hκ : 0 < κ) (h : κ < 1 / √2) : Real.exp (2 * logRatio κ) = κ⁻¹ ^ 2 - 1 ∧ 0 < logRatio κ := by
  have h2 : κ ^ 2 < 1 / 2 := by
    calc κ ^ 2 < (1 / √2) ^ 2 := pow_lt_pow_left₀ h hκ.le two_ne_zero
      _ = 1 / 2 := by rw [div_pow, Real.sq_sqrt two_pos.le]; norm_num
  have h3 : 2 < κ⁻¹ ^ 2 := by
    rw [inv_pow, lt_inv_comm₀ two_pos (by positivity)]; linarith
  constructor
  · rw [logRatio, mul_div_cancel₀ _ two_ne_zero, Real.exp_log (by linarith)]
  · exact div_pos (Real.log_pos (by linarith)) two_pos

lemma round_box_of_le (hκ : 0 < κ) (h : κ < 1 / √2) (ht : 2 * |t| ≤ logRatio κ) : Round κ (box t) := by
  refine round_box hκ.le ?_
  have h1 : Real.exp (4 * |t|) ≤ κ⁻¹ ^ 2 - 1 := by
    rw [← (exp_logRatio hκ h).1]; exact Real.exp_le_exp.2 (by linarith)
  calc κ ^ 2 * (Real.exp (4 * |t|) + 1) ≤ κ ^ 2 * κ⁻¹ ^ 2 := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    _ = 1 := by rw [← mul_pow, mul_inv_cancel₀ hκ.ne', one_pow]

/-- **The common test.** For every law of the exponent the best constant is at most the average of the second variations at the most
elongated rectangle of the class. -/
theorem bestConst_le_boxAvg (hBM : ∀ q ∈ Icc (1 : ℝ) 3, LogBrunnMinkowski q) (P : ExpLaw) (hκ : 0 < κ) (h : κ < 1 / √2) :
    bestConst P κ ≤ boxAvg P (logRatio κ) := by
  obtain ⟨-, hx⟩ := exp_logRatio hκ h
  set x := logRatio κ with hxdef
  have hκ1 : κ < 1 := h.trans_le (by rw [div_le_one (by positivity)]; exact Real.one_le_sqrt.2 one_le_two)
  have d1 : ∀ s, HasDerivAt (fun s => boxLog P (x + s)) (∫ q, boxFun₁ (q - 1) (x + s) / boxFun (q - 1) (x + s) / (q - 1 + 2) ∂P.law) s :=
    fun s => (hasDerivAt_boxLog P (x + s)).comp_const_add x s
  have d2 : HasDerivAt (deriv fun s => boxLog P (x + s)) (-(boxAvg P x) / 4) 0 := by
    have e : (deriv fun s => boxLog P (x + s)) =
        fun s => ∫ q, boxFun₁ (q - 1) (x + s) / boxFun (q - 1) (x + s) / (q - 1 + 2) ∂P.law := funext fun s => (d1 s).deriv
    rw [e]
    have := (hasDerivAt_boxLog₁ P (x + 0)).comp_const_add x 0
    rwa [add_zero] at this
  have ht : TwiceDiffAt (fun s => boxLog P (x + s)) 0 :=
    twiceDiffAt_of_deriv (Eventually.of_forall fun s => (d1 s).differentiableAt) d2.differentiableAt
  have h1 := (tendsto_midpoint ht).const_mul 4
  rw [iteratedDeriv_two, d2.deriv, show 4 * -(-(boxAvg P x) / 4) = boxAvg P x by ring] at h1
  refine ge_of_tendsto (h1.mono_left (nhdsWithin_mono 0 (show Iio (0 : ℝ) ⊆ {0}ᶜ from fun s hs => ne_of_lt hs))) ?_
  filter_upwards [Ioo_mem_nhdsLT (show -(2 * x) < 0 by linarith)] with s hs
  have hK := isBody_box (x / 2)
  have hL := isBody_box ((x + s) / 2)
  have hd := le_logDist_box (x / 2) ((x + s) / 2)
  rw [show (x + s) / 2 - x / 2 = s / 2 by ring, abs_div, abs_of_neg hs.2, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hd
  have hA : Admissible κ (box (x / 2)) (box ((x + s) / 2)) := by
    refine ⟨hK, hL, round_box_of_le hκ h ?_, round_box_of_le hκ h ?_, by linarith [hs.2]⟩
    · rw [abs_of_pos (by linarith)]; linarith
    · rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have : |x + s| ≤ x := abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
      linarith
  have h2 := bestConst_mul_le hBM P hκ.le hκ1 hA
  have h3 : deficit (logChord P.law) (box (x / 2)) (box ((x + s) / 2)) ≤ boxLog P (x + s / 2) - (boxLog P (x + 0) + boxLog P (x + s)) / 2 := by
    have := logChord_mono P.mem (isBody_interp hK hL (1 / 2)) (isBody_box _) (midpoint_box_subset (x / 2) ((x + s) / 2))
    rw [deficit]
    rw [logChord_box P (x / 2), logChord_box P ((x + s) / 2)]
    rw [logChord_box P _] at this
    rw [show 2 * ((x / 2 + (x + s) / 2) / 2) = x + s / 2 by ring] at this
    rw [show 2 * (x / 2) = x + 0 by ring, show 2 * ((x + s) / 2) = x + s by ring]
    linarith
  have h4 : bestConst P κ * (-s / 2) ^ 2 ≤ bestConst P κ * logDist (box (x / 2)) (box ((x + s) / 2)) ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith [hs.2]) hd 2) (bestConst_nonneg hBM P hκ.le hκ1)
  have hs2 : 0 < s ^ 2 := sq_pos_of_neg hs.2
  rw [← mul_div_assoc, le_div_iff₀ hs2]
  linarith

end InverseConstants
