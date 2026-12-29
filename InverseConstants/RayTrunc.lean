/-
Copyright (c) 2026 YK-math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: YK-math
-/
module


public import InverseConstants.LargeEnergy

/-!
# The second differences of the integrals along the rays: the short and the long translations

The short translations are controlled by the areas of the slices, one by one. The long translations are controlled together, by the
Prékopa–Leindler inequality for the truncated densities.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal Pointwise

namespace InverseConstants

variable {ι : Type} [Fintype ι] {u : ι → Dir} {α c z v : ι → ℝ} {k e s t a N Q η y σ : ℝ} {d w w₁ w₂ : Plane} {K : Set Plane} {I : Set ℝ}

/-- The part of the integral along the ray for the long translations. -/
noncomputable def hiInt (e a : ℝ) (K : Set Plane) (w : Plane) : ℝ := ∫ x in Ioi a, rayDens e K w x

/-- The second difference of the integral along the ray. -/
noncomputable def rayDefect (e : ℝ) (u : ι → Dir) (c z : ι → ℝ) (w : Plane) (t : ℝ) : ℝ :=
  (2 * rayInt e (wulff u c) w - rayInt e (wulff u (lineC c z t)) w - rayInt e (wulff u (lineC c z (-t))) w) / t ^ 2

/-- The constant of the long translations. -/
noncomputable def hiConst (k s : ℝ) : ℝ := (512 * Real.log (4 / s)) ^ 2 / (s * k ^ 2 / 11)

lemma hiInt_nonneg (e a : ℝ) (K : Set Plane) (w : Plane) : 0 ≤ hiInt e a K w := integral_nonneg fun x => rayDens_nonneg _ _ _ x

lemma hiInt_eq (e a : ℝ) (K : Set Plane) (w : Plane) : hiInt e a K w = ∫ x, (Ioi a).indicator (rayDens e K w) x :=
  (integral_indicator measurableSet_Ioi).symm

/-- The inequality for the long translations. -/
lemma IsNet.hiInt_mul_le (hBM : LogBrunnMinkowski 1) (H : IsNet α u c) (z : ι → ℝ) (he : 0 < e) (hw : w ≠ 0) (a t : ℝ) :
    hiInt e a (wulff u (lineC c z t)) w * hiInt e a (wulff u (lineC c z (-t))) w ≤ hiInt e a (wulff u c) w ^ 2 := by
  have ind : ∀ (f : ℝ → ℝ), (∀ x, 0 ≤ f x) → ∀ x, 0 ≤ (Ioi a).indicator f x := fun f hf x => indicator_nonneg (fun x _ => hf x) x
  have bd : ∀ (f : ℝ → ℝ), (∀ x, 0 ≤ f x) → BddAbove (range f) → BddAbove (range ((Ioi a).indicator f)) := fun f hf ⟨B, hB⟩ =>
    ⟨B, by rintro _ ⟨x, rfl⟩; exact (indicator_le_self' (fun x _ => hf x) x).trans (hB ⟨x, rfl⟩)⟩
  have B0 := H.isBody
  have B1 := (H.congr (lineC c z t)).isBody
  have B2 := (H.congr (lineC c z (-t))).isBody
  have n : ∀ K, ∀ x, 0 ≤ rayDens e K w x := fun K => rayDens_nonneg e K w
  have li : ∀ {K}, IsBody K → ∫⁻ x, ENNReal.ofReal ((Ioi a).indicator (rayDens e K w) x) = ENNReal.ofReal (hiInt e a K w) := fun {K} hK => by
    rw [hiInt_eq]
    exact (ofReal_integral_eq_lintegral_ofReal ((hK.integrable_rayDens he hw).indicator measurableSet_Ioi) (ae_of_all _ (ind _ (n K)))).symm
  have pl := prekopaLeindler ((B1.measurable_rayDens e w).indicator measurableSet_Ioi) ((B2.measurable_rayDens e w).indicator measurableSet_Ioi)
    ((B0.measurable_rayDens e w).indicator measurableSet_Ioi) (ind _ (n _)) (ind _ (n _)) (ind _ (n _))
    (bd _ (n _) (B1.bddAbove_rayDens he hw)) (bd _ (n _) (B2.bddAbove_rayDens he hw)) fun x y => by
      by_cases hx : x ∈ Ioi a
      swap
      · rw [indicator_of_notMem hx, zero_mul]; exact sq_nonneg _
      by_cases hy : y ∈ Ioi a
      swap
      · rw [indicator_of_notMem hy, mul_zero]; exact sq_nonneg _
      have hm : (x + y) / 2 ∈ Ioi a := by
        rw [mem_Ioi] at hx hy ⊢; linarith
      rw [indicator_of_mem hx, indicator_of_mem hy, indicator_of_mem hm]
      set m := (x + y) / 2 with hm
      set ρ := (x - y) / 2 with hρ
      have e1 : Real.exp x • w = Real.exp ρ • (Real.exp m • w) := by rw [smul_smul, ← Real.exp_add]; congr 2; rw [hm, hρ]; ring
      have e2 : Real.exp y • w = Real.exp (-ρ) • (Real.exp m • w) := by rw [smul_smul, ← Real.exp_add]; congr 2; rw [hm, hρ]; ring
      have e3 : Real.exp (e * x) * Real.exp (e * y) = Real.exp (e * m) ^ 2 := by
        rw [← Real.exp_add, ← Real.exp_natCast_mul]; congr 1; rw [hm]; push_cast; ring
      set D := Real.exp m • w
      have V0 := covR_nonneg (wulff u c) D
      have b := H.sqrt_covR_le hBM t ρ D (z := z) (g := 0) (by linarith) (fun _ => by
        rw [mul_zero]
        exact Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (edgeLen_nonneg _) (proj_nonneg _ _)) (sq_nonneg _))
      have b' : ((covR (wulff u c) D - t ^ 2 * 0 / 4) ^ 2 / covR (wulff u c) D) ^ 2 = covR (wulff u c) D ^ 2 := by
        rcases V0.eq_or_lt with h | h
        · rw [← h]; simp
        · field_simp; ring
      rw [b'] at b
      simp only [rayDens]
      rw [e1, e2]
      calc _ = (Real.exp (e * x) * Real.exp (e * y)) * (covR (wulff u (lineC c z t)) (Real.exp ρ • D) *
            covR (wulff u (lineC c z (-t))) (Real.exp (-ρ) • D)) := by ring
        _ ≤ Real.exp (e * m) ^ 2 * covR (wulff u c) D ^ 2 := by
            rw [e3]; exact mul_le_mul_of_nonneg_left b (by positivity)
        _ = _ := by ring
  rw [li B1, li B2, li B0, ← ENNReal.ofReal_mul (hiInt_nonneg _ _ _ _), ← ENNReal.ofReal_pow (hiInt_nonneg _ _ _ _),
    ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)] at pl
  exact pl

lemma second_diff_ge {h p q : ℝ} (h0 : 0 ≤ h) (hp : 0 < p) (hq : 0 ≤ q) (H : p * q ≤ h ^ 2) : -((p - q) ^ 2 / p) ≤ 2 * h - p - q := by
  have h1 : √(p * q) ≤ h := Real.sqrt_le_iff.2 ⟨h0, H⟩
  rw [Real.sqrt_mul hp.le] at h1
  have e1 := Real.sq_sqrt hp.le
  have e2 := Real.sq_sqrt hq
  have s1 := Real.sqrt_pos.2 hp
  have s2 := Real.sqrt_nonneg q
  have h2 : (√p - √q) ^ 2 ≤ (p - q) ^ 2 / p := by
    rw [le_div_iff₀ hp]
    have e3 : p - q = (√p - √q) * (√p + √q) := by linear_combination -e1 + e2
    rw [e3, mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    nlinarith
  nlinarith

lemma integral_exp_Iic (he : 0 < e) (hs : 0 < s) (A : ℝ) : ∫ x in Iic (Real.log s), Real.exp (e * x) * A = s ^ e / e * A := by
  rw [← integral_exp_indicator he hs, integral_indicator measurableSet_Iic]

namespace NetData

variable [DecidableEq ι] (D : NetData α u c z k)

include D

lemma cut_line_vel (hv : ∀ i, |v i| ≤ 2) (hd : ‖d‖ ≤ k / 4) (ht : 16 * |t| ≤ 1) (i : ι) : proj (u i) d ≤ Real.exp (lineC c v t i) := by
  have hk := D.k_pos
  refine ((proj_le_norm _ d).trans hd).trans ?_
  have h1 : |t * v i| ≤ |t| * 2 := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hv i) (abs_nonneg _)
  have h2 : -(1 / 8) ≤ t * v i := by linarith [neg_abs_le (t * v i)]
  have h3 : 1 / 2 ≤ Real.exp (t * v i) := by linarith [Real.add_one_le_exp (t * v i)]
  rw [lineC, Real.exp_add]
  have := mul_le_mul (D.le_exp i) h3 (by norm_num) (Real.exp_pos _).le
  linarith

/-- The quadratic forms of the slices are below the second differences of the areas. -/
lemma cutForm_le_covDefect (hv : ∀ i, |v i| ≤ 2) (hd : ‖d‖ ≤ k / 4) (ht : 16 * |t| ≤ 1) (ht0 : t ≠ 0) :
    cutForm α u c v d t + cutForm α u c v d (-t) ≤ covDefect u c v d t := by
  rw [covDefect, le_div_iff₀ (by positivity), mul_comm]
  exact D.net.cutForm_le (fun i => (D.cut_lt hd i).le) (D.cut_line_vel hv hd ht) (D.cut_line_vel hv hd (t := -t) (by rwa [abs_neg])) ht0

lemma neg_le_covDefect (hv : ∀ i, |v i| ≤ 2) (hd : ‖d‖ ≤ k / 4) (ht : 16 * |t| ≤ 1) (ht0 : t ≠ 0) : -10000 ≤ covDefect u c v d t := by
  have h1 := D.net.neg_le_cutForm (fun i => (D.cut_lt hd i).le) (D.cut_line_vel hv hd ht) hv ht D.le D.exp_le
  have h2 := D.net.neg_le_cutForm (fun i => (D.cut_lt hd i).le) (D.cut_line_vel hv hd (t := -t) (by rwa [abs_neg])) hv (by rwa [abs_neg]) D.le D.exp_le
  linarith [D.cutForm_le_covDefect hv hd ht ht0]

lemma norm_line_le (hv : ∀ i, |v i| ≤ 2) (ht : 16 * |t| ≤ 1) : ∀ x ∈ wulff u (lineC c v t), ‖x‖ ≤ 2 := fun x hx => by
  have c0 : lineC c v 0 = c := by funext i; simp [lineC]
  have h := D.net.line_subset hv 0 t hx
  rw [c0, sub_zero] at h
  obtain ⟨y, hy, rfl⟩ := h
  have h2 := Real.abs_exp_sub_one_le (x := 2 * |t|) (by rw [abs_of_nonneg (by positivity)]; linarith)
  rw [abs_of_nonneg (a := 2 * |t|) (by positivity)] at h2
  have h3 : Real.exp (2 * |t|) ≤ 2 := by linarith [le_abs_self (Real.exp (2 * |t|) - 1)]
  change ‖Real.exp (2 * |t|) • y‖ ≤ _
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  calc _ ≤ 2 * (1 : ℝ) := mul_le_mul h3 (D.le y hy) (norm_nonneg _) (by norm_num)
    _ = 2 := mul_one 2

lemma ball_line (hv : ∀ i, |v i| ≤ 2) (ht : 16 * |t| ≤ 1) : Metric.closedBall 0 (k / 2) ⊆ wulff u (lineC c v t) := ball_half D.ball fun i => by
  have h1 : |t * v i| ≤ |t| * 2 := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hv i) (abs_nonneg _)
  have := neg_abs_le (t * v i)
  show c i ≤ c i + t * v i + 1 / 2
  linarith

/-- The size of the part for the long translations. -/
lemma le_hiInt (hv : ∀ i, |v i| ≤ 2) (ht : 16 * |t| ≤ 1) (he : 0 < e) (he1 : e ≤ 1) (hs : 0 < s) (hs1 : s ≤ 1) (hw : 1 ≤ ‖w‖) (hN : 4 * s * ‖w‖ ≤ k) :
    s * k ^ 2 / 11 ≤ hiInt e (Real.log s) (wulff u (lineC c v t)) w := by
  have hk := D.k_pos
  have B := (D.net.congr (lineC c v t)).isBody
  have hw0 : w ≠ 0 := by rw [← norm_pos_iff]; linarith
  have key : ∀ x ∈ Ioc (Real.log s) (Real.log s + 1 / 2), s * (3 * k ^ 2 / 16) ≤ rayDens e (wulff u (lineC c v t)) w x := fun x hx => by
    have h1 : Real.exp x ≤ 2 * s := by
      calc _ ≤ Real.exp (Real.log s + 1 / 2) := Real.exp_le_exp.2 hx.2
        _ = s * Real.exp (1 / 2) := by rw [Real.exp_add, Real.exp_log hs]
        _ ≤ s * 2 := by
          refine mul_le_mul_of_nonneg_left ?_ hs.le
          have h2 : Real.exp (1 / 2) ^ 2 ≤ 2 ^ 2 := by rw [← Real.exp_natCast_mul]; norm_num; linarith [Real.exp_one_lt_d9]
          exact le_of_sq_le_sq h2 (by norm_num)
        _ = _ := mul_comm _ _
    have h2 : s ≤ Real.exp (e * x) := by
      rw [← Real.log_le_iff_le_exp hs]
      have : Real.log s ≤ 0 := Real.log_nonpos hs.le hs1
      nlinarith [hx.1]
    have h3 := B.covR_ge (d := Real.exp x • w) (by positivity) (D.ball_line hv ht) (by
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      nlinarith [mul_le_mul_of_nonneg_right h1 (norm_nonneg w)])
    refine mul_le_mul h2 (le_trans ?_ h3) (by positivity) (Real.exp_pos _).le
    nlinarith [Real.pi_gt_three, sq_nonneg k]
  have I := B.integrable_rayDens he hw0
  calc s * k ^ 2 / 11 ≤ 1 / 2 * (s * (3 * k ^ 2 / 16)) := by nlinarith [mul_pos hs (pow_pos hk 2)]
    _ = ∫ _x in Ioc (Real.log s) (Real.log s + 1 / 2), s * (3 * k ^ 2 / 16) := by
      rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)]; ring
    _ ≤ ∫ x in Ioc (Real.log s) (Real.log s + 1 / 2), rayDens e (wulff u (lineC c v t)) w x :=
      setIntegral_mono_on (integrableOn_const (by simp)) I.integrableOn measurableSet_Ioc key
    _ ≤ _ := setIntegral_mono_set I.integrableOn (ae_of_all _ fun x => rayDens_nonneg _ _ _ _) (ae_of_all _ fun x hx => hx.1)

/-- The difference of the parts for the long translations. -/
lemma abs_hiInt_sub_le (hv : ∀ i, |v i| ≤ 2) (ht : 16 * |t| ≤ 1) (he : 0 < e) (he1 : e ≤ 1) (hs : 0 < s) (hs1 : s ≤ 1) (hw : 1 ≤ ‖w‖) :
    |hiInt e (Real.log s) (wulff u (lineC c v t)) w - hiInt e (Real.log s) (wulff u (lineC c v (-t))) w| ≤ 512 * Real.log (4 / s) * |t| := by
  have hw0 : w ≠ 0 := by rw [← norm_pos_iff]; linarith
  have ht' : 16 * |-t| ≤ 1 := by rwa [abs_neg]
  have B1 := (D.net.congr (lineC c v t)).isBody
  have B2 := (D.net.congr (lineC c v (-t))).isBody
  have I1 := B1.integrable_rayDens he hw0
  have I2 := B2.integrable_rayDens he hw0
  have l4 : Real.log s ≤ Real.log 4 := Real.log_le_log hs (by linarith)
  have iC : IntegrableOn (fun x => (Iic (Real.log 4)).indicator (fun _ => 512 * |t|) x) (Ioi (Real.log s)) := by
    refine IntegrableOn.integrable_indicator (integrableOn_const ?_) measurableSet_Iic
    rw [Measure.restrict_apply measurableSet_Iic, Iic_inter_Ioi]; simp
  rw [hiInt, hiInt, ← integral_sub I1.integrableOn I2.integrableOn, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (g := fun x => (Iic (Real.log 4)).indicator (fun _ => 512 * |t|) x) iC (ae_of_all _ fun x => ?_)).trans ?_
  · rw [Real.norm_eq_abs, rayDens, rayDens, ← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _)]
    by_cases h : x ∈ Iic (Real.log 4)
    · rw [indicator_of_mem h]
      have h1 : Real.exp (e * x) ≤ 4 := by
        rw [← Real.le_log_iff_exp_le (by norm_num)]
        have h : x ≤ Real.log 4 := h
        have l0 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
        nlinarith
      have h2 := D.net.covR_line_sub_le hv (s := -t) (t := t) (by linarith [abs_nonneg (-t)]) (by linarith [abs_nonneg t]) (Real.exp x • w)
      have h3 : |t - -t| = 2 * |t| := by rw [show t - -t = 2 * t by ring, abs_mul, abs_two]
      rw [h3] at h2
      have h4 := mul_le_mul_of_nonneg_right D.volume_le (abs_nonneg t)
      calc _ ≤ 4 * (128 * |t|) := mul_le_mul h1 (h2.trans (by linarith)) (abs_nonneg _) (by norm_num)
        _ = _ := by ring
    · rw [indicator_of_notMem h]
      rw [mem_Iic, not_le, Real.log_lt_iff_lt_exp (by norm_num)] at h
      have hn : 2 * 2 < ‖Real.exp x • w‖ := by
        rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]; nlinarith [Real.exp_pos x]
      rw [B1.covR_eq_zero (D.norm_line_le hv ht) hn, B2.covR_eq_zero (D.norm_line_le hv ht') hn]; simp
  · rw [setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic, setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioc,
      ENNReal.toReal_ofReal (by linarith), Real.log_div (by norm_num) hs.ne']
    exact le_of_eq (by ring)

/-- **The long translations.** -/
lemma hiInt_defect (hBM : LogBrunnMinkowski 1) (hv : ∀ i, |v i| ≤ 2) (ht : 16 * |t| ≤ 1) (ht0 : t ≠ 0) (he : 0 < e) (he1 : e ≤ 1) (hs : 0 < s) (hs1 : s ≤ 1)
    (hw : 1 ≤ ‖w‖) (hN : 4 * s * ‖w‖ ≤ k) : -hiConst k s ≤ (2 * hiInt e (Real.log s) (wulff u c) w -
      hiInt e (Real.log s) (wulff u (lineC c v t)) w - hiInt e (Real.log s) (wulff u (lineC c v (-t))) w) / t ^ 2 := by
  have hk := D.k_pos
  have hw0 : w ≠ 0 := by rw [← norm_pos_iff]; linarith
  have h1 := D.le_hiInt hv ht he he1 hs hs1 hw hN
  have h2 := D.abs_hiInt_sub_le hv ht he he1 hs hs1 hw
  have h3 := D.net.hiInt_mul_le hBM v he hw0 (Real.log s) t
  set p := hiInt e (Real.log s) (wulff u (lineC c v t)) w
  set q := hiInt e (Real.log s) (wulff u (lineC c v (-t))) w with hq
  have c0 : 0 < s * k ^ 2 / 11 := by positivity
  have h4 := second_diff_ge (hiInt_nonneg _ _ _ _) (c0.trans_le h1) (hiInt_nonneg _ _ _ _) h3
  rw [le_div_iff₀ (by positivity)]
  refine le_trans ?_ h4
  rw [neg_mul, neg_le_neg_iff, hiConst, div_mul_eq_mul_div]
  refine div_le_div₀ (by positivity) ?_ c0 h1
  rw [← sq_abs, ← sq_abs t, ← mul_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) h2 2

/-- The two parts of the second difference. -/
lemma rayDefect_ge (hBM : LogBrunnMinkowski 1) (hv : ∀ i, |v i| ≤ 2) (ht : 16 * |t| ≤ 1) (ht0 : t ≠ 0) (he : 0 < e) (he1 : e ≤ 1) (hs : 0 < s) (hs1 : s ≤ 1)
    (hw : 1 ≤ ‖w‖) (hN : 4 * s * ‖w‖ ≤ k) : IntegrableOn (fun x => Real.exp (e * x) * covDefect u c v (Real.exp x • w) t) (Iic (Real.log s)) ∧
      (∫ x in Iic (Real.log s), Real.exp (e * x) * covDefect u c v (Real.exp x • w) t) - hiConst k s ≤ rayDefect e u c v w t := by
  have hw0 : w ≠ 0 := by rw [← norm_pos_iff]; linarith
  have I0 := D.net.isBody.integrable_rayDens he hw0
  have I1 := (D.net.congr (lineC c v t)).isBody.integrable_rayDens he hw0
  have I2 := (D.net.congr (lineC c v (-t))).isBody.integrable_rayDens he hw0
  have eq : (fun x => Real.exp (e * x) * covDefect u c v (Real.exp x • w) t) = fun x => (2 * rayDens e (wulff u c) w x -
      rayDens e (wulff u (lineC c v t)) w x - rayDens e (wulff u (lineC c v (-t))) w x) / t ^ 2 := by
    funext x; simp only [covDefect, rayDens]; ring
  have I3 : Integrable fun x => 2 * rayDens e (wulff u c) w x - rayDens e (wulff u (lineC c v t)) w x := (I0.const_mul 2).sub I1
  refine ⟨by rw [eq]; exact ((I3.sub I2).div_const _).integrableOn, ?_⟩
  have h := D.hiInt_defect hBM hv ht ht0 he he1 hs hs1 hw hN
  have sp : ∀ {K}, Integrable (rayDens e K w) → rayInt e K w = (∫ x in Iic (Real.log s), rayDens e K w x) + hiInt e (Real.log s) K w := fun {K} hK => by
    have := integral_add_compl (measurableSet_Iic (a := Real.log s)) hK
    rw [compl_Iic] at this
    exact this.symm
  rw [eq, integral_div, integral_sub I3.integrableOn I2.integrableOn, integral_sub (I0.const_mul 2).integrableOn I1.integrableOn,
    MeasureTheory.integral_const_mul, rayDefect, sp I0, sp I1, sp I2]
  have : ∀ a0 a1 a2 b0 b1 b2 T : ℝ, (2 * (a0 + b0) - (a1 + b1) - (a2 + b2)) / T = (2 * a0 - a1 - a2) / T + (2 * b0 - b1 - b2) / T := by
    intros; ring
  rw [this]; linarith

/-- The uniform lower bound. -/
lemma neg_le_rayDefect (hBM : LogBrunnMinkowski 1) (hv : ∀ i, |v i| ≤ 2) (ht : 16 * |t| ≤ 1) (ht0 : t ≠ 0) (he : 0 < e) (he1 : e ≤ 1) (hs : 0 < s) (hs1 : s ≤ 1)
    (hw : 1 ≤ ‖w‖) (hN : 4 * s * ‖w‖ ≤ k) : -(s ^ e / e * 10000 + hiConst k s) ≤ rayDefect e u c v w t := by
  obtain ⟨i, h⟩ := D.rayDefect_ge hBM hv ht ht0 he he1 hs hs1 hw hN
  have := setIntegral_mono_on ((integrableOn_exp_mul_Iic he (Real.log s)).mul_const (-10000)) i measurableSet_Iic fun x (hx : x ≤ Real.log s) =>
    mul_le_mul_of_nonneg_left (D.neg_le_covDefect (d := Real.exp x • w) hv (by
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      have := (Real.le_log_iff_exp_le hs).1 hx
      nlinarith [norm_nonneg w]) ht ht0) (Real.exp_pos (e * x)).le
  rw [integral_exp_Iic he hs] at this
  linarith

/-- **The second differences of the integrals along two rays.** -/
theorem eventually_rayDefect (hBM : LogBrunnMinkowski 1) (hv : ∀ i, |v i| ≤ 2) (he : 0 < e) (he1 : e ≤ 1) (hs : 0 < s) (hs1 : s ≤ 1)
    (h1 : 1 ≤ ‖w₁‖) (h1' : 4 * s * ‖w₁‖ ≤ k) (h2 : 1 ≤ ‖w₂‖) (h2' : 4 * s * ‖w₂‖ ≤ k)
    (h : ∀ r, 0 < r → r ≤ s → ∀ η > 0, ∀ᶠ t in 𝓝[≠] (0 : ℝ), Q - η ≤ (covDefect u c v (r • w₁) t + covDefect u c v (r • w₂) t) / 2) (hη : 0 < η) :
    ∀ᶠ t in 𝓝[≠] (0 : ℝ), s ^ e / e * Q - hiConst k s - η ≤ (rayDefect e u c v w₁ t + rayDefect e u c v w₂ t) / 2 := by
  have iE := integrableOn_exp_mul_Iic he (Real.log s)
  have ds : ∀ {w : Plane} {x : ℝ}, 4 * s * ‖w‖ ≤ k → x ≤ Real.log s → ‖Real.exp x • w‖ ≤ k / 4 := fun {w x} hw hx => by
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    have := (Real.le_log_iff_exp_le hs).1 hx
    nlinarith [norm_nonneg w]
  have key := eventually_integral_ge (μ := volume.restrict (Iic (Real.log s))) (l := 𝓝[≠] (0 : ℝ))
    (f := fun t x => (Real.exp (e * x) * covDefect u c v (Real.exp x • w₁) t + Real.exp (e * x) * covDefect u c v (Real.exp x • w₂) t) / 2)
    (g := fun x => Real.exp (e * x) * Q) (B := fun x => Real.exp (e * x) * 10000) ?_ (iE.mul_const _) (iE.mul_const _) ?_ ?_ hη
  · filter_upwards [key, eventually_small, self_mem_nhdsWithin] with t ht a1 (a2 : t ≠ 0)
    obtain ⟨i1, b1⟩ := D.rayDefect_ge hBM hv a1 a2 he he1 hs hs1 h1 h1'
    obtain ⟨i2, b2⟩ := D.rayDefect_ge hBM hv a1 a2 he he1 hs hs1 h2 h2'
    rw [integral_exp_Iic he hs, integral_div, integral_add i1 i2] at ht
    linarith
  · filter_upwards [eventually_small, self_mem_nhdsWithin] with t a1 (a2 : t ≠ 0)
    exact ((D.rayDefect_ge hBM hv a1 a2 he he1 hs hs1 h1 h1').1.add (D.rayDefect_ge hBM hv a1 a2 he he1 hs hs1 h2 h2').1).div_const _
  · filter_upwards [eventually_small, self_mem_nhdsWithin] with t a1 (a2 : t ≠ 0)
    filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx
    have b1 := D.neg_le_covDefect hv (ds h1' hx) a1 a2
    have b2 := D.neg_le_covDefect hv (ds h2' hx) a1 a2
    nlinarith [Real.exp_pos (e * x)]
  · filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx η' hη'
    filter_upwards [h (Real.exp x) (Real.exp_pos _) ((Real.le_log_iff_exp_le hs).1 hx) (η' / Real.exp (e * x)) (by positivity)] with t ht
    have := mul_le_mul_of_nonneg_left ht (Real.exp_pos (e * x)).le
    rw [mul_sub, mul_div_cancel₀ _ (Real.exp_pos _).ne'] at this
    linarith

end NetData

/-- The part of the weight on the set of the directions with a gain. -/
noncomputable def seenW (y e σ : ℝ) (I : Set ℝ) (r : ℝ) : ℝ := wQ y e r * ((I.indicator 1 r + I.indicator 1 (σ * r)) / 2)

lemma ind_mem (I : Set ℝ) (r : ℝ) : 0 ≤ I.indicator (1 : ℝ → ℝ) r ∧ I.indicator (1 : ℝ → ℝ) r ≤ 1 := by
  by_cases h : r ∈ I <;> simp [h]

lemma seenW_nonneg (r : ℝ) : 0 ≤ seenW y e σ I r := mul_nonneg wQ_nonneg (by linarith [(ind_mem I r).1, (ind_mem I (σ * r)).1])

lemma seenW_le (r : ℝ) : seenW y e σ I r ≤ wQ y e r := mul_le_of_le_one_right wQ_nonneg (by linarith [(ind_mem I r).2, (ind_mem I (σ * r)).2])

lemma measurable_seenW (hy : 0 < y) (hI : MeasurableSet I) : Measurable (seenW y e σ I) := by
  have : Measurable (I.indicator (1 : ℝ → ℝ)) := measurable_one.indicator hI
  exact (continuous_wQ hy).measurable.mul ((this.add (this.comp (by fun_prop))).div_const _)

lemma integral_seenW {X : ℝ → ℝ} (hy : 0 < y) (hI : MeasurableSet I) (hσ : σ = 1 ∨ σ = -1) (hX : Integrable fun r => wQ y e r * X r) :
    ∫ r, seenW y e σ I r * X r = ∫ r in I, wQ y e r * ((X r + X (σ * r)) / 2) := by
  have i1 : Integrable fun r => I.indicator (fun r => wQ y e r * X r / 2) r := (hX.div_const 2).indicator hI
  have hX' : Integrable fun r => wQ y e r * X (σ * r) := by
    rcases hσ with rfl | rfl
    · simpa using hX
    · have := hX.comp_neg
      simpa [wQ_neg] using this
  have i2 : Integrable fun r => I.indicator (fun r => wQ y e r * X (σ * r) / 2) r := (hX'.div_const 2).indicator hI
  have i3 : Integrable fun r => I.indicator (fun r => wQ y e r * X (σ * r) / 2) (σ * r) := by
    rcases hσ with rfl | rfl
    · simpa using i2
    · simpa using i2.comp_neg
  have e1 : ∫ r, I.indicator (fun r => wQ y e r * X (σ * r) / 2) (σ * r) = ∫ r, I.indicator (fun r => wQ y e r * X (σ * r) / 2) r := by
    rcases hσ with rfl | rfl
    · simp
    · simpa using integral_neg_eq_self (fun r => I.indicator (fun r => wQ y e r * X (-1 * r) / 2) r) volume
  have e2 : ∀ r, seenW y e σ I r * X r = I.indicator (fun r => wQ y e r * X r / 2) r + I.indicator (fun r => wQ y e r * X (σ * r) / 2) (σ * r) := fun r => by
    have h1 : wQ y e (σ * r) * X (σ * (σ * r)) = wQ y e r * X r := by rcases hσ with rfl | rfl <;> simp [wQ_neg]
    have h2 : ∀ (f : ℝ → ℝ) x, I.indicator f x = I.indicator 1 x * f x := fun f x => by by_cases h : x ∈ I <;> simp [h]
    rw [h2 (fun r => wQ y e r * X r / 2), h2 (fun r => wQ y e r * X (σ * r) / 2), h1, seenW]; ring
  simp only [e2]
  rw [integral_add i1 i3, e1, ← integral_add i1 i2, ← integral_indicator hI]
  refine integral_congr_ae (ae_of_all _ fun r => ?_)
  by_cases h : r ∈ I
  · simp only [indicator_of_mem h]; ring
  · simp only [indicator_of_notMem h, add_zero]

/-- **The gain on a set of directions.** -/
theorem NetData.eventually_seenW [DecidableEq ι] (D : NetData α u c z k) (hBM : LogBrunnMinkowski 1) (hv : ∀ i, |v i| ≤ 2) (he : 0 < e) (he1 : e < 1)
    (hs : 0 < s) (hs1 : s ≤ 1) (hy : 0 < y) (hI : MeasurableSet I) (hσ : σ = 1 ∨ σ = -1) (hN : ∀ r ∈ I, 4 * s * ‖rayP r‖ ≤ k)
    (h : ∀ r ∈ I, ∀ x, 0 < x → x ≤ s → ∀ η > 0, ∀ᶠ t in 𝓝[≠] (0 : ℝ),
      Q - η ≤ (covDefect u c v (x • rayP r) t + covDefect u c v (x • rayP (σ * r)) t) / 2) (hη : 0 < η) :
    ∀ᶠ t in 𝓝[≠] (0 : ℝ), (s ^ e / e * Q - hiConst k s) * (∫ r in I, wQ y e r) - η ≤
      (2 * (∫ r, seenW y e σ I r * rayInt e (wulff u c) (rayP r)) - (∫ r, seenW y e σ I r * rayInt e (wulff u (lineC c v t)) (rayP r)) -
        ∫ r, seenW y e σ I r * rayInt e (wulff u (lineC c v (-t))) (rayP r)) / t ^ 2 := by
  have iy := integrable_wQ (w := y) hy he1
  have nσ : ∀ r, ‖rayP (σ * r)‖ = ‖rayP r‖ := fun r => by rcases hσ with rfl | rfl <;> simp [norm_rayP]
  have J : ∀ t, Integrable fun r => wQ y e r * rayInt e (wulff u (lineC c v t)) (rayP r) := fun t => integrable_wQ_rayInt (D.net.congr _).isBody hy he he1
  have J0 : Integrable fun r => wQ y e r * rayInt e (wulff u c) (rayP r) := integrable_wQ_rayInt D.net.isBody hy he he1
  have JX : ∀ t, Integrable fun r => wQ y e r * rayDefect e u c v (rayP r) t := fun t => by
    refine ((((J0.const_mul 2).sub (J t)).sub (J (-t))).div_const (t ^ 2)).congr (ae_of_all _ fun r => ?_)
    simp only [Pi.sub_apply, rayDefect]; ring
  have JX' : ∀ t, Integrable fun r => wQ y e r * rayDefect e u c v (rayP (σ * r)) t := fun t => by
    rcases hσ with rfl | rfl
    · simpa using JX t
    · have := (JX t).comp_neg
      simpa [wQ_neg] using this
  have key := eventually_integral_ge (μ := volume.restrict I) (l := 𝓝[≠] (0 : ℝ))
    (f := fun t r => wQ y e r * ((rayDefect e u c v (rayP r) t + rayDefect e u c v (rayP (σ * r)) t) / 2))
    (g := fun r => wQ y e r * (s ^ e / e * Q - hiConst k s)) (B := fun r => wQ y e r * (s ^ e / e * 10000 + hiConst k s)) ?_
    (iy.mul_const _).integrableOn (iy.mul_const _).integrableOn ?_ ?_ hη
  · filter_upwards [key] with t ht
    rw [MeasureTheory.integral_mul_const, ← integral_seenW (X := fun r => rayDefect e u c v (rayP r) t) hy hI hσ (JX t)] at ht
    have S : ∀ X : ℝ → ℝ, Integrable (fun r => wQ y e r * X r) → Integrable fun r => seenW y e σ I r * X r := fun X hX => by
      have m : Measurable fun r => (I.indicator (1 : ℝ → ℝ) r + I.indicator 1 (σ * r)) / 2 := by
        have : Measurable (I.indicator (1 : ℝ → ℝ)) := measurable_one.indicator hI
        exact (this.add (this.comp (by fun_prop))).div_const _
      refine (hX.bdd_mul (c := 1) m.aestronglyMeasurable (ae_of_all _ fun r => ?_)).congr (ae_of_all _ fun r => ?_)
      · rw [Real.norm_of_nonneg (by linarith [(ind_mem I r).1, (ind_mem I (σ * r)).1])]
        linarith [(ind_mem I r).2, (ind_mem I (σ * r)).2]
      · simp only [seenW]; ring
    have e1 : ∫ r, seenW y e σ I r * rayDefect e u c v (rayP r) t = (2 * (∫ r, seenW y e σ I r * rayInt e (wulff u c) (rayP r)) -
        (∫ r, seenW y e σ I r * rayInt e (wulff u (lineC c v t)) (rayP r)) - ∫ r, seenW y e σ I r * rayInt e (wulff u (lineC c v (-t))) (rayP r)) / t ^ 2 := by
      have i1 := (S _ J0).const_mul 2
      have i2 : Integrable fun r => 2 * (seenW y e σ I r * rayInt e (wulff u c) (rayP r)) - seenW y e σ I r * rayInt e (wulff u (lineC c v t)) (rayP r) :=
        i1.sub (S _ (J t))
      rw [← MeasureTheory.integral_const_mul, ← integral_sub i1 (S _ (J t)), ← integral_sub i2 (S _ (J (-t))), ← integral_div]
      refine integral_congr_ae (ae_of_all _ fun r => ?_)
      simp only [rayDefect]; ring
    rw [← e1, mul_comm (_ - _) (∫ r in I, _)]
    exact ht
  · exact Eventually.of_forall fun t => (((JX t).add (JX' t)).div_const 2).integrableOn.congr (ae_of_all _ fun r => by
      simp only [Pi.add_apply]; ring)
  · filter_upwards [eventually_small, self_mem_nhdsWithin] with t a1 (a2 : t ≠ 0)
    filter_upwards [ae_restrict_mem hI] with r hr
    have b1 := D.neg_le_rayDefect hBM hv a1 a2 he he1.le hs hs1 (one_le_norm_rayP r) (hN r hr)
    have b2 := D.neg_le_rayDefect hBM hv a1 a2 he he1.le hs hs1 (one_le_norm_rayP (σ * r)) (by rw [nσ]; exact hN r hr)
    rw [← mul_neg]
    exact mul_le_mul_of_nonneg_left (by linarith) wQ_nonneg
  · filter_upwards [ae_restrict_mem hI] with r hr η' hη'
    have q0 : 0 < wQ y e r := Real.rpow_pos_of_pos (Real.sqrt_pos.2 (wQ_arg_pos hy r)) _
    filter_upwards [D.eventually_rayDefect hBM hv he he1.le hs hs1 (one_le_norm_rayP r) (hN r hr) (one_le_norm_rayP (σ * r)) (by rw [nσ]; exact hN r hr)
      (h r hr) (show 0 < η' / wQ y e r by positivity)] with t ht
    have := mul_le_mul_of_nonneg_left ht q0.le
    rwa [mul_sub, mul_div_cancel₀ _ q0.ne'] at this

end InverseConstants
