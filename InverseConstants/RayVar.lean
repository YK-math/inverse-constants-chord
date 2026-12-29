/-
Copyright (c) 2026 YK-math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: YK-math
-/
module

public import InverseConstants.RayCut

/-!
# The variance of the first derivatives over the directions
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal Pointwise

namespace InverseConstants

variable {ι : Type} [Fintype ι] {u : ι → Dir} {α c z : ι → ℝ} {k s S e : ℝ} {w w' d d' : Plane} {K : Set Plane}

/-! ### The areas of the intersections -/

lemma IsBody.cov_add_le (hK : IsBody K) (d d' : Plane) : cov K d + cov K (d' - d) ≤ cov K d' + volume K := by
  have hm := hK.measurableSet
  have i1 : Measurable (K.indicator (1 : Plane → ℝ≥0∞)) := measurable_one.indicator hm
  have e1 : cov K (d' - d) = ∫⁻ x, K.indicator 1 (x + d) * K.indicator 1 (x + d') := by
    rw [cov, ← lintegral_add_right_eq_self _ d]
    refine lintegral_congr fun x => ?_
    congr 2; abel
  have e2 : volume K = ∫⁻ x, K.indicator 1 (x + d) := by
    rw [lintegral_add_right_eq_self (fun x => K.indicator (1 : Plane → ℝ≥0∞) x) d, lintegral_indicator_one hm]
  have m0 : Measurable fun x : Plane => K.indicator (1 : Plane → ℝ≥0∞) x * K.indicator 1 (x + d) := i1.mul (i1.comp (measurable_add_const d))
  have m1 : Measurable fun x : Plane => K.indicator (1 : Plane → ℝ≥0∞) x * K.indicator 1 (x + d') := i1.mul (i1.comp (measurable_add_const d'))
  rw [e1, e2, cov, cov, ← lintegral_add_left m0, ← lintegral_add_left m1]
  refine lintegral_mono fun x => ?_
  by_cases h1 : x ∈ K <;> by_cases h2 : x + d ∈ K <;> by_cases h3 : x + d' ∈ K <;> simp [h1, h2, h3]

lemma IsBody.loss_le_norm (hK : IsBody K) (hR : ∀ x ∈ K, ‖x‖ ≤ 1) (d : Plane) : loss K d ≤ 2 * ‖d‖ := by
  obtain ⟨θ, hθ⟩ := exists_eq_smul_along d
  have hc : ∀ s, s ∉ Icc (-1 : ℝ) 1 → chord K θ s = 0 := fun s hs => by
    exact chord_eq_zero hR θ (by rw [mem_Icc, ← abs_le, not_le] at hs; exact hs)
  have h : ENNReal.ofReal (loss K d) ≤ ENNReal.ofReal (2 * ‖d‖) := by
    rw [hθ, hK.ofReal_loss θ (norm_nonneg _), ← hθ]
    calc _ ≤ ∫⁻ s, (Icc (-1 : ℝ) 1).indicator (fun _ => ENNReal.ofReal ‖d‖) s := lintegral_mono fun s => by
          by_cases hs : s ∈ Icc (-1 : ℝ) 1
          · rw [indicator_of_mem hs]; exact ENNReal.ofReal_le_ofReal (min_le_right _ _)
          · rw [indicator_of_notMem hs, hc s hs, min_eq_left (norm_nonneg _), ENNReal.ofReal_zero]
      _ = _ := by
          rw [lintegral_indicator_const measurableSet_Icc, Real.volume_Icc, ← ENNReal.ofReal_mul (norm_nonneg _)]
          congr 1; ring
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h

lemma IsBody.abs_covR_sub_le (hK : IsBody K) (hR : ∀ x ∈ K, ‖x‖ ≤ 1) (d d' : Plane) : |covR K d - covR K d'| ≤ 2 * ‖d - d'‖ := by
  have f : ∀ d, cov K d ≠ ∞ := fun d => ((cov_le hK.measurableSet _).trans_lt hK.volume_ne_top.lt_top).ne
  have h : ∀ d d', covR K d - covR K d' ≤ 2 * ‖d - d'‖ := fun d d' => by
    have a := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨f d', hK.volume_ne_top⟩) (hK.cov_add_le d d')
    rw [ENNReal.toReal_add (f _) (f _), ENNReal.toReal_add (f _) hK.volume_ne_top] at a
    have b := hK.loss_le_norm hR (d' - d)
    rw [norm_sub_rev, loss] at b
    change covR K d + covR K (d' - d) ≤ covR K d' + _ at a
    linarith
  rw [abs_le]
  have h1 := h d d'; have h2 := h d' d
  rw [norm_sub_rev] at h2
  constructor <;> linarith

/-- The integrals of the areas along two rays. -/
lemma IsBody.abs_rayInt_sub_le (hK : IsBody K) (hR : ∀ x ∈ K, ‖x‖ ≤ 1) (he : 0 < e) (he1 : e ≤ 1) (hw : ‖w‖ = 1) (hw' : ‖w'‖ = 1) :
    |rayInt e K w - rayInt e K w'| ≤ 8 * ‖w - w'‖ := by
  have n0 : w ≠ 0 := by rw [← norm_pos_iff, hw]; exact one_pos
  have n0' : w' ≠ 0 := by rw [← norm_pos_iff, hw']; exact one_pos
  rw [rayInt, rayInt, ← integral_sub (hK.integrable_rayDens he n0) (hK.integrable_rayDens he n0')]
  have I := integrable_exp_indicator (show 0 < e + 1 by linarith) (Real.log 2) (2 * ‖w - w'‖)
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le I (ae_of_all _ fun x => ?_)).trans ?_
  · rw [Real.norm_eq_abs, rayDens, rayDens, ← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _)]
    by_cases hx : x ∈ Iic (Real.log 2)
    · rw [indicator_of_mem hx]
      have := hK.abs_covR_sub_le hR (Real.exp x • w) (Real.exp x • w')
      rw [← smul_sub (Real.exp x) w w', norm_smul, Real.norm_of_nonneg (Real.exp_pos x).le] at this
      calc _ ≤ Real.exp (e * x) * (2 * (Real.exp x * ‖w - w'‖)) := by gcongr
        _ = _ := by rw [add_mul, one_mul, Real.exp_add]; ring
    · rw [indicator_of_notMem hx]
      have h2 : 2 * (1 : ℝ) < Real.exp x * 1 := by
        rw [mem_Iic, not_le, Real.log_lt_iff_lt_exp two_pos] at hx; linarith
      have z0 : ∀ v : Plane, ‖v‖ = 1 → covR K (Real.exp x • v) = 0 := fun v hv =>
        hK.covR_eq_zero hR (by rw [norm_smul, hv, Real.norm_of_nonneg (Real.exp_pos _).le]; exact h2)
      rw [z0 w hw, z0 w' hw']; simp
  · rw [integral_exp_indicator (by linarith) two_pos]
    have h1 : (2 : ℝ) ^ (e + 1) ≤ 4 := by
      calc _ ≤ (2 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 4 := by norm_num
    have h2 : (2 : ℝ) ^ (e + 1) / (e + 1) ≤ 4 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    nlinarith [norm_nonneg (w - w')]

/-! ### The derivatives -/

/-- An integrable bound of the singularity at the longest translation. -/
noncomputable def rootFun (a : ℝ) : ℝ := (Ioi (0 : ℝ)).indicator (fun b => b ^ (-(1 / 2) : ℝ) * Real.exp (-(1 / 4) * b ^ (1 : ℝ))) (-a)

lemma rootFun_nonneg (a : ℝ) : 0 ≤ rootFun a := indicator_nonneg (fun b hb => by have := (mem_Ioi.1 hb).le; positivity) _

lemma integrable_rootFun : Integrable rootFun :=
  (IntegrableOn.integrable_indicator (integrableOn_rpow_mul_exp_neg_mul_rpow (by norm_num) one_pos (by norm_num)) measurableSet_Ioi).comp_neg

/-- The integral of the singularity. -/
noncomputable def rootInt : ℝ := ∫ a, rootFun a

lemma rootInt_nonneg : 0 ≤ rootInt := integral_nonneg rootFun_nonneg

lemma sqrt_le_rootFun {x : ℝ} (hS : 0 < S) (hS2 : S ≤ 2) (hx : Real.exp x < S) :
    √(Real.exp x / (1 - Real.exp x / S)) ≤ 2 * rootFun (x - Real.log S) := by
  set b := Real.log S - x with hb
  have b0 : 0 < b := by rw [hb, sub_pos, Real.lt_log_iff_exp_lt hS]; exact hx
  have e1 : rootFun (x - Real.log S) = b ^ (-(1 / 2) : ℝ) * Real.exp (-(1 / 4) * b) := by
    rw [rootFun, neg_sub, ← hb, indicator_of_mem (mem_Ioi.2 b0), Real.rpow_one]
  have e2 : Real.exp x = S * Real.exp (-b) := by rw [hb, neg_sub, Real.exp_sub, Real.exp_log hS]; field_simp
  have e3 : 1 - Real.exp x / S = 1 - Real.exp (-b) := by rw [e2]; field_simp
  have p1 : 0 < 1 - Real.exp (-b) := by rw [sub_pos, Real.exp_lt_one_iff]; linarith
  have h1 : b * Real.exp (-(b / 2)) ≤ 1 - Real.exp (-b) := by
    have h := Real.self_le_sinh_iff.2 (show 0 ≤ b / 2 by linarith)
    rw [Real.sinh_eq] at h
    have e4 : Real.exp (-b) = Real.exp (-(b / 2)) * Real.exp (-(b / 2)) := by rw [← Real.exp_add]; congr 1; ring
    have e5 : Real.exp (b / 2) * Real.exp (-(b / 2)) = 1 := by rw [← Real.exp_add]; simp
    have := Real.exp_pos (-(b / 2))
    nlinarith
  rw [e3, e2, e1]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  rw [mul_pow, mul_pow, ← Real.rpow_natCast (b ^ _), ← Real.rpow_mul b0.le, ← Real.exp_natCast_mul, div_le_iff₀ p1]
  have e6 : (-(1 / 2) : ℝ) * ((2 : ℕ) : ℝ) = -1 := by norm_num
  have e7 : ((2 : ℕ) : ℝ) * (-(1 / 4) * b) = -(b / 2) := by push_cast; ring
  rw [e6, e7, Real.rpow_neg_one]
  have e4 : Real.exp (-b) = Real.exp (-(b / 2)) * Real.exp (-(b / 2)) := by rw [← Real.exp_add]; congr 1; ring
  calc S * Real.exp (-b) ≤ 2 ^ 2 * (b⁻¹ * Real.exp (-(b / 2))) * (b * Real.exp (-(b / 2))) := by
        rw [show 2 ^ 2 * (b⁻¹ * Real.exp (-(b / 2))) * (b * Real.exp (-(b / 2))) = 4 * (Real.exp (-(b / 2)) * Real.exp (-(b / 2))) by field_simp; norm_num, ← e4]
        have := Real.exp_pos (-b); nlinarith
    _ ≤ _ := by gcongr

namespace NetData

variable [DecidableEq ι] (D : NetData α u c z k)

include D

lemma covD_sub_le (hBM : ∀ q ∈ Icc (1 : ℝ) 3, LogBrunnMinkowski q) (hw : ‖w‖ = 1) (hw' : ‖w'‖ = 1) :
    ∃ a b : ℝ, ∀ e : ℝ, 0 < e → e ≤ 1 → ∀ x, |Real.exp (e * x) * covD α u c z (Real.exp x • w) - Real.exp (e * x) * covD α u c z (Real.exp x • w')| ≤
      √(dirConst k * (4 + curv areaFun u c z) * ‖w - w'‖) * (4 * (rootFun (x - a) + rootFun (x - b))) := by
  have hk := D.k_pos
  obtain ⟨S, kS, S2, ho, hS⟩ := D.exists_cut hw
  obtain ⟨S', kS', S2', ho', hS'⟩ := D.exists_cut hw'
  refine ⟨Real.log S, Real.log S', fun e he he1 x => ?_⟩
  set A := dirConst k * (4 + curv areaFun u c z) * ‖w - w'‖ with hA
  have ex : ∀ {S : ℝ}, S ≤ 2 → Real.exp x < S → Real.exp (e * x) ≤ 2 := fun hS2 hx => by
    rcases le_total x 0 with h | h
    · exact (Real.exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos he.le h)).trans one_le_two
    · exact (Real.exp_le_exp.2 (mul_le_of_le_one_left h he1)).trans (hx.le.trans hS2)
  have main : ∀ {S y : ℝ}, 0 < S → S ≤ 2 → Real.exp x < S → y ^ 2 ≤ dirConst k * (4 + curv areaFun u c z) * (‖w - w'‖ * (Real.exp x / (1 - Real.exp x / S))) →
      Real.exp (e * x) * |y| ≤ √A * (4 * rootFun (x - Real.log S)) := fun {S y} S0 hS2 hx hy => by
    have : |y| ≤ √A * √(Real.exp x / (1 - Real.exp x / S)) := by
      rw [← Real.sqrt_mul' _ (div_nonneg (Real.exp_pos _).le (sub_nonneg.2 ((div_le_one S0).2 hx.le)))]
      exact Real.abs_le_sqrt (hy.trans_eq (by rw [hA]; ring))
    calc _ ≤ 2 * (√A * (2 * rootFun (x - Real.log S))) := by
          gcongr
          · exact ex hS2 hx
          · exact this.trans (by gcongr; exact sqrt_le_rootFun S0 hS2 hx)
      _ = _ := by ring
  rw [← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _), mul_add, mul_add]
  have r1 : 0 ≤ √A * (4 * rootFun (x - Real.log S)) := by have := rootFun_nonneg (x - Real.log S); positivity
  have r2 : 0 ≤ √A * (4 * rootFun (x - Real.log S')) := by have := rootFun_nonneg (x - Real.log S'); positivity
  have xp := Real.exp_pos x
  by_cases h1 : Real.exp x < S
  · linarith [main (hk.trans_le kS) S2 h1 (D.covD_sub_sq_le hBM xp h1 ho hS (w' := w'))]
  by_cases h2 : Real.exp x < S'
  · have := main (hk.trans_le kS') S2' h2 (by rw [norm_sub_rev]; exact D.covD_sub_sq_le hBM xp h2 ho' hS' (w' := w))
    rw [abs_sub_comm] at this
    linarith
  · rw [covD, covD, ite_eq_right fun h => h1 ((ho _ xp).1 h), ite_eq_right fun h => h2 ((ho' _ xp).1 h)]
    simpa using add_nonneg r1 r2

/-- **The derivatives of the integrals along two rays.** -/
lemma abs_rayD_sub_le (hBM : ∀ q ∈ Icc (1 : ℝ) 3, LogBrunnMinkowski q) (hw : ‖w‖ = 1) (hw' : ‖w'‖ = 1) (he : 0 < e) (he1 : e ≤ 1) :
    |rayD e α u c z w - rayD e α u c z w'| ≤ √(dirConst k * (4 + curv areaFun u c z) * ‖w - w'‖) * (8 * rootInt) := by
  have n0 : w ≠ 0 := by rw [← norm_pos_iff, hw]; exact one_pos
  have n0' : w' ≠ 0 := by rw [← norm_pos_iff, hw']; exact one_pos
  obtain ⟨a, b, h⟩ := D.covD_sub_le hBM hw hw'
  rw [rayD, rayD, ← integral_sub (D.net.hasDerivAt_rayInt D.vel he n0).1 (D.net.hasDerivAt_rayInt D.vel he n0').1, ← Real.norm_eq_abs]
  have I1 := integrable_rootFun.comp_sub_right a
  have I2 := integrable_rootFun.comp_sub_right b
  refine (norm_integral_le_of_norm_le (((I1.add I2).const_mul 4).const_mul _) (ae_of_all _ fun x => h e he he1 x)).trans_eq ?_
  rw [integral_const_mul, integral_const_mul]
  have : ∫ x, ((fun x => rootFun (x - a)) + fun x => rootFun (x - b)) x = rootInt + rootInt := by
    rw [integral_add' I1 I2, integral_sub_right_eq_self rootFun, integral_sub_right_eq_self rootFun, rootInt]
  rw [this]; ring

end NetData

/-! ### The dilates of the directions -/

lemma integral_ray_smul (G : Plane → ℝ) (e : ℝ) (w : Plane) (hs : 0 < s) :
    ∫ x, Real.exp (e * x) * G (Real.exp x • (s • w)) = s ^ (-e) * ∫ x, Real.exp (e * x) * G (Real.exp x • w) := by
  rw [← integral_sub_right_eq_self (fun x => Real.exp (e * x) * G (Real.exp x • (s • w))) (Real.log s), ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only
  rw [smul_smul, Real.exp_sub, Real.exp_log hs, div_mul_cancel₀ _ hs.ne', Real.rpow_def_of_pos hs, ← mul_assoc, ← Real.exp_add]
  congr 2; ring

lemma rayInt_dir_smul (e : ℝ) (K : Set Plane) (w : Plane) (hs : 0 < s) : rayInt e K (s • w) = s ^ (-e) * rayInt e K w :=
  integral_ray_smul (covR K) e w hs

lemma rayD_dir_smul (e : ℝ) (w : Plane) (hs : 0 < s) : rayD e α u c z (s • w) = s ^ (-e) * rayD e α u c z w :=
  integral_ray_smul (covD α u c z) e w hs

lemma norm_normalize_sub_le {x y : Plane} (hx : 1 ≤ ‖x‖) (hy : 1 ≤ ‖y‖) : ‖‖x‖⁻¹ • x - ‖y‖⁻¹ • y‖ ≤ 2 * min 1 ‖x - y‖ := by
  have x0 : 0 < ‖x‖ := by linarith
  have y0 : 0 < ‖y‖ := by linarith
  have n : ∀ {v : Plane}, 0 < ‖v‖ → ‖‖v‖⁻¹ • v‖ = 1 := fun {v} hv => by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv.ne']
  rw [mul_min_of_nonneg _ _ zero_le_two]
  refine le_min ((norm_sub_le _ _).trans_eq (by rw [n x0, n y0]; norm_num)) ?_
  have e : ‖x‖⁻¹ • x - ‖y‖⁻¹ • y = ‖x‖⁻¹ • (x - y) + ((‖y‖ - ‖x‖) * ‖x‖⁻¹) • (‖y‖⁻¹ • y) := by
    rw [smul_smul, smul_sub, sub_add, ← sub_smul]
    congr 2; field_simp; ring
  have h1 : ‖x‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hx
  have h2 : |‖y‖ - ‖x‖| ≤ ‖x - y‖ := by rw [norm_sub_rev]; exact abs_norm_sub_norm_le _ _
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, n y0, norm_mul, norm_inv, norm_norm, Real.norm_eq_abs, mul_one]
  have := mul_le_mul h2 h1 (by positivity) (norm_nonneg _)
  have := mul_le_mul_of_nonneg_right h1 (norm_nonneg (x - y))
  linarith

lemma IsNet.abs_rayD_le (H : IsNet α u c) (hz : ∀ i, |z i| ≤ 2) (he : 0 < e) (he1 : e ≤ 1) (hw : w ≠ 0) :
    |rayD e α u c z w| ≤ 6 * rayInt e (wulff u c) w := by
  have hd := (H.hasDerivAt_rayInt hz he hw).2
  have c0 : lineC c z 0 = c := by funext i; simp [lineC]
  set F := rayInt e (wulff u c) w with hF
  have h1 : HasDerivAt (fun t : ℝ => Real.exp (6 * t) * F) (6 * F) 0 := by
    have := (((hasDerivAt_id' (0 : ℝ)).const_mul 6).exp).mul_const F
    simpa using this
  have h2 : HasDerivAt (fun t : ℝ => Real.exp (-(6 * t)) * F) (-(6 * F)) 0 := by
    have := (((hasDerivAt_id' (0 : ℝ)).const_mul 6).fun_neg.exp).mul_const F
    simpa using this
  have pos : ∀ {f : ℝ → ℝ} {f' : ℝ}, HasDerivAt f f' 0 → f 0 = 0 → (∀ t, 0 < t → 0 ≤ f t) → (∀ t, t < 0 → f t ≤ 0) → 0 ≤ f' :=
    fun {f f'} hf h0 hp hn => by
      refine ge_of_tendsto (hasDerivAt_iff_tendsto_slope.1 hf) ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [slope_def_field, h0, sub_zero, sub_zero]
      rcases lt_or_gt_of_ne (show t ≠ 0 from ht) with h | h
      · exact div_nonneg_of_nonpos (hn t h) h.le
      · exact div_nonneg (hp t h) h.le
  have b := H.rayInt_line hz he he1 hw
  have p1 := pos (h1.sub hd) (by simp [c0, hF]) (fun t ht => by
    have := (b t).2; rw [abs_of_pos ht] at this; simp only [Pi.sub_apply]; linarith) (fun t ht => by
    have := (b t).1; rw [abs_of_neg ht, show -(6 * -t) = 6 * t by ring] at this; simp only [Pi.sub_apply]; linarith)
  have p2 := pos (hd.sub h2) (by simp [c0, hF]) (fun t ht => by
    have := (b t).1; rw [abs_of_pos ht] at this; simp only [Pi.sub_apply]; linarith) (fun t ht => by
    have := (b t).2; rw [abs_of_neg ht, show 6 * -t = -(6 * t) by ring] at this; simp only [Pi.sub_apply]; linarith)
  rw [abs_le]; constructor <;> linarith

/-- The constant of the variance. -/
noncomputable def varConst (k : ℝ) : ℝ := 4 / k ^ 3 * (128 * rootInt ^ 2 * dirConst k + 2304)

namespace NetData

variable [DecidableEq ι] (D : NetData α u c z k)

include D

lemma varConst_nonneg : 0 ≤ varConst k := by have := D.k_pos; have := D.dirConst_pos; unfold varConst; positivity

/-- **The variance.** The number `a` is a bounded quotient of the integrals in the direction `(r₀, 1)`. -/
theorem exists_var_le (hBM : ∀ q ∈ Icc (1 : ℝ) 3, LogBrunnMinkowski q) (he : 0 < e) (he1 : e ≤ 1) (r₀ : ℝ) :
    ∃ a, |a| ≤ 6 ∧ ∀ r, (rayD e α u c z (rayP r) - a * rayInt e (wulff u c) (rayP r)) ^ 2 / rayInt e (wulff u c) (rayP r) ≤
      varConst k * e * (4 + curv areaFun u c z) * min 1 |r - r₀| := by
  have hk := D.k_pos
  have H := D.net
  have E0 : 0 ≤ curv areaFun u c z := (logFunctional_logChord (ExpLaw.single expOne) hBM).curv_nonneg D.poly z
  have P : ∀ r, 0 < ‖rayP r‖ := fun r => by linarith [one_le_norm_rayP r]
  have N : ∀ r, ‖‖rayP r‖⁻¹ • rayP r‖ = 1 := fun r => by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (P r).ne']
  have nz : ∀ r, ‖rayP r‖⁻¹ • rayP r ≠ 0 := fun r => by rw [← norm_pos_iff, N]; exact one_pos
  have back : ∀ r, rayP r = ‖rayP r‖ • (‖rayP r‖⁻¹ • rayP r) := fun r => by rw [smul_smul, mul_inv_cancel₀ (P r).ne', one_smul]
  set w₀ := ‖rayP r₀‖⁻¹ • rayP r₀ with hw₀
  have I0 : 0 < rayInt e (wulff u c) w₀ := H.isBody.rayInt_pos he (nz r₀)
  set a := rayD e α u c z w₀ / rayInt e (wulff u c) w₀ with ha
  have a6 : |a| ≤ 6 := by
    rw [ha, abs_div, abs_of_pos I0, div_le_iff₀ I0]
    exact H.abs_rayD_le D.vel he he1 (nz r₀)
  refine ⟨a, a6, fun r => ?_⟩
  set w := ‖rayP r‖⁻¹ • rayP r with hw
  set m := min 1 |r - r₀| with hm
  have m0 : 0 ≤ m := le_min zero_le_one (abs_nonneg _)
  have hρ : ‖w - w₀‖ ≤ 2 * m := by
    have := norm_normalize_sub_le (one_le_norm_rayP r) (one_le_norm_rayP r₀)
    rwa [rayP_sub] at this
  have ρ0 := norm_nonneg (w - w₀)
  have Ig : k ^ 3 / (2 * e) ≤ rayInt e (wulff u c) w := by
    refine le_trans ?_ (H.isBody.rayInt_ge he hk D.ball (nz r))
    rw [N, div_one]
    have h1 : k ≤ k ^ e := by
      calc k = k ^ (1 : ℝ) := (Real.rpow_one k).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hk D.k_le he1
    calc k ^ 3 / (2 * e) = k / e * (2 * (k / 2) ^ 2) := by field_simp
      _ ≤ _ := by gcongr; linarith [Real.pi_gt_three]
  have Ip : 0 < rayInt e (wulff u c) w := lt_of_lt_of_le (by positivity) Ig
  have h1 := D.abs_rayD_sub_le hBM (N r) (N r₀) he he1
  have h2 := H.isBody.abs_rayInt_sub_le D.le he he1 (N r) (N r₀)
  rw [← hw, ← hw₀] at h1 h2
  set A := dirConst k * (4 + curv areaFun u c z) with hA
  have A0 : 0 ≤ A := by have := D.dirConst_pos; positivity
  have num : (rayD e α u c z w - a * rayInt e (wulff u c) w) ^ 2 ≤ (256 * rootInt ^ 2 * dirConst k + 4608) * (4 + curv areaFun u c z) * m := by
    have e1 : rayD e α u c z w - a * rayInt e (wulff u c) w =
        (rayD e α u c z w - rayD e α u c z w₀) - a * (rayInt e (wulff u c) w - rayInt e (wulff u c) w₀) := by
      rw [ha]; field_simp; ring
    have s1 : (rayD e α u c z w - rayD e α u c z w₀) ^ 2 ≤ A * ‖w - w₀‖ * (8 * rootInt) ^ 2 := by
      rw [← sq_abs]
      calc _ ≤ (√(A * ‖w - w₀‖) * (8 * rootInt)) ^ 2 := by gcongr
        _ = _ := by rw [mul_pow, Real.sq_sqrt (by positivity)]
    have s2 : (a * (rayInt e (wulff u c) w - rayInt e (wulff u c) w₀)) ^ 2 ≤ (6 * (8 * ‖w - w₀‖)) ^ 2 := by
      rw [← sq_abs, abs_mul]; gcongr
    have s3 : ‖w - w₀‖ ^ 2 ≤ 2 * (2 * m) := by
      have : m ≤ 1 := min_le_left _ _
      nlinarith
    have s4 : A * ‖w - w₀‖ * (8 * rootInt) ^ 2 ≤ A * (2 * m) * (8 * rootInt) ^ 2 := by gcongr
    have s5 : 0 ≤ m * curv areaFun u c z := mul_nonneg m0 E0
    rw [e1]
    calc _ ≤ 2 * (rayD e α u c z w - rayD e α u c z w₀) ^ 2 + 2 * (a * (rayInt e (wulff u c) w - rayInt e (wulff u c) w₀)) ^ 2 := by
          nlinarith [sq_nonneg ((rayD e α u c z w - rayD e α u c z w₀) + a * (rayInt e (wulff u c) w - rayInt e (wulff u c) w₀))]
      _ ≤ 2 * (A * (2 * m) * (8 * rootInt) ^ 2) + 2 * (36 * 64 * (2 * (2 * m))) := by nlinarith
      _ ≤ _ := by rw [hA]; nlinarith
  rw [back r, ← hw, rayInt_dir_smul _ _ _ (P r), rayD_dir_smul _ _ (P r)]
  set l := ‖rayP r‖ ^ (-e) with hl
  have l0 : 0 < l := Real.rpow_pos_of_pos (P r) _
  have l1 : l ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (one_le_norm_rayP r) (by linarith)
  have e2 : (l * rayD e α u c z w - a * (l * rayInt e (wulff u c) w)) ^ 2 / (l * rayInt e (wulff u c) w) =
      l * ((rayD e α u c z w - a * rayInt e (wulff u c) w) ^ 2 / rayInt e (wulff u c) w) := by field_simp
  rw [e2]
  calc _ ≤ 1 * ((rayD e α u c z w - a * rayInt e (wulff u c) w) ^ 2 / rayInt e (wulff u c) w) := by gcongr
    _ ≤ (256 * rootInt ^ 2 * dirConst k + 4608) * (4 + curv areaFun u c z) * m / (k ^ 3 / (2 * e)) := by
        have := D.dirConst_pos
        rw [one_mul]; gcongr
    _ = _ := by unfold varConst; field_simp; ring

end NetData

end InverseConstants
