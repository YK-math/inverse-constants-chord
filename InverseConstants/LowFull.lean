/-
Copyright (c) 2026 YK-math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: YK-math
-/
module

public import InverseConstants.LowRadial
public import InverseConstants.LogEnergy
public import InverseConstants.BoxLow

/-!
# The energy of the square for the lower end

The energy of the square with the kernel `N ^ (e - 2)` for a Euclidean norm `N` is an integral over the directions.  The second
differences along the stretching flow are bounded above by the coefficient of the lower end.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace InverseConstants

/-- Pairs of points of the square through the distribution of the difference. -/
lemma lintegral_unitSq_pair {φ : Plane → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ x in unitSq, ∫⁻ y in unitSq, φ (x - y) = ∫⁻ d : Plane, (ENNReal.ofReal (2 - |d 0|) * ENNReal.ofReal (2 - |d 1|)) * φ d := by
  set F : ℝ → ℝ → ℝ≥0∞ := fun a b => φ !₂[a, b] with hFd
  have mk : Measurable fun p : ℝ × ℝ => (!₂[p.1, p.2] : Plane) := by
    have : Continuous fun p : ℝ × ℝ => (!₂[p.1, p.2] : Plane) := by
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
      fin_cases i
      · exact continuous_fst
      · exact continuous_snd
    exact this.measurable
  have hF : Measurable (Function.uncurry F) := hφ.comp mk
  have hF' : ∀ {α : Type} [MeasurableSpace α] {f g : α → ℝ}, Measurable f → Measurable g → Measurable fun z => F (f z) (g z) :=
    fun hf hg => hF.comp (hf.prodMk hg)
  have eF : ∀ d : Plane, φ d = F (d 0) (d 1) := fun d => by
    simp only [hFd]; congr 1; ext i; fin_cases i <;> rfl
  set Φ : ℝ → ℝ≥0∞ := fun a => ∫⁻ b, ENNReal.ofReal (2 - |b|) * F a b with hΦ
  have mΦ : Measurable Φ := Measurable.lintegral_prod_right' (f := fun p : ℝ × ℝ => ENNReal.ofReal (2 - |p.2|) * F p.1 p.2)
    ((by fun_prop : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (2 - |p.2|)).mul hF)
  set I : Set ℝ := Icc (-1) 1 with hI
  have s1 : ∫⁻ x in unitSq, ∫⁻ y in unitSq, φ (x - y) = ∫⁻ s in I, ∫⁻ t in I, ∫⁻ s' in I, ∫⁻ t' in I, F (s - s') (t - t') := by
    have m3 : Measurable fun p : (ℝ × ℝ) × ℝ => ∫⁻ t' in I, F (p.1.1 - p.2) (p.1.2 - t') :=
      Measurable.lintegral_prod_right' (f := fun q : ((ℝ × ℝ) × ℝ) × ℝ => F (q.1.1.1 - q.1.2) (q.1.1.2 - q.2)) (hF' (by fun_prop) (by fun_prop))
    rw [← lintegral_unitSq (F := fun s t => ∫⁻ s' in I, ∫⁻ t' in I, F (s - s') (t - t')) m3.lintegral_prod_right']
    refine lintegral_congr fun x => ?_
    simp only [eF]
    exact lintegral_unitSq (F := fun s' t' => F (x 0 - s') (x 1 - t')) (hF' (by fun_prop) (by fun_prop))
  have s2 : ∀ s, ∫⁻ t in I, ∫⁻ s' in I, ∫⁻ t' in I, F (s - s') (t - t') = ∫⁻ s' in I, Φ (s - s') := fun s => by
    rw [lintegral_lintegral_swap]
    · exact lintegral_congr fun s' => lintegral_diff_Icc (φ := F (s - s')) (hF' measurable_const measurable_id)
    · exact (Measurable.lintegral_prod_right' (f := fun q : (ℝ × ℝ) × ℝ => F (s - q.1.2) (q.1.1 - q.2)) (hF' (by fun_prop) (by fun_prop))).aemeasurable
  rw [s1]
  simp only [s2]
  rw [lintegral_diff_Icc mΦ]
  have m4 : Measurable fun p : ℝ × ℝ => (ENNReal.ofReal (2 - |p.1|) * ENNReal.ofReal (2 - |p.2|)) * F p.1 p.2 :=
    (by fun_prop : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (2 - |p.1|) * ENNReal.ofReal (2 - |p.2|)).mul hF
  have h := measurePreserving_coords.lintegral_comp m4
  simp only [eF]
  rw [h, Measure.volume_eq_prod, lintegral_prod _ m4.aemeasurable]
  refine lintegral_congr fun a => ?_
  rw [hΦ, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_congr fun b => by simp only; ring

/-- The linear map turning the norm into the Euclidean one. -/
noncomputable def shearMap (a b : ℝ) : Plane →ₗ[ℝ] Plane where
  toFun x := !₂[a * x 0 + b * x 1, x 1]
  map_add' x y := by ext k; fin_cases k <;> simp <;> ring
  map_smul' r x := by ext k; fin_cases k <;> simp <;> ring

lemma det_shearMap (a b : ℝ) : LinearMap.det (shearMap a b) = a := by
  have e : shearMap a b = (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toLinearMap ∘ₗ
      (Matrix.toLin' !![a, b; 0, 1]) ∘ₗ (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toLinearMap := by
    ext x i
    fin_cases i <;> simp [shearMap, Matrix.vecHead, Matrix.vecTail]
  rw [e]
  have := LinearMap.det_conj (Matrix.toLin' !![a, b; 0, 1]) (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm
  simp only [LinearEquiv.symm_symm] at this
  rw [this, Matrix.toLin'_apply', Matrix.det_mulVecLin, Matrix.det_fin_two]
  simp

lemma lintegral_shearMap {a : ℝ} (ha : 0 < a) (b : ℝ) {f : Plane → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f (shearMap a b x) = ENNReal.ofReal (1 / a) * ∫⁻ x, f x := by
  have hd : LinearMap.det (shearMap a b) ≠ 0 := by rw [det_shearMap]; exact ha.ne'
  have m : Measurable (shearMap a b) := (LinearMap.continuous_of_finiteDimensional _).measurable
  rw [← lintegral_map hf m, Measure.map_linearMap_addHaar_eq_smul_addHaar _ hd, lintegral_smul_measure, det_shearMap,
    abs_of_pos (inv_pos.2 ha), one_div]; rfl

/-- The two coefficients in one direction. -/
noncomputable def lowP (a b ω : ℝ) : ℝ := |Real.sin ω + b * Real.cos ω| / a

/-- The density of the energy over the directions. -/
noncomputable def lowDen (e a b ω : ℝ) : ℝ :=
  8 * (4 / (lowP a b ω * |Real.cos ω|)) ^ (e / 2) * lowProf e |Real.log (|Real.cos ω| / lowP a b ω)|

lemma lowP_add_int (a b ω : ℝ) (k : ℤ) : lowP a b (ω + k * Real.pi) = lowP a b ω := by
  unfold lowP
  rw [Real.cos_add_int_mul_pi, Real.sin_add_int_mul_pi, show (-1 : ℝ) ^ k * Real.sin ω + b * ((-1) ^ k * Real.cos ω) =
    (-1) ^ k * (Real.sin ω + b * Real.cos ω) by ring, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]

lemma lowDen_add_int (e a b ω : ℝ) (k : ℤ) : lowDen e a b (ω + k * Real.pi) = lowDen e a b ω := by
  unfold lowDen
  rw [lowP_add_int, Real.cos_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]

/-- The energy of the square for the kernel of the lower end. -/
noncomputable def lowEn (e a b t : ℝ) : ℝ≥0∞ := ∫⁻ x in unitSq, ∫⁻ y in unitSq, ENNReal.ofReal (nrm a b 1 (stretch t (x - y)) ^ (e - 2))

lemma lowEn_zero {e a : ℝ} (he : 0 < e) (ha : 0 < a) (b : ℝ) :
    ∫⁻ x in unitSq, ∫⁻ y in unitSq, ENNReal.ofReal (nrm a b 1 (x - y) ^ (e - 2)) =
      ENNReal.ofReal (1 / a) * ∫⁻ ω, ENNReal.ofReal (lowDen e a b ω) ∂dirMeas := by
  have mn : Measurable (nrm a b 1) := (continuous_nrm a b 1).measurable
  rw [lintegral_unitSq_pair (φ := fun v => ENNReal.ofReal (nrm a b 1 v ^ (e - 2))) (by fun_prop)]
  set g : Plane → ℝ≥0∞ := fun w => (ENNReal.ofReal (2 - |w 0 - b * w 1| / a) * ENNReal.ofReal (2 - |w 1|)) * ENNReal.ofReal (‖w‖ ^ (e - 2)) with hg
  have mg : Measurable g := by simp only [hg]; fun_prop
  have e1 : ∀ d : Plane, (ENNReal.ofReal (2 - |d 0|) * ENNReal.ofReal (2 - |d 1|)) * ENNReal.ofReal (nrm a b 1 d ^ (e - 2)) = g (shearMap a b d) := fun d => by
    have h0 : shearMap a b d 0 = a * d 0 + b * d 1 := rfl
    have h1 : shearMap a b d 1 = d 1 := rfl
    have h2 : nrm a b 1 d = ‖shearMap a b d‖ := by rw [nrm_eq, one_mul]; rfl
    simp only [hg]
    rw [h0, h1, h2, add_sub_cancel_right, abs_mul, abs_of_pos ha, mul_div_cancel_left₀ _ ha.ne']
  simp only [e1]
  rw [lintegral_shearMap ha b mg, ← lintegral_along mg]
  congr 1
  have e2 : ∀ᵐ ω : ℝ, ∫⁻ r, ENNReal.ofReal |r| * g (r • along ω) = ENNReal.ofReal (lowDen e a b ω) := by
    filter_upwards [ae_dir_ne (P := 1) (Q := 0) (by norm_num), ae_dir_ne (P := b) (Q := 1) (by positivity)] with ω h1 h2
    have h1' : Real.cos ω ≠ 0 := by simpa using h1
    have h2' : Real.sin ω + b * Real.cos ω ≠ 0 := fun h => h2 (by linarith)
    have hP : 0 < lowP a b ω := div_pos (abs_pos.2 h2') ha
    rw [lowDen, ← lintegral_low_dir he hP (abs_pos.2 h1')]
    refine lintegral_congr fun r => ?_
    have a0 : (r • along ω) 0 = -(r * Real.sin ω) := by simp [along, unitVec, Real.cos_add_pi_div_two]
    have a1 : (r • along ω) 1 = r * Real.cos ω := by simp [along, unitVec, Real.sin_add_pi_div_two]
    have a2 : ‖r • along ω‖ = |r| := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, a0, a1, ← Real.sqrt_sq_eq_abs]
      congr 1; linear_combination r ^ 2 * Real.sin_sq_add_cos_sq ω
    have a3 : |(r • along ω) 0 - b * (r • along ω) 1| / a = lowP a b ω * |r| := by
      rw [a0, a1, show -(r * Real.sin ω) - b * (r * Real.cos ω) = -r * (Real.sin ω + b * Real.cos ω) by ring, abs_mul, abs_neg, lowP]; ring
    simp only [hg]
    rw [a3, a2, a1, abs_mul, mul_comm |r| |Real.cos ω|]
    ring
  rw [setLIntegral_congr_fun_ae measurableSet_Ioc (e2.mono fun ω h _ => h), dirMeas, restrict_Ioo_eq_restrict_Ioc]
  have h3 := (isAddFundamentalDomain_Ioc' Real.pi_pos 0).setLIntegral_eq (isAddFundamentalDomain_Ioc' Real.pi_pos (-(Real.pi / 2)))
    (fun θ => ENNReal.ofReal (lowDen e a b θ)) (by
      rintro ⟨g, k, hk⟩ x
      change ENNReal.ofReal (lowDen e a b (x + g.unop)) = _
      have hk' : g.unop = k * Real.pi := by rw [← zsmul_eq_mul]; exact hk.symm
      rw [hk', lowDen_add_int])
  rw [zero_add, show -(Real.pi / 2) + Real.pi = Real.pi / 2 by ring] at h3
  exact h3

/-- The factor of the energy in one direction. -/
noncomputable def lowN (e a b ω : ℝ) : ℝ := (4 / (lowP a b ω * |Real.cos ω|)) ^ (e / 2)

/-- **The energy of the square along the stretching flow.** -/
theorem lowEn_eq {e a : ℝ} (he : 0 < e) (ha : 0 < a) (b t : ℝ) :
    lowEn e a b t = ENNReal.ofReal (1 / a) * ∫⁻ ω, ENNReal.ofReal (8 * lowN e a b ω * lowProf e |angRatio a b ω + 2 * t|) ∂dirMeas := by
  have hE := Real.exp_pos t
  have ha' : 0 < a * Real.exp (2 * t) := by positivity
  have h1 : ∀ v : Plane, nrm a b 1 (stretch t v) ^ (e - 2) = Real.exp (t * (2 - e)) * nrm (a * Real.exp (2 * t)) b 1 v ^ (e - 2) := fun v => by
    have h2 : nrm a b 1 (stretch t v) = Real.exp (-t) * nrm (a * Real.exp (2 * t)) b 1 v := by
      rw [nrm_stretch, nrm, nrm, ← Real.sqrt_sq (Real.exp_pos (-t)).le, ← Real.sqrt_mul (by positivity), Real.sqrt_sq (Real.exp_pos (-t)).le]
      congr 1
      unfold qf
      have h3 : Real.exp t = Real.exp (-t) * Real.exp (2 * t) := by rw [← Real.exp_add]; congr 1; ring
      rw [h3]; ring
    rw [h2, Real.mul_rpow (Real.exp_pos _).le (nrm_nonneg _ _ _ _), ← Real.exp_mul]
    congr 2; ring
  have mn : Measurable (nrm (a * Real.exp (2 * t)) b 1) := (continuous_nrm _ b 1).measurable
  unfold lowEn
  simp only [h1, ENNReal.ofReal_mul (Real.exp_pos _).le]
  simp only [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [lowEn_zero he ha' b, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    show Real.exp (t * (2 - e)) * (1 / (a * Real.exp (2 * t))) = 1 / a * Real.exp (-(t * e)) by
      rw [show t * (2 - e) = 2 * t + -(t * e) by ring, Real.exp_add]; field_simp,
    ENNReal.ofReal_mul (by positivity), mul_assoc, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  refine lintegral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [ae_dir_ne (P := 1) (Q := 0) (by norm_num), ae_dir_ne (P := b) (Q := 1) (by positivity)] with ω h1 h2
  have h1' : 0 < |Real.cos ω| := abs_pos.2 (by simpa using h1)
  have h2' : 0 < |Real.sin ω + b * Real.cos ω| := abs_pos.2 fun h => h2 (by linarith)
  have hP : 0 < lowP a b ω := div_pos h2' ha
  have e3 : lowP (a * Real.exp (2 * t)) b ω = lowP a b ω * Real.exp (-(2 * t)) := by
    unfold lowP; rw [Real.exp_neg]; field_simp
  have e4 : angRatio a b ω = Real.log (|Real.cos ω| / lowP a b ω) := by
    have hc : Real.cos ω ≠ 0 := abs_pos.1 h1'
    rw [angRatio, lowP, Real.tan_eq_sin_div_cos, show Real.sin ω / Real.cos ω + b = (Real.sin ω + b * Real.cos ω) / Real.cos ω by field_simp, abs_div]
    congr 1; field_simp
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, lowDen, e3, e4, lowN]
  congr 1
  have e5 : Real.log (|Real.cos ω| / (lowP a b ω * Real.exp (-(2 * t)))) = Real.log (|Real.cos ω| / lowP a b ω) + 2 * t := by
    rw [← div_div, Real.log_div (div_pos h1' hP).ne' (Real.exp_pos _).ne', Real.log_exp, sub_neg_eq_add]
  have e6 : (4 / (lowP a b ω * Real.exp (-(2 * t)) * |Real.cos ω|)) ^ (e / 2) =
      (4 / (lowP a b ω * |Real.cos ω|)) ^ (e / 2) * Real.exp (t * e) := by
    rw [show 4 / (lowP a b ω * Real.exp (-(2 * t)) * |Real.cos ω|) = 4 / (lowP a b ω * |Real.cos ω|) * Real.exp (2 * t) by
      rw [Real.exp_neg]; field_simp, Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul]
    congr 2; ring
  rw [e5, e6]
  have e7 : Real.exp (-(t * e)) * Real.exp (t * e) = 1 := by rw [← Real.exp_add]; simp
  linear_combination (8 * (4 / (lowP a b ω * |Real.cos ω|)) ^ (e / 2) * lowProf e |Real.log (|Real.cos ω| / lowP a b ω) + 2 * t|) * e7

end InverseConstants
