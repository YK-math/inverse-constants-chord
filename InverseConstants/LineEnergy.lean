/-
Copyright (c) 2026 YK-math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: YK-math
-/
module

public import InverseConstants.LineKernel

@[expose] public section

/-!
# The double integral of the kernel of a linear form

The double integral for an elliptic norm is a mixture of those for linear forms. As a limit of double integrals for norms, the
latter are logarithmically concave in the logarithmic support numbers.
-/

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace InverseConstants

variable {ι : Type} [Fintype ι] {w : ι → Dir} {c z : ι → ℝ} {β y ε u : ℝ} {A : Set Plane}

/-- The linear map with the rows `(1, u)` and `(0, ε)`. -/
noncomputable def shear (u ε : ℝ) (hε : ε ≠ 0) : Plane ≃L[ℝ] Plane :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v => !₂[v 0 + u * v 1, ε * v 1]
      map_add' := fun x y => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r x => by ext i; fin_cases i <;> simp <;> ring
      invFun := fun v => !₂[v 0 - u * (v 1 / ε), v 1 / ε]
      left_inv := fun v => by ext i; fin_cases i <;> simp [hε]
      right_inv := fun v => by ext i; fin_cases i <;> simp [mul_div_cancel₀ _ hε] }

lemma norm_shear (hε : ε ≠ 0) (v : Plane) : ‖shear u ε hε v‖ = √((v 0 + u * v 1) ^ 2 + (ε * v 1) ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]; rfl

/-- The kernel of the linear form `(1, u)`. -/
@[irreducible] noncomputable def lineKer (β u : ℝ) (v : Plane) : ℝ≥0∞ := ENNReal.ofReal (|v 0 + u * v 1| ^ (-β))

/-- The double integral of the kernel of the linear form `(1, u)`. -/
noncomputable def lineEn (β u : ℝ) (A : Set Plane) : ℝ≥0∞ := ∫⁻ x in A, ∫⁻ y in A, lineKer β u (x - y)

lemma measurable_lineKer (β : ℝ) : Measurable fun p : ℝ × Plane => lineKer β p.1 p.2 := by
  unfold lineKer; fun_prop

lemma measurable_lineKer_sub (β : ℝ) : Measurable fun p : (ℝ × Plane) × Plane => lineKer β p.1.1 (p.1.2 - p.2) :=
  (measurable_lineKer β).comp (f := fun p : (ℝ × Plane) × Plane => (p.1.1, p.1.2 - p.2)) (by fun_prop)

lemma measurable_linePot (β : ℝ) (A : Set Plane) : Measurable fun q : ℝ × Plane => ∫⁻ y in A, lineKer β q.1 (q.2 - y) :=
  (measurable_lineKer_sub β).lintegral_prod_right'

lemma measurable_lineEn (β : ℝ) (A : Set Plane) : Measurable fun u => lineEn β u A :=
  (measurable_linePot β A).lintegral_prod_right'

/-- **The double integral of an elliptic kernel as a mixture.** -/
theorem lintegral_lineEn (hy : 0 < y) (β : ℝ) (A : Set Plane) :
    ∫⁻ u, ENNReal.ofReal (mixDen β y u) * lineEn β u A = mixMass β * linEn β (shear 0 y hy.ne') A := by
  have m := measurable_lineKer β
  have m0 : ∀ u x, Measurable fun y : Plane => lineKer β u (x - y) := fun u x =>
    m.comp (f := fun y : Plane => (u, x - y)) (by fun_prop)
  have m1 : ∀ u, Measurable fun x : Plane => ∫⁻ y in A, lineKer β u (x - y) := fun u =>
    (measurable_linePot β A).comp (f := fun x : Plane => (u, x)) (by fun_prop)
  have md := (measurable_mixDen β y).ennreal_ofReal
  have mix : ∀ v : Plane, ∫⁻ u, ENNReal.ofReal (mixDen β y u) * lineKer β u v =
      mixMass β * ENNReal.ofReal (‖shear 0 y hy.ne' v‖ ^ (-β)) := fun v => by
    simp only [lineKer, lintegral_mixDen hy, norm_shear, zero_mul, add_zero]
  have ms : Measurable fun v : Plane => ENNReal.ofReal (‖shear 0 y hy.ne' v‖ ^ (-β)) := by simp only [norm_shear]; fun_prop
  unfold lineEn linEn
  calc _ = ∫⁻ u, ∫⁻ x in A, ENNReal.ofReal (mixDen β y u) * ∫⁻ y in A, lineKer β u (x - y) := by
        refine lintegral_congr fun u => ?_
        rw [lintegral_const_mul _ (m1 u)]
    _ = ∫⁻ x in A, ∫⁻ u, ENNReal.ofReal (mixDen β y u) * ∫⁻ y in A, lineKer β u (x - y) :=
        lintegral_lintegral_swap ((md.comp measurable_fst).mul (measurable_linePot β A)).aemeasurable
    _ = ∫⁻ x in A, ∫⁻ y' in A, ∫⁻ u, ENNReal.ofReal (mixDen β y u) * lineKer β u (x - y') := by
        refine lintegral_congr fun x => ?_
        rw [← lintegral_lintegral_swap]
        · refine lintegral_congr fun u => ?_
          rw [lintegral_const_mul _ (m0 u x)]
        · exact ((md.comp measurable_fst).mul (m.comp (f := fun q : ℝ × Plane => (q.1, x - q.2)) (by fun_prop))).aemeasurable
    _ = _ := by
        simp only [mix]
        rw [← lintegral_const_mul]
        · refine lintegral_congr fun x => ?_
          rw [lintegral_const_mul]
          exact ms.comp (measurable_const.sub measurable_id)
        · exact (ms.comp (measurable_fst.sub measurable_snd)).lintegral_prod_right'

/-- A line is a null set. -/
lemma ae_form_ne' (u : ℝ) : ∀ᵐ v : Plane, v 0 + u * v 1 ≠ 0 := by
  set f : Plane →ₗ[ℝ] ℝ := (EuclideanSpace.proj 0 : Plane →L[ℝ] ℝ).toLinearMap + u • (EuclideanSpace.proj 1 : Plane →L[ℝ] ℝ).toLinearMap with hf
  have h := Measure.addHaar_submodule (volume : Measure Plane) (LinearMap.ker f) (fun h => by
    have : (!₂[1, 0] : Plane) ∈ LinearMap.ker f := h ▸ Submodule.mem_top
    rw [LinearMap.mem_ker] at this
    simp [hf] at this)
  rw [ae_iff]
  convert h using 2
  ext v; simp [hf]

lemma ae_form_ne (u : ℝ) (x : Plane) : ∀ᵐ y : Plane, (x - y) 0 + u * (x - y) 1 ≠ 0 :=
  (Measure.measurePreserving_sub_left (volume : Measure Plane) x).quasiMeasurePreserving.ae (ae_form_ne' u)

lemma linEn_shear_le (hε : ε ≠ 0) (hβ : 0 ≤ β) : linEn β (shear u ε hε) A ≤ lineEn β u A := by
  refine lintegral_mono fun x => lintegral_mono_ae ?_
  filter_upwards [ae_restrict_of_ae (ae_form_ne u x)] with y hy
  rw [lineKer]
  refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos (abs_pos.2 hy) ?_ (neg_nonpos.2 hβ))
  rw [norm_shear]
  exact Real.abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))

lemma lineEn_le_liminf (hβ : 0 < β) : lineEn β u A ≤ liminf (fun n : ℕ => linEn β (shear u (1 / (n + 1)) (by positivity)) A) atTop := by
  have key : ∀ v : Plane, lineKer β u v ≤
      liminf (fun n : ℕ => ENNReal.ofReal (‖shear u (1 / ((n : ℝ) + 1)) (by positivity) v‖ ^ (-β))) atTop := fun v => by
    unfold lineKer
    by_cases h : v 0 + u * v 1 = 0
    · rw [h, abs_zero, Real.zero_rpow (by linarith), ENNReal.ofReal_zero]; exact zero_le
    refine (Tendsto.liminf_eq ?_).ge
    refine (ENNReal.continuous_ofReal.tendsto _).comp ?_
    simp only [norm_shear]
    have h1 : Tendsto (fun n : ℕ => √((v 0 + u * v 1) ^ 2 + (1 / ((n : ℝ) + 1) * v 1) ^ 2)) atTop (𝓝 |v 0 + u * v 1|) := by
      have h2 := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (v 1)).pow 2
      have h3 := (h2.const_add ((v 0 + u * v 1) ^ 2)).sqrt
      simpa [Real.sqrt_sq_eq_abs] using h3
    exact h1.rpow_const (Or.inl (abs_pos.2 h).ne')
  have ms : ∀ n : ℕ, Measurable fun v : Plane => ENNReal.ofReal (‖shear u (1 / ((n : ℝ) + 1)) (by positivity) v‖ ^ (-β)) := fun n => by
    simp only [norm_shear]; fun_prop
  unfold lineEn linEn
  refine le_trans ?_ (lintegral_liminf_le fun n => ((ms n).comp (measurable_fst.sub measurable_snd)).lintegral_prod_right')
  refine lintegral_mono fun x => le_trans ?_ (lintegral_liminf_le fun n => (ms n).comp (measurable_const.sub measurable_id))
  exact lintegral_mono fun y => key (x - y)

/-- **Logarithmic concavity for the linear forms.** -/
theorem lineEn_mul_le (hBM : ∀ q ∈ Icc (1 : ℝ) 3, LogBrunnMinkowski q) (hβ : 0 < β) (hβ1 : β ≤ 1) (hP : IsPolygon w c) (z : ι → ℝ) (t : ℝ) :
    lineEn β u (wulff w fun i => c i - t * z i) * lineEn β u (wulff w fun i => c i + t * z i) ≤ lineEn β u (wulff w c) ^ 2 := by
  refine (mul_le_mul' (lineEn_le_liminf hβ) (lineEn_le_liminf hβ)).trans (ENNReal.le_liminf_mul.trans ?_)
  refine liminf_le_of_le (by isBoundedDefault) fun b hb => ?_
  obtain ⟨n, hn⟩ := hb.exists
  refine hn.trans ((linEn_mul_le hBM hβ.le hβ1 hP z t).trans ?_)
  gcongr
  exact linEn_shear_le _ hβ.le

end InverseConstants
