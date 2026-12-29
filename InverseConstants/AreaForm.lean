/-
Copyright (c) 2026 YK-math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: YK-math
-/
module


public import InverseConstants.WidEnergy
public import InverseConstants.Face
public import InverseConstants.CellWeight

@[expose] public section

/-!
# The area as a quadratic form of the support function

For a positive Lipschitz function `g` of the direction the integral of `g² - g'²` over a half turn is at most the area of the Wulff shape
of `g`, and for the support function of a body there is equality.
-/

open Set Filter Topology MeasureTheory
open scoped NNReal Pointwise

namespace InverseConstants

variable {f g ψ : ℝ → ℝ} {K L : Set Plane}

/-- Lipschitz functions with period `π`. -/
structure PerLip (g : ℝ → ℝ) : Prop where
  lip : ∃ R : ℝ≥0, LipschitzWith R g
  per : Function.Periodic g Real.pi

/-- The quadratic form `∫ (g² - g'²)` over a half turn. -/
noncomputable def angForm (g : ℝ → ℝ) : ℝ := ∫ θ in (0 : ℝ)..Real.pi, (g θ ^ 2 - deriv g θ ^ 2)

namespace PerLip

lemma continuous (h : PerLip g) : Continuous g := h.lip.choose_spec.continuous

lemma bdd (h : PerLip g) : ∃ M, 0 ≤ M ∧ ∀ θ, |g θ| ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := Real.pi)).exists_bound_of_continuousOn h.continuous.continuousOn
  have h0 := (norm_nonneg _).trans (hM 0 ⟨le_rfl, Real.pi_pos.le⟩)
  refine ⟨M, h0, fun θ => ?_⟩
  obtain ⟨y, hy, e⟩ := h.per.exists_mem_Ico₀ Real.pi_pos θ
  rw [e]; exact hM y ⟨hy.1, hy.2.le⟩

lemma deriv_bdd (h : PerLip g) : ∃ M, 0 ≤ M ∧ ∀ θ, |deriv g θ| ≤ M := by
  obtain ⟨R, hR⟩ := h.lip
  exact ⟨R, R.2, fun θ => by rw [← Real.norm_eq_abs]; exact norm_deriv_le_of_lipschitz hR⟩

lemma ae_diff (h : PerLip g) : ∀ᵐ θ, DifferentiableAt ℝ g θ := h.lip.choose_spec.ae_differentiableAt_real

lemma ac (h : PerLip g) (a b : ℝ) : AbsolutelyContinuousOnInterval g a b := by
  obtain ⟨R, hR⟩ := h.lip
  exact (hR.lipschitzOnWith (s := uIcc a b)).absolutelyContinuousOnInterval

lemma deriv_per (h : PerLip g) : Function.Periodic (deriv g) Real.pi := fun θ => by
  rw [← deriv_comp_add_const]; congr 1; funext x; exact h.per x

lemma of_lip {R : ℝ} (h : ∀ x y, |g x - g y| ≤ R * |x - y|) (hp : Function.Periodic g Real.pi) : PerLip g := by
  refine ⟨⟨R.toNNReal, LipschitzWith.of_dist_le_mul fun x y => ?_⟩, hp⟩
  rw [Real.dist_eq, Real.dist_eq]
  exact (h x y).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))

lemma lip' (h : PerLip g) : ∃ R : ℝ, 0 ≤ R ∧ ∀ x y, |g x - g y| ≤ R * |x - y| := by
  obtain ⟨R, hR⟩ := h.lip
  exact ⟨R, R.2, fun x y => by have := hR.dist_le_mul x y; rwa [Real.dist_eq, Real.dist_eq] at this⟩

lemma const (a : ℝ) : PerLip fun _ => a := of_lip (R := 0) (by simp) fun _ => rfl

lemma add (hf : PerLip f) (hg : PerLip g) : PerLip fun θ => f θ + g θ := by
  obtain ⟨A, -, hA⟩ := hf.lip'
  obtain ⟨B, -, hB⟩ := hg.lip'
  refine of_lip (R := A + B) (fun x y => ?_) fun x => by simp only [hf.per x, hg.per x]
  rw [show f x + g x - (f y + g y) = (f x - f y) + (g x - g y) by ring]
  refine (abs_add_le _ _).trans ?_
  linarith [hA x y, hB x y]

lemma mul (hf : PerLip f) (hg : PerLip g) : PerLip fun θ => f θ * g θ := by
  obtain ⟨A, -, hA⟩ := hf.lip'
  obtain ⟨B, -, hB⟩ := hg.lip'
  obtain ⟨M, M0, hM⟩ := hf.bdd
  obtain ⟨N, N0, hN⟩ := hg.bdd
  refine of_lip (R := A * N + M * B) (fun x y => ?_) fun x => by simp only [hf.per x, hg.per x]
  rw [show f x * g x - f y * g y = (f x - f y) * g x + f y * (g x - g y) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have h1 := mul_le_mul (hA x y) (hN x) (abs_nonneg _) ((abs_nonneg _).trans (hA x y))
  have h2 := mul_le_mul (hM y) (hB x y) (abs_nonneg _) M0
  linarith

lemma const_mul (hf : PerLip f) (a : ℝ) : PerLip fun θ => a * f θ := (const a).mul hf

lemma sub (hf : PerLip f) (hg : PerLip g) : PerLip fun θ => f θ - g θ := by
  have := hf.add (hg.const_mul (-1)); simpa [sub_eq_add_neg] using this

/-- Composition with a function which is Lipschitz on the range. -/
lemma comp (hg : PerLip g) {F : ℝ → ℝ} {s : Set ℝ} {C : ℝ≥0} (hF : LipschitzOnWith C F s) (hs : ∀ θ, g θ ∈ s) : PerLip fun θ => F (g θ) := by
  obtain ⟨A, -, hA⟩ := hg.lip'
  refine of_lip (R := C * A) (fun x y => ?_) fun x => by simp only [hg.per x]
  have := hF.dist_le_mul _ (hs x) _ (hs y)
  rw [Real.dist_eq, Real.dist_eq] at this
  refine this.trans ?_
  rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hA x y) C.2

/-- Composition with a function which is continuously differentiable on a neighbourhood of an interval containing the range. -/
lemma comp_C1 (hg : PerLip g) {F F' : ℝ → ℝ} {m M : ℝ} (hF : ∀ x ∈ Icc m M, HasDerivAt F (F' x) x) (hF' : ContinuousOn F' (Icc m M))
    (hs : ∀ θ, g θ ∈ Icc m M) : PerLip fun θ => F (g θ) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := m) (b := M)).exists_bound_of_continuousOn hF'
  refine hg.comp (s := Icc m M) (C := C.toNNReal) ?_ hs
  refine (convex_Icc m M).lipschitzOnWith_of_nnnorm_hasDerivWithin_le (fun x hx => (hF x hx).hasDerivWithinAt) fun x hx => ?_
  rw [← NNReal.coe_le_coe, coe_nnnorm]
  exact (hC x hx).trans (le_max_left _ _)

lemma inv (hg : PerLip g) {m : ℝ} (hm : 0 < m) (hs : ∀ θ, m ≤ g θ) : PerLip fun θ => (g θ)⁻¹ := by
  obtain ⟨M, -, hM⟩ := hg.bdd
  refine hg.comp_C1 (F := fun x => x⁻¹) (F' := fun x => -(x ^ 2)⁻¹) (m := m) (M := M) (fun x hx => hasDerivAt_inv (hm.trans_le hx.1).ne') ?_
    fun θ => ⟨hs θ, (le_abs_self _).trans (hM θ)⟩
  exact ContinuousOn.neg (ContinuousOn.inv₀ (by fun_prop) fun x hx => (pow_pos (hm.trans_le hx.1) 2).ne')

lemma exp (hg : PerLip g) : PerLip fun θ => Real.exp (g θ) := by
  obtain ⟨M, -, hM⟩ := hg.bdd
  exact hg.comp_C1 (F := Real.exp) (F' := Real.exp) (m := -M) (M := M) (fun x _ => Real.hasDerivAt_exp x) Real.continuous_exp.continuousOn
    fun θ => abs_le.1 (hM θ)

lemma log (hg : PerLip g) {m : ℝ} (hm : 0 < m) (hs : ∀ θ, m ≤ g θ) : PerLip fun θ => Real.log (g θ) := by
  obtain ⟨M, -, hM⟩ := hg.bdd
  refine hg.comp_C1 (F := Real.log) (F' := fun x => x⁻¹) (m := m) (M := M) (fun x hx => Real.hasDerivAt_log (hm.trans_le hx.1).ne') ?_
    fun θ => ⟨hs θ, (le_abs_self _).trans (hM θ)⟩
  exact ContinuousOn.inv₀ (by fun_prop) fun x hx => (hm.trans_le hx.1).ne'

end PerLip

lemma intervalIntegrable_of_bdd {F : ℝ → ℝ} {M : ℝ} (hF : Measurable F) (h : ∀ θ, |F θ| ≤ M) (a b : ℝ) :
    IntervalIntegrable F volume a b := by
  refine (intervalIntegrable_const (c := M)).mono_fun hF.aestronglyMeasurable (ae_of_all _ fun θ => ?_)
  change |F θ| ≤ |M|; exact (h θ).trans (le_abs_self _)

namespace PerLip

lemma ii_deriv_mul (hf : PerLip f) {F : ℝ → ℝ} {M : ℝ} (hF : Measurable F) (h : ∀ θ, |F θ| ≤ M) (a b : ℝ) :
    IntervalIntegrable (fun θ => _root_.deriv f θ * F θ) volume a b := by
  obtain ⟨N, N0, hN⟩ := hf.deriv_bdd
  refine intervalIntegrable_of_bdd (M := N * M) ((measurable_deriv f).mul hF) (fun θ => ?_) a b
  change |_root_.deriv f θ * F θ| ≤ _; rw [abs_mul]; exact mul_le_mul (hN θ) (h θ) (abs_nonneg _) N0

lemma ii_deriv_mul_deriv (hf : PerLip f) (hg : PerLip g) (a b : ℝ) :
    IntervalIntegrable (fun θ => _root_.deriv f θ * _root_.deriv g θ) volume a b := by
  obtain ⟨N, N0, hN⟩ := hg.deriv_bdd
  exact hf.ii_deriv_mul (measurable_deriv g) hN a b

lemma ii_deriv_sq (hf : PerLip f) (a b : ℝ) : IntervalIntegrable (fun θ => _root_.deriv f θ ^ 2) volume a b := by
  simpa [sq] using hf.ii_deriv_mul_deriv hf a b

lemma ii (hf : PerLip f) (a b : ℝ) : IntervalIntegrable f volume a b := hf.continuous.intervalIntegrable _ _

lemma angForm_eq (hf : PerLip f) : angForm f = (∫ θ in (0 : ℝ)..Real.pi, f θ ^ 2) - ∫ θ in (0 : ℝ)..Real.pi, _root_.deriv f θ ^ 2 :=
  intervalIntegral.integral_sub ((hf.continuous.pow 2).intervalIntegrable _ _) (hf.ii_deriv_sq _ _)

end PerLip

/-- Integration by parts against one edge. -/
lemma integral_edge (hψ : PerLip ψ) (a : ℝ) :
    ∫ θ in (0 : ℝ)..Real.pi, (deriv ψ θ * -(sg (Real.sin (a - θ)) * Real.cos (a - θ)) - ψ θ * |Real.sin (a - θ)|) = -(2 * ψ a) := by
  have hp := Real.pi_pos
  set F : ℝ → ℝ := fun θ => deriv ψ θ * -(sg (Real.sin (a - θ)) * Real.cos (a - θ)) - ψ θ * |Real.sin (a - θ)| with hF
  -- away from the zeros the integrand has period `π`
  set F₁ : ℝ → ℝ := fun θ => deriv ψ θ * -(Real.sign (Real.sin (a - θ)) * Real.cos (a - θ)) - ψ θ * |Real.sin (a - θ)| with hF₁
  have e1 : ∀ᵐ θ : ℝ, F θ = F₁ θ := by
    filter_upwards [(countable_sin_zero a).ae_notMem volume] with θ h
    simp only [hF, hF₁, sign_eq_sg h]
  have hper : Function.Periodic F₁ Real.pi := fun θ => by
    simp only [hF₁]
    rw [hψ.deriv_per θ, hψ.per θ, show a - (θ + Real.pi) = a - θ - Real.pi by ring, Real.sin_sub_pi, Real.cos_sub_pi, abs_neg, Real.sign_neg]
    ring
  rw [intervalIntegral.integral_congr_ae (e1.mono fun θ h _ => h)]
  have h2 := hper.intervalIntegral_add_eq 0 a
  rw [zero_add] at h2
  rw [h2]
  have hac : AbsolutelyContinuousOnInterval (fun θ => ψ θ * Real.cos (a - θ)) a (a + Real.pi) := by
    refine (hψ.ac _ _).mul ?_
    have : ContDiff ℝ 1 fun θ : ℝ => Real.cos (a - θ) := by fun_prop
    exact this.contDiffOn.absolutelyContinuousOnInterval
  have h3 := hac.integral_deriv_eq_sub
  rw [show a - (a + Real.pi) = -Real.pi by ring, Real.cos_neg, Real.cos_pi, sub_self, Real.cos_zero, hψ.per a] at h3
  rw [show -(2 * ψ a) = ψ a * -1 - ψ a * 1 by ring, ← h3]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [hψ.ae_diff, (countable_singleton (a + Real.pi)).ae_notMem volume] with θ hd hne hθ
  rw [uIoc_of_le (by linarith)] at hθ
  have h1 : 0 < Real.sin (θ - a) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by have := lt_of_le_of_ne hθ.2 hne; linarith)
  have h4 : Real.sin (a - θ) < 0 := by rw [← neg_sub, Real.sin_neg]; linarith
  have d2 : HasDerivAt (fun θ => Real.cos (a - θ)) (Real.sin (a - θ)) θ := by
    simpa using ((hasDerivAt_id θ).const_sub a).cos
  have d3 : deriv (fun θ => ψ θ * Real.cos (a - θ)) θ = _ := (hd.hasDerivAt.mul d2).deriv
  rw [d3]
  simp only [hF₁, Real.sign_of_neg h4, abs_of_neg h4]
  ring

variable {ι : Type} [Fintype ι] {u : ι → Dir} {α x : ι → ℝ} {c : ι → ℝ}

/-- Integration by parts against a zonotope. -/
lemma integral_wid_form (hψ : PerLip ψ) :
    ∫ θ in (0 : ℝ)..Real.pi, (deriv ψ θ * wid1 α x θ - ψ θ * wid α x θ) = -∑ i, x i * ψ (α i) := by
  have e : ∀ θ, deriv ψ θ * wid1 α x θ - ψ θ * wid α x θ =
      ∑ i, (2⁻¹ * x i) * (deriv ψ θ * -(sg (Real.sin (α i - θ)) * Real.cos (α i - θ)) - ψ θ * |Real.sin (α i - θ)|) := fun θ => by
    rw [wid1, wid, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [e]
  have m : ∀ i, Measurable fun θ => -(sg (Real.sin (α i - θ)) * Real.cos (α i - θ)) := fun i => by
    have : Measurable sg := by unfold sg; exact Measurable.ite measurableSet_Ioi measurable_const measurable_const
    exact ((this.comp (by fun_prop)).mul (by fun_prop)).neg
  rw [intervalIntegral.integral_finsetSum fun i _ => ?_, ← Finset.sum_neg_distrib]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [intervalIntegral.integral_const_mul, integral_edge hψ]; ring
  · refine IntervalIntegrable.const_mul ((hψ.ii_deriv_mul (M := 1) (m i) (fun θ => ?_) _ _).sub
      ((hψ.continuous.mul (by fun_prop)).intervalIntegrable _ _)) _
    rcases sg_eq (Real.sin (α i - θ)) with h | h <;> simp [h, Real.abs_cos_le_one]

lemma IsBody.perLip_supp (hK : IsBody K) : PerLip fun t : ℝ => supp K (t : Dir) :=
  ⟨hK.lipschitz_supp, fun t => by simp only [AddCircle.coe_add_period]⟩

lemma IsBody.exists_le_supp (hK : IsBody K) : ∃ m > 0, ∀ θ, m ≤ supp K θ := by
  obtain ⟨i, j, -, hj, -⟩ := exists_extreme hK.continuous_supp
  exact ⟨supp K j, hK.supp_pos j, hj⟩

lemma ae_hasDerivAt_wid : ∀ᵐ θ : ℝ, HasDerivAt (wid α x) (wid1 α x θ) θ := by
  filter_upwards [ae_all_iff.2 fun i => (countable_sin_zero (α i)).ae_notMem volume] with θ h
  exact hasDerivAt_wid h

/-- **The quadratic form is at most a sum over the edges of any polygon.** -/
lemma IsNet.angForm_le (H : IsNet α u c) (hg : PerLip g) : angForm g ≤ ∑ i, edgeLen α u c i * (g (α i) ^ 2 / supp (wulff u c) (u i)) := by
  have hB := H.isBody
  set w : ℝ → ℝ := fun t => supp (wulff u c) (t : Dir) with hw
  have ew : w = wid α (edgeLen α u c) := by funext t; exact (H.wid_eq t).symm
  have hwL : PerLip w := hB.perLip_supp
  obtain ⟨m, hm, hmw⟩ := hB.exists_le_supp
  have hψ : PerLip fun θ => g θ * g θ * (w θ)⁻¹ := (hg.mul hg).mul (hwL.inv hm fun θ => hmw _)
  have key := integral_wid_form (α := α) (x := edgeLen α u c) hψ
  have hs : ∑ i, edgeLen α u c i * (g (α i) ^ 2 / supp (wulff u c) (u i)) = ∑ i, edgeLen α u c i * (g (α i) * g (α i) * (w (α i))⁻¹) :=
    Finset.sum_congr rfl fun i _ => by simp only [hw, H.ang i, div_eq_mul_inv, sq]
  rw [hs, ← neg_neg (∑ i, _), ← key, ← intervalIntegral.integral_neg]
  have dw : ∀ᵐ θ : ℝ, HasDerivAt w (wid1 α (edgeLen α u c) θ) θ := by rw [ew]; exact ae_hasDerivAt_wid
  obtain ⟨M, -, hM⟩ : ∃ M, 0 ≤ M ∧ ∀ θ, |wid1 α (edgeLen α u c) θ| ≤ M := ⟨_, by positivity, abs_wid1_le (α := α) (x := edgeLen α u c)⟩
  refine intervalIntegral.integral_mono_ae_restrict Real.pi_pos.le (((hg.continuous.pow 2).intervalIntegrable _ _).sub (hg.ii_deriv_sq _ _))
    ((hψ.ii_deriv_mul measurable_wid1 hM _ _).sub ((hψ.continuous.mul (by rw [← ew]; exact hwL.continuous)).intervalIntegrable _ _)).neg
    (ae_restrict_of_ae ?_)
  filter_upwards [hg.ae_diff, dw] with θ h1 h2
  have hw0 : w θ ≠ 0 := (hm.trans_le (hmw _)).ne'
  have d := ((h1.hasDerivAt.mul h1.hasDerivAt).mul (h2.inv hw0)).deriv
  have d' : deriv (fun θ => g θ * g θ * (w θ)⁻¹) θ = _ := d
  rw [d', ← ew]
  have e : -(((deriv g θ * g θ + g θ * deriv g θ) * (w θ)⁻¹ + g θ * g θ * (-wid1 α (edgeLen α u c) θ / w θ ^ 2)) * wid1 α (edgeLen α u c) θ -
      g θ * g θ * (w θ)⁻¹ * w θ) = g θ ^ 2 - deriv g θ ^ 2 + (deriv g θ - g θ * wid1 α (edgeLen α u c) θ / w θ) ^ 2 := by
    field_simp; ring
  refine le_of_le_of_eq ?_ e.symm
  linarith [sq_nonneg (deriv g θ - g θ * wid1 α (edgeLen α u c) θ / w θ)]

/-- The quadratic form of the support function of a polygon is the area. -/
lemma IsNet.angForm_supp (H : IsNet α u c) : angForm (fun t : ℝ => supp (wulff u c) (t : Dir)) = (volume (wulff u c)).toReal := by
  have ew : (fun t : ℝ => supp (wulff u c) (t : Dir)) = wid α (edgeLen α u c) := by funext t; exact (H.wid_eq t).symm
  rw [← H.area_eq, ew, angForm, ← neg_neg (pol _ _ _), ← integral_energy, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [ae_hasDerivAt_wid (α := α) (x := edgeLen α u c)] with θ h _
  rw [h.deriv]; ring

end InverseConstants
