module

public import InverseConstants.Polygon
public import InverseConstants.Defs
public import InverseConstants.Lines
public import InverseConstants.Variation

@[expose] public section

/-!
# Logarithmic functionals and their second variation on polygons

The properties of the averaged logarithmic chord functional that are used for the comparison of the three infima are
collected in the structure `LogFunctional`: monotonicity, the behaviour under dilation, concavity along logarithmic
interpolation of support functions, the first variation, and twice differentiable dependence on the logarithmic support
numbers of a polygon. We compute the first variation measure and the negative Hessian on polygons.
-/

open Set Filter Topology MeasureTheory Matrix
open scoped Pointwise ContDiff

namespace InverseConstants

/-- A functional `Φ` of planar bodies with first variation measures `η`. -/
structure LogFunctional (Φ : Set Plane → ℝ) (η : Set Plane → Measure Dir) : Prop where
  mono : ∀ {K L}, IsBody K → IsBody L → K ⊆ L → Φ K ≤ Φ L
  dilate : ∀ {K}, IsBody K → ∀ s, Φ (Real.exp s • K) = Φ K + s
  concave : ∀ {K L}, IsBody K → IsBody L → ∀ {t : ℝ}, 0 ≤ t → t ≤ 1 →
    (1 - t) * Φ K + t * Φ L ≤ Φ (wulff id (interp (logSupp K) (logSupp L) t))
  prob : ∀ {K}, IsBody K → IsProbabilityMeasure (η K)
  deriv : ∀ {K}, IsBody K → ∀ {v : Dir → ℝ}, Continuous v →
    HasDerivAt (fun t : ℝ => Φ (wulff id fun θ => logSupp K θ + t * v θ)) (∫ θ, v θ ∂η K) 0
  smooth : ∀ {ι : Type} [Fintype ι] {u : ι → Dir} {c : ι → ℝ}, IsPolygon u c →
    TwiceDiffAt (fun c' => Φ (wulff u c')) c

/-! ### Dilations and the oscillation -/

lemma IsBody.exp_smul {K : Set Plane} (hK : IsBody K) (s : ℝ) : IsBody (Real.exp s • K) := by
  rw [← hK.wulff_logSupp, smul_wulff]
  exact isBody_wulff_id (hK.continuous_logSupp.add continuous_const)

lemma supp_le_of_subset {K L : Set Plane} (hK : IsBody K) (hL : IsBody L) {s : ℝ} (h : K ⊆ Real.exp s • L) (θ : Dir) :
    supp K θ ≤ Real.exp s * supp L θ := by
  refine hK.supp_le fun x hx => ?_
  obtain ⟨y, hy, rfl⟩ := h hx
  simp only [proj_smul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left (hL.proj_le_supp hy θ) (Real.exp_pos _).le

lemma halfOsc_eq_of {ι : Type*} {z : ι → ℝ} {i j : ι} (hi : ∀ k, z k ≤ z i) (hj : ∀ k, z j ≤ z k) :
    halfOsc z = (z i - z j) / 2 := by
  have : Nonempty ι := ⟨i⟩
  have h1 : ⨆ k, z k = z i := le_antisymm (ciSup_le hi) (le_ciSup (f := z) ⟨z i, by rintro _ ⟨k, rfl⟩; exact hi k⟩ i)
  have h2 : ⨅ k, z k = z j := le_antisymm (ciInf_le (f := z) ⟨z j, by rintro _ ⟨k, rfl⟩; exact hj k⟩ j) (le_ciInf hj)
  rw [halfOsc, h1, h2]

lemma exists_extreme {w : Dir → ℝ} (hw : Continuous w) :
    ∃ i j, (∀ k, w k ≤ w i) ∧ (∀ k, w j ≤ w k) ∧ halfOsc w = (w i - w j) / 2 := by
  obtain ⟨i, -, hi⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hw.continuousOn
  obtain ⟨j, -, hj⟩ := isCompact_univ.exists_isMinOn univ_nonempty hw.continuousOn
  have hi' : ∀ k, w k ≤ w i := fun k => hi (mem_univ k)
  have hj' : ∀ k, w j ≤ w k := fun k => hj (mem_univ k)
  exact ⟨i, j, hi', hj', halfOsc_eq_of hi' hj'⟩

/-! ### The second variation on polygons -/

/-- The negative Hessian of `Φ` in the logarithmic support numbers. -/
noncomputable def hess (Φ : Set Plane → ℝ) {ι : Type} [Fintype ι] [DecidableEq ι] (u : ι → Dir) (c : ι → ℝ) :
    Matrix ι ι ℝ :=
  Matrix.of fun i j => -fderiv ℝ (fderiv ℝ fun c' => Φ (wulff u c')) c (Pi.single i 1) (Pi.single j 1)

/-- The weight of the first variation at the normal `u i`. -/
noncomputable def weight (Φ : Set Plane → ℝ) {ι : Type} [Fintype ι] [DecidableEq ι] (u : ι → Dir) (c : ι → ℝ) (i : ι) :
    ℝ := fderiv ℝ (fun c' => Φ (wulff u c')) c (Pi.single i 1)

section Polygon

variable {Φ : Set Plane → ℝ} {η : Set Plane → Measure Dir} (H : LogFunctional Φ η)

include H

lemma LogFunctional.le_add {K L : Set Plane} (hK : IsBody K) (hL : IsBody L) {s : ℝ} (h : K ⊆ Real.exp s • L) :
    Φ K ≤ Φ L + s := by
  rw [← H.dilate hL s]; exact H.mono hK (hL.exp_smul s) h

lemma LogFunctional.wulff_le_add {ι : Type*} {u : ι → Dir} {c c' : ι → ℝ} (hK : IsBody (wulff u c))
    (hL : IsBody (wulff u c')) {s : ℝ} (h : ∀ i, c i ≤ c' i + s) : Φ (wulff u c) ≤ Φ (wulff u c') + s :=
  H.le_add hK hL (by rw [smul_wulff]; exact wulff_mono h)

variable {ι : Type} [Fintype ι] {u : ι → Dir} {c : ι → ℝ}

lemma LogFunctional.curv_eq_fderiv (hP : IsPolygon u c) (z : ι → ℝ) :
    curv Φ u c z = -fderiv ℝ (fderiv ℝ fun c' => Φ (wulff u c')) c z z := by
  have h := iteratedDeriv_line (H.smooth hP) z 0
  rw [curv, ← h]
  congr 2
  funext t; congr 2; funext i; simp

/-- The midpoint deficit on a polygon, divided by the square of the parameter, converges to the second variation. -/
lemma LogFunctional.tendsto_curv (hP : IsPolygon u c) (z : ι → ℝ) :
    Tendsto (fun t : ℝ => 8 * (Φ (wulff u fun i => c i + t / 2 * z i) -
      (Φ (wulff u c) + Φ (wulff u fun i => c i + t * z i)) / 2) / t ^ 2) (𝓝[≠] 0) (𝓝 (curv Φ u c z)) := by
  have h : TwiceDiffAt (fun t : ℝ => Φ (wulff u fun i => c i + t * z i)) 0 := by
    convert twiceDiffAt_line (H.smooth hP) z 0 using 1
    funext t; congr 2; funext i; simp
  have := tendsto_midpoint h
  simpa [curv] using this

omit H [Fintype ι] in
lemma eventually_line {p : (ι → ℝ) → Prop} (h : ∀ᶠ c' in 𝓝 c, p c') (z : ι → ℝ) :
    ∀ᶠ t in 𝓝 (0 : ℝ), p fun i => c i + t * z i := by
  have : Tendsto (fun (t : ℝ) i => c i + t * z i) (𝓝 0) (𝓝 c) := by
    have h : Continuous fun (t : ℝ) i => c i + t * z i := by fun_prop
    simpa using h.tendsto 0
  exact this.eventually h

omit H [Fintype ι] in
/-- The interpolated body of two polygons with the same normals satisfies the interpolated constraints. -/
lemma wulff_interp_subset {c' : ι → ℝ} (hK : IsBody (wulff u c)) (hL : IsBody (wulff u c')) {t : ℝ} (h0 : 0 ≤ t)
    (h1 : t ≤ 1) : wulff id (interp (logSupp (wulff u c)) (logSupp (wulff u c')) t) ⊆
      wulff u fun i => (1 - t) * c i + t * c' i := fun x hx i => by
  refine (hx (u i)).trans (Real.exp_le_exp.2 ?_)
  exact add_le_add (mul_le_mul_of_nonneg_left (logSupp_wulff_le hK i) (by linarith))
    (mul_le_mul_of_nonneg_left (logSupp_wulff_le hL i) h0)

omit H in
lemma continuous_interp {f g : Dir → ℝ} (hf : Continuous f) (hg : Continuous g) (t : ℝ) : Continuous (interp f g t) := by
  unfold interp; fun_prop

lemma LogFunctional.curv_nonneg (hP : IsPolygon u c) (z : ι → ℝ) : 0 ≤ curv Φ u c z := by
  refine ge_of_tendsto (H.tendsto_curv hP z) ?_
  have ev := eventually_line hP.eventually z
  have h2 : Tendsto (fun t : ℝ => t / 2) (𝓝 0) (𝓝 0) := by
    have h : Continuous fun t : ℝ => t / 2 := by fun_prop
    simpa using h.tendsto 0
  have ev2 := h2.eventually ev
  refine (ev.and ev2).filter_mono nhdsWithin_le_nhds |>.mono fun t ⟨h1, h2⟩ => ?_
  have hc := H.concave hP.isBody h1.isBody (t := 1 / 2) (by norm_num) (by norm_num)
  have hs := wulff_interp_subset hP.isBody h1.isBody (t := 1 / 2) (by norm_num) (by norm_num)
  have hm := H.mono (isBody_wulff_id (continuous_interp hP.isBody.continuous_logSupp
    h1.isBody.continuous_logSupp _)) h2.isBody (hs.trans (wulff_mono fun i => le_of_eq (by simp; ring)))
  have : 0 ≤ Φ (wulff u fun i => c i + t / 2 * z i) - (Φ (wulff u c) + Φ (wulff u fun i => c i + t * z i)) / 2 := by
    linarith
  positivity

variable [DecidableEq ι]

omit H in
lemma clm_eq_sum (T : (ι → ℝ) →L[ℝ] ℝ) (z : ι → ℝ) : T z = ∑ i, z i * T (Pi.single i 1) := by
  have e : z = ∑ i, z i • Pi.single i (1 : ℝ) := by
    funext k; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [e]
  simp [map_sum]

omit H in
lemma hess_apply (y z : ι → ℝ) :
    fderiv ℝ (fderiv ℝ fun c' => Φ (wulff u c')) c y z = -(y ⬝ᵥ hess Φ u c *ᵥ z) := by
  set D := fderiv ℝ (fderiv ℝ fun c' => Φ (wulff u c')) c with hD
  have h1 : D y z = ∑ i, y i * D (Pi.single i 1) z := by simpa using clm_eq_sum (D.flip z) y
  rw [h1, dotProduct, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [clm_eq_sum (D (Pi.single i 1)) z, mulVec, dotProduct, ← mul_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [hess, Matrix.of_apply, ← hD]; ring

lemma LogFunctional.curv_eq (hP : IsPolygon u c) (z : ι → ℝ) : curv Φ u c z = z ⬝ᵥ hess Φ u c *ᵥ z := by
  rw [H.curv_eq_fderiv hP, hess_apply, neg_neg]

lemma LogFunctional.hess_symm (hP : IsPolygon u c) : (hess Φ u c).IsSymm := by
  ext i j
  have hs := H.smooth hP
  have := second_derivative_symmetric_of_eventually (hs.near.mono fun x hx => hx.hasFDerivAt) hs.second.hasFDerivAt
    (Pi.single i 1) (Pi.single j 1)
  simp only [hess, Matrix.transpose_apply, Matrix.of_apply]
  rw [this]

lemma LogFunctional.hess_posSemidef (hP : IsPolygon u c) : (hess Φ u c).PosSemidef := by
  refine .of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; exact H.hess_symm hP
  · simpa [← H.curv_eq hP] using H.curv_nonneg hP x

omit [DecidableEq ι] in
/-- Adding the same constant to all logarithmic support numbers adds it to the functional. -/
lemma LogFunctional.fderiv_one (hP : IsPolygon u c) :
    ∀ᶠ c' in 𝓝 c, fderiv ℝ (fun c' => Φ (wulff u c')) c' (fun _ => 1) = 1 := by
  filter_upwards [hP.eventually] with c' h'
  have h1 := (eventually_deriv_line (H.smooth h') (fun _ => 1) 0).self_of_nhds
  have h2 : (fun s : ℝ => Φ (wulff u (c' + (s - 0) • fun _ => (1 : ℝ)))) = fun s => Φ (wulff u c') + s := by
    funext s
    rw [← H.dilate h'.isBody, smul_wulff]
    congr 2; funext i; simp
  rw [h2] at h1
  have h3 := h1.unique ((hasDerivAt_id (0 : ℝ)).const_add _)
  simpa using h3

lemma LogFunctional.hess_one (hP : IsPolygon u c) : hess Φ u c *ᵥ (fun _ => 1) = 0 := by
  funext i
  have h1 := hasDerivAt_fderiv_line (H.smooth hP) (Pi.single i 1) (fun _ => 1) 0
  have hl : Tendsto (fun s : ℝ => c + (s - 0) • Pi.single i (1 : ℝ)) (𝓝 0) (𝓝 c) := by
    have h : Continuous fun s : ℝ => c + (s - 0) • Pi.single i (1 : ℝ) := by fun_prop
    simpa using h.tendsto 0
  have h2 := (h1.congr_of_eventuallyEq
    ((hl.eventually (H.fderiv_one hP)).mono fun t ht => ht.symm)).unique (hasDerivAt_const (0 : ℝ) (1 : ℝ))
  rw [hess_apply] at h2
  simpa using h2

/-! ### The first variation measure of a polygon -/

lemma LogFunctional.weight_nonneg (hP : IsPolygon u c) (i : ι) : 0 ≤ weight Φ u c i := by
  have h1 := (eventually_deriv_line (H.smooth hP) (Pi.single i 1) 0).self_of_nhds
  have hw : fderiv ℝ (fun c' => Φ (wulff u c')) (c + ((0 : ℝ) - 0) • Pi.single i 1) (Pi.single i 1) = weight Φ u c i := by
    simp [weight]
  rw [hw] at h1
  have ht := h1.tendsto_slope.mono_left (nhdsWithin_mono (0 : ℝ) fun x (hx : x ∈ Ioi 0) => ne_of_gt hx)
  refine ge_of_tendsto ht ?_
  have ev := eventually_line hP.eventually (Pi.single i 1)
  filter_upwards [ev.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t h1 ht
  have ht : (0 : ℝ) < t := ht
  have e : c + (t - 0) • Pi.single i (1 : ℝ) = fun k => c k + t * (Pi.single i 1 : ι → ℝ) k := by funext k; simp
  have e0 : c + ((0 : ℝ) - 0) • Pi.single i (1 : ℝ) = c := by simp
  have hm := H.mono hP.isBody h1.isBody (wulff_mono fun k => by
    have : (0 : ℝ) ≤ (Pi.single i 1 : ι → ℝ) k := by by_cases h : k = i <;> simp [h]
    nlinarith)
  rw [slope_def_field, e, e0]
  exact div_nonneg (by linarith) (by linarith)

lemma LogFunctional.integral_eq (hP : IsPolygon u c) {v : Dir → ℝ} (hv : Continuous v) :
    ∫ θ, v θ ∂η (wulff u c) = ∑ i, weight Φ u c i * v (u i) := by
  have hB := hP.isBody
  have h1 := H.deriv hB hv
  have h2 := (eventually_deriv_line (H.smooth hP) (fun i => v (u i)) 0).self_of_nhds
  rw [show c + ((0 : ℝ) - 0) • (fun i => v (u i)) = c by simp, clm_eq_sum] at h2
  have hmin : IsLocalMin (fun t : ℝ => Φ (wulff u (c + (t - 0) • fun i => v (u i))) -
      Φ (wulff id fun θ => logSupp (wulff u c) θ + t * v θ)) 0 := by
    have ev := eventually_line hP.eventually fun i => v (u i)
    filter_upwards [ev] with t ht
    have e : (c + (t - 0) • fun i => v (u i)) = fun k => c k + t * v (u k) := by funext k; simp
    have e0 : (c + ((0 : ℝ) - 0) • fun i => v (u i)) = c := by simp
    have e1 : wulff id (fun θ => logSupp (wulff u c) θ + 0 * v θ) = wulff u c := by simpa using hB.wulff_logSupp
    rw [e, e0, e1, sub_self, sub_nonneg]
    refine H.mono (isBody_wulff_id (hB.continuous_logSupp.add (continuous_const.mul hv))) ht.isBody fun x hx i => ?_
    exact (hx (u i)).trans (Real.exp_le_exp.2 (add_le_add_left (logSupp_wulff_le hB i) _))
  have h3 := hmin.hasDerivAt_eq_zero (h2.sub h1)
  rw [eq_comm, ← sub_eq_zero, ← h3]
  simp only [weight, mul_comm]

/-- The first variation measure of a polygon is carried by its normals. -/
lemma LogFunctional.measure_eq (hP : IsPolygon u c) :
    η (wulff u c) = ∑ i, ENNReal.ofReal (weight Φ u c i) • Measure.dirac (u i) := by
  have := H.prob hP.isBody
  have hfin : ∀ i, IsFiniteMeasure (ENNReal.ofReal (weight Φ u c i) • Measure.dirac (u i)) := fun i =>
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  rw [H.integral_eq hP f.continuous, integral_finsetSum_measure fun i _ => f.integrable _]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (H.weight_nonneg hP i), smul_eq_mul]

/-- The derivative of the first variation weights is minus the Hessian applied to the velocity. -/
lemma LogFunctional.hasDerivAt_weight (hP : IsPolygon u c) (z : ι → ℝ) (i : ι) :
    HasDerivAt (fun t : ℝ => weight Φ u (fun k => c k + t * z k) i) (-(hess Φ u c *ᵥ z) i) 0 := by
  have h := hasDerivAt_fderiv_line (H.smooth hP) z (Pi.single i 1) 0
  rw [hess_apply] at h
  have hs := H.hess_symm hP
  have e : z ⬝ᵥ hess Φ u c *ᵥ Pi.single i 1 = (hess Φ u c *ᵥ z) i := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hs]; simp
  rw [e] at h
  convert h using 1
  funext t; unfold weight; congr 2; funext k; simp

end Polygon

end InverseConstants
