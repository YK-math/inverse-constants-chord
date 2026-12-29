module

public import InverseConstants.TwoPoint

@[expose] public section

/-!
# Stretching a body along the coordinate axes

`stretch t` multiplies the first coordinate by `exp t` and the second one by `exp (-t)`. The two-point form of the chord integral turns
the image of a body into a change of the weight.
-/

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace InverseConstants

variable {K : Set Plane} {q r R t : ℝ}

/-- The linear map with the matrix `diag (exp t, exp (-t))`. -/
noncomputable def stretch (t : ℝ) : Plane →ₗ[ℝ] Plane where
  toFun x := !₂[Real.exp t * x 0, Real.exp (-t) * x 1]
  map_add' x y := by ext i; fin_cases i <;> simp [mul_add]
  map_smul' c x := by ext i; fin_cases i <;> simp [mul_left_comm]

@[simp] lemma stretch_zero_apply (t : ℝ) (x : Plane) : stretch t x 0 = Real.exp t * x 0 := rfl

@[simp] lemma stretch_one_apply (t : ℝ) (x : Plane) : stretch t x 1 = Real.exp (-t) * x 1 := rfl

lemma stretch_neg_stretch (t : ℝ) (x : Plane) : stretch (-t) (stretch t x) = x := by
  ext i; fin_cases i
  · simp [← mul_assoc, ← Real.exp_add]
  · simp [← mul_assoc, ← Real.exp_add]

lemma stretch_stretch_neg (t : ℝ) (x : Plane) : stretch t (stretch (-t) x) = x := by
  have := stretch_neg_stretch (-t) x
  rwa [neg_neg] at this

lemma det_stretch (t : ℝ) : LinearMap.det (stretch t) = 1 := by
  have e : stretch t = (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toLinearMap ∘ₗ
      (Matrix.toLin' (Matrix.diagonal ![Real.exp t, Real.exp (-t)])) ∘ₗ (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toLinearMap := by
    ext x i
    fin_cases i <;> simp
  rw [e]
  have := LinearMap.det_conj (Matrix.toLin' (Matrix.diagonal ![Real.exp t, Real.exp (-t)])) (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm
  simp only [LinearEquiv.symm_symm] at this
  rw [this, Matrix.toLin'_apply', Matrix.det_mulVecLin, Matrix.det_diagonal, Fin.prod_univ_two]
  simp [← Real.exp_add]

lemma continuous_stretch (t : ℝ) : Continuous (stretch t) := (stretch t).continuous_of_finiteDimensional

lemma measurePreserving_stretch (t : ℝ) : MeasurePreserving (stretch t) := by
  refine ⟨(continuous_stretch t).measurable, ?_⟩
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar _ (by rw [det_stretch]; exact one_ne_zero), det_stretch]
  simp

lemma norm_stretch_sq (t : ℝ) (x : Plane) :
    ‖stretch t x‖ ^ 2 = Real.exp (2 * t) * x 0 ^ 2 + Real.exp (-(2 * t)) * x 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [stretch_zero_apply, stretch_one_apply, Real.norm_eq_abs, sq_abs, mul_pow, ← Real.exp_natCast_mul]
  ring_nf

lemma norm_sq_coord (x : Plane) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp

lemma norm_stretch_le (t : ℝ) (x : Plane) : ‖stretch t x‖ ≤ Real.exp |t| * ‖x‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [norm_stretch_sq, mul_pow, norm_sq_coord, ← Real.exp_natCast_mul, mul_add]
  refine add_le_add (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (sq_nonneg _))
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (sq_nonneg _))
  · push_cast; linarith [le_abs_self t]
  · push_cast; linarith [neg_abs_le t]

/-- The image of `K` under `stretch t`. -/
noncomputable def stretched (t : ℝ) (K : Set Plane) : Set Plane := stretch (-t) ⁻¹' K

lemma cov_stretched (hK : MeasurableSet K) (t : ℝ) (d : Plane) : cov (stretched t K) (stretch t d) = cov K d := by
  have hF : Measurable (K.indicator (1 : Plane → ℝ≥0∞)) := measurable_one.indicator hK
  have h := (measurePreserving_stretch (-t)).lintegral_comp (f := fun x => K.indicator (1 : Plane → ℝ≥0∞) x * K.indicator 1 (x + d))
    (hF.mul (hF.comp (measurable_add_const d)))
  rw [cov, cov, ← h]
  refine lintegral_congr fun x => ?_
  have e : stretch (-t) x + d = stretch (-t) (x + stretch t d) := by rw [map_add, stretch_neg_stretch]
  rw [e]
  rfl

lemma isBody_stretched (hK : IsBody K) (t : ℝ) : IsBody (stretched t K) where
  convex := hK.convex.linear_preimage _
  compact := by
    have e : stretched t K = stretch t '' K := by
      ext x; constructor
      · intro h; exact ⟨_, h, stretch_stretch_neg t x⟩
      · rintro ⟨y, hy, rfl⟩
        change stretch (-t) (stretch t y) ∈ K
        rwa [stretch_neg_stretch]
    rw [e]; exact hK.compact.image (continuous_stretch t)
  symm x hx := by
    change stretch (-t) (-x) ∈ K
    rw [map_neg]; exact hK.symm _ hx
  interior_nonempty := by
    refine ⟨0, ?_⟩
    have h : stretch (-t) ⁻¹' interior K ⊆ interior (stretched t K) :=
      preimage_interior_subset_interior_preimage (continuous_stretch _)
    refine h ?_
    change stretch (-t) 0 ∈ interior K
    rw [map_zero]; exact hK.zero_mem_interior

lemma measurable_cov (hK : MeasurableSet K) : Measurable (cov K) := by
  have hF : Measurable (K.indicator (1 : Plane → ℝ≥0∞)) := measurable_one.indicator hK
  exact ((hF.comp measurable_snd).mul (hF.comp (measurable_snd.add measurable_fst))).lintegral_prod_right'

lemma cov_le (hK : MeasurableSet K) (d : Plane) : cov K d ≤ volume K := by
  rw [← lintegral_indicator_one hK]
  refine lintegral_mono fun x => ?_
  refine (mul_le_mul_right (indicator_le_self' (fun _ _ => zero_le) _) _).trans ?_
  simp

/-- The chord integral of the image under `stretch t`. -/
lemma IsBody.ofReal_chordInt_stretched (hK : IsBody K) (hq : 1 < q) (t : ℝ) :
    ENNReal.ofReal (chordInt q (stretched t K)) =
      ENNReal.ofReal (q * (q - 1) / 2) * ∫⁻ d, ENNReal.ofReal (‖stretch t d‖ ^ (q - 3)) * cov K d := by
  rw [(isBody_stretched hK t).ofReal_chordInt_eq hq]
  congr 1
  have m : Measurable fun d => ENNReal.ofReal (‖d‖ ^ (q - 3)) * cov (stretched t K) d :=
    (measurable_norm.pow_const _).ennreal_ofReal.mul (measurable_cov (isBody_stretched hK t).measurableSet)
  rw [← (measurePreserving_stretch t).lintegral_comp m]
  simp only [cov_stretched hK.measurableSet]

end InverseConstants
