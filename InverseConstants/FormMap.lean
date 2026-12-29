/-
Copyright (c) 2026 YK-math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: YK-math
-/
module

public import InverseConstants.NearCurv
public import InverseConstants.Parallel

@[expose] public section

/-!
# The change of variables given by two edges of a polygon
-/

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace InverseConstants

variable {ι : Type} {α c y : ι → ℝ} {i j : ι} {u : ι → Dir} {K A : Set Plane} {q : ℝ}

/-- The integral against the covariogram as an integral over the pairs of points. -/
lemma lintegral_cov_pair (hK : MeasurableSet K) {φ : Plane → ℝ≥0∞} (hφ : Measurable φ) (he : ∀ v, φ (-v) = φ v) :
    ∫⁻ d, φ d * cov K d = ∫⁻ x in K, ∫⁻ y in K, φ (x - y) := by
  have m1 : Measurable (K.indicator (1 : Plane → ℝ≥0∞)) := measurable_one.indicator hK
  have m2 : Measurable (Function.uncurry fun d x : Plane => φ d * (K.indicator 1 x * K.indicator 1 (x + d))) := by
    unfold Function.uncurry
    exact (hφ.comp measurable_fst).mul ((m1.comp measurable_snd).mul (m1.comp (measurable_snd.add measurable_fst)))
  have e1 : ∀ d, φ d * cov K d = ∫⁻ x, φ d * (K.indicator 1 x * K.indicator 1 (x + d)) := fun d => by
    rw [cov, lintegral_const_mul]
    exact m1.mul (m1.comp (measurable_id.add_const d))
  simp only [e1]
  rw [lintegral_lintegral_swap m2.aemeasurable, ← lintegral_indicator hK]
  refine lintegral_congr fun x => ?_
  by_cases hx : x ∈ K
  · rw [indicator_of_mem hx (fun x => ∫⁻ y in K, φ (x - y)), ← lintegral_indicator hK, ← lintegral_add_left_eq_self (fun y => K.indicator (fun y => φ (x - y)) y) x]
    refine lintegral_congr fun d => ?_
    rw [indicator_of_mem hx, Pi.one_apply, one_mul]
    by_cases hd : x + d ∈ K
    · rw [indicator_of_mem hd, indicator_of_mem hd, Pi.one_apply, mul_one, sub_add_cancel_left, he]
    · rw [indicator_of_notMem hd, indicator_of_notMem hd, mul_zero]
  · rw [indicator_of_notMem hx (fun x => ∫⁻ y in K, φ (x - y))]; simp [indicator_of_notMem hx]

/-- The pair of the forms of two edges. -/
noncomputable def formMap (α c : ι → ℝ) (i j : ι) : Plane →ₗ[ℝ] Plane where
  toFun x := !₂[nform α c i x, nform α c j x]
  map_add' x y := by ext k; fin_cases k <;> simp [nform] <;> ring
  map_smul' r x := by ext k; fin_cases k <;> simp [nform] <;> ring

lemma formMap_zero (x : Plane) : formMap α c i j x 0 = nform α c i x := rfl

lemma formMap_one (x : Plane) : formMap α c i j x 1 = nform α c j x := rfl

/-- The first coefficient of the norm in the coordinates of the two edges. -/
noncomputable def edgeA (α c : ι → ℝ) (i j : ι) : ℝ := Real.exp (c i) / (Real.exp (c j) * |Real.sin (α i - α j)|)

/-- The mixed coefficient of the norm in the coordinates of the two edges. -/
noncomputable def edgeB (α : ι → ℝ) (i j : ι) : ℝ := -Real.cos (α i - α j) / |Real.sin (α i - α j)|

/-- The norm in the coordinates of the two edges. -/
lemma norm_eq_nrm (h : Real.sin (α i - α j) ≠ 0) (x : Plane) :
    ‖x‖ = Real.exp (c j) * nrm (edgeA α c i j) (edgeB α i j) 1 (formMap α c i j x) := by
  have hi := Real.exp_ne_zero (c i)
  have hj := Real.exp_pos (c j)
  have hs := abs_pos.2 h
  rw [nrm, EuclideanSpace.norm_eq, Fin.sum_univ_two, ← Real.sqrt_sq hj.le, ← Real.sqrt_mul (by positivity)]
  congr 1
  simp only [Real.norm_eq_abs, sq_abs, qf, formMap_zero, formMap_one, nform, edgeA, edgeB]
  have e1 : ∀ X Y : ℝ, (Real.exp (c i) / (Real.exp (c j) * |Real.sin (α i - α j)|) * (X / Real.exp (c i)) +
      -Real.cos (α i - α j) / |Real.sin (α i - α j)| * (Y / Real.exp (c j))) ^ 2 =
      (X - Real.cos (α i - α j) * Y) ^ 2 / (Real.exp (c j) ^ 2 * Real.sin (α i - α j) ^ 2) := fun X Y => by
    rw [← sq_abs (Real.sin (α i - α j)), ← mul_pow, ← div_pow]
    congr 1; field_simp; ring
  rw [e1]
  field_simp
  have k1 := Real.sin_sq_add_cos_sq (α i)
  have k2 := Real.sin_sq_add_cos_sq (α j)
  rw [Real.sin_sub, Real.cos_sub]
  set si := Real.sin (α i)
  set ci := Real.cos (α i)
  set sj := Real.sin (α j)
  set cj := Real.cos (α j)
  have k3 : ∀ x y : ℝ, x * ci + y * si - (ci * cj + si * sj) * (x * cj + y * sj) = (si * cj - ci * sj) * (y * cj - x * sj) := fun x y => by
    linear_combination (-(x * ci) - y * si) * k2
  rw [k3]
  linear_combination (-(si * cj - ci * sj) ^ 2 * (x 0 ^ 2 + x 1 ^ 2)) * k2

lemma det_formMap (h : Real.sin (α i - α j) ≠ 0) : LinearMap.det (formMap α c i j) ≠ 0 := by
  have hk : LinearMap.ker (formMap α c i j) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro x hx
    have := norm_eq_nrm (c := c) h x
    rw [hx] at this
    simpa [nrm, qf] using this
  have := (LinearMap.isUnit_iff_ker_eq_bot _).2 hk
  exact (LinearMap.isUnit_det _ this).ne_zero

/-- The Jacobian of the change of variables. -/
noncomputable def formJac (α c : ι → ℝ) (i j : ι) : ℝ := |(LinearMap.det (formMap α c i j))⁻¹|

lemma formJac_pos (h : Real.sin (α i - α j) ≠ 0) : 0 < formJac α c i j := abs_pos.2 (inv_ne_zero (det_formMap h))

lemma measurable_formMap : Measurable (formMap α c i j) := (LinearMap.continuous_of_finiteDimensional _).measurable

lemma setLIntegral_formMap (h : Real.sin (α i - α j) ≠ 0) (hA : MeasurableSet A) {f : Plane → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x in formMap α c i j ⁻¹' A, f (formMap α c i j x) = ENNReal.ofReal (formJac α c i j) * ∫⁻ x in A, f x := by
  rw [← setLIntegral_map hA hf measurable_formMap, Measure.map_linearMap_addHaar_eq_smul_addHaar _ (det_formMap h),
    Measure.restrict_smul, lintegral_smul_measure]; rfl

lemma volume_formMap (h : Real.sin (α i - α j) ≠ 0) (hA : MeasurableSet A) :
    volume.real (formMap α c i j ⁻¹' A) = formJac α c i j * volume.real A := by
  have := setLIntegral_formMap (c := c) h hA (f := fun _ => 1) measurable_const
  simp only [lintegral_const, one_mul, Measure.restrict_apply_univ] at this
  rw [Measure.real, this, ENNReal.toReal_mul, ENNReal.toReal_ofReal (formJac_pos h).le]; rfl

/-- The body with the moved edges in the coordinates of the two edges. -/
lemma wulff_eq_preimage (hα : ∀ k, (α k : Dir) = u k) (h : Real.sin (α i - α j) ≠ 0) (t : ℝ) :
    wulff u (fun k => c k + t * y k) = formMap α c i j ⁻¹' pcell (coefP α c i j) (coefQ α c i j) fun k => Real.exp (t * y k) := by
  ext x
  rw [mem_wulff_nform hα]
  refine forall_congr' fun k => ?_
  have e : nform α (fun k => c k + t * y k) k x = nform α c k x / Real.exp (t * y k) := by
    simp only [nform]; rw [Real.exp_add, div_div]
  have hp := Real.exp_pos (t * y k)
  rw [e, abs_div, abs_of_pos hp, div_le_one hp, nform_eq h k x]; rfl

/-- The energy with the untruncated kernel. -/
lemma lintegral_cellEnergy {a b c m M D β : ℝ} (F : Frm a b c m M) (hD : 1 ≤ D) (hDM : 16 * M ≤ D) (hβ : 0 < β) (hβ1 : β ≤ 1 / 2)
    (hA : MeasurableSet A) (hA4 : ∀ x ∈ A, ‖x‖ ≤ 4) :
    ∫⁻ x in A, ∫⁻ y in A, ENNReal.ofReal (nrm a b c (x - y) ^ (-β)) = ENNReal.ofReal (cellEnergy β D a b c A) ∧ 0 ≤ cellEnergy β D a b c A := by
  have hD0 : 0 < D := by linarith
  have hM := F.hM
  have Kc0 := kerConst_nonneg (k := 2 * √D) (by positivity) F
  have Kp : Ker (powKer β D a b c) _ := ker_trKer (prof_pow hD hβ hβ1) F
  have hh : ∀ v, |powKer β D a b c v| ≤ kerConst (2 * √D) m M * ‖v‖ ^ ((5 / 2 : ℝ) - 3) := fun v => by
    rw [abs_of_nonneg (Kp.nonneg v)]; exact Kp.le v
  have fin := volume_lt_top hA4
  have d0 : 0 ≤ D ^ (-β) := by positivity
  have pt : ∀ x ∈ A, ∫⁻ y in A, ENNReal.ofReal (nrm a b c (x - y) ^ (-β)) =
      ENNReal.ofReal (D ^ (-β) * volume.real A + β * pot (powKer β D a b c) A x) := fun x hx => by
    have i1 : IntegrableOn (fun y => powKer β D a b c (x - y)) A := integrableOn_pot Kp.meas hh hA hA4 (hA4 x hx)
    have i2 : IntegrableOn (fun y => D ^ (-β) + β * powKer β D a b c (x - y)) A := (integrableOn_const fin.ne).add (i1.const_mul β)
    have e : ∫ y in A, (D ^ (-β) + β * powKer β D a b c (x - y)) = D ^ (-β) * volume.real A + β * pot (powKer β D a b c) A x := by
      rw [integral_add (integrableOn_const fin.ne) (i1.const_mul β), setIntegral_const, integral_const_mul, smul_eq_mul, mul_comm]; rfl
    rw [← e, ofReal_integral_eq_lintegral_ofReal i2 (ae_of_all _ fun y => add_nonneg d0 (mul_nonneg hβ.le (Kp.nonneg _)))]
    refine setLIntegral_congr_fun_ae hA ?_
    filter_upwards [(countable_singleton x).ae_notMem volume] with y hy hyA
    have hv : x - y ≠ 0 := sub_ne_zero.2 fun h => hy h.symm
    have h8 := sub_mem_ball (hA4 x hx) (hA4 y hyA)
    have hle : nrm a b c (x - y) ≤ D := (F.up _).trans (by nlinarith)
    rw [powKer, trKer_of_ne _ _ _ _ _ hv, min_eq_left hle, powProf]
    congr 1; field_simp; ring
  have p0 : ∀ x, 0 ≤ pot (powKer β D a b c) A x := fun x => integral_nonneg fun y => Kp.nonneg _
  have j1 := integrableOn_pot' Kp.meas hh Kc0 hA hA4 hA hA4
  have j2 : IntegrableOn (fun x => D ^ (-β) * volume.real A + β * pot (powKer β D a b c) A x) A := (integrableOn_const fin.ne).add (j1.const_mul β)
  have e : ∫ x in A, (D ^ (-β) * volume.real A + β * pot (powKer β D a b c) A x) = cellEnergy β D a b c A := by
    rw [integral_add (integrableOn_const fin.ne) (j1.const_mul β), setIntegral_const, integral_const_mul, smul_eq_mul, cellEnergy, dbl]; ring
  refine ⟨?_, ?_⟩
  · rw [setLIntegral_congr_fun hA pt, ← e, ofReal_integral_eq_lintegral_ofReal j2
      (ae_of_all _ fun x => add_nonneg (by positivity) (mul_nonneg hβ.le (p0 x)))]
  · rw [← e]; exact integral_nonneg fun x => add_nonneg (by positivity) (mul_nonneg hβ.le (p0 x))

/-- **The chord integral in the coordinates of two edges.** -/
theorem chordInt_formMap {m M D β : ℝ} (h : Real.sin (α i - α j) ≠ 0) (F : Frm (edgeA α c i j) (edgeB α i j) 1 m M) (hD : 1 ≤ D)
    (hDM : 16 * M ≤ D) (hβ : 0 < β) (hβ1 : β ≤ 1 / 2) (hK : IsBody K) (hA : MeasurableSet A) (hA4 : ∀ x ∈ A, ‖x‖ ≤ 4)
    (hKA : K = formMap α c i j ⁻¹' A) :
    chordInt (3 - β) K = (3 - β) * (2 - β) / 2 * (Real.exp (c j) ^ (-β) * formJac α c i j ^ 2) *
      cellEnergy β D (edgeA α c i j) (edgeB α i j) 1 A := by
  obtain ⟨e1, e2⟩ := lintegral_cellEnergy F hD hDM hβ hβ1 hA hA4
  have hJ := formJac_pos (c := c) h
  have hE := Real.exp_pos (c j)
  have hm : Measurable (nrm (edgeA α c i j) (edgeB α i j) 1) := (continuous_qf _ _ _).measurable.sqrt
  have h1 := hK.ofReal_chordInt_eq (q := 3 - β) (by linarith)
  have n1 : ∀ x y : Plane, ENNReal.ofReal (‖x - y‖ ^ (3 - β - 3)) = ENNReal.ofReal (Real.exp (c j) ^ (-β)) *
      ENNReal.ofReal (nrm (edgeA α c i j) (edgeB α i j) 1 (formMap α c i j x - formMap α c i j y) ^ (-β)) := fun x y => by
    rw [← ENNReal.ofReal_mul (by positivity), ← Real.mul_rpow hE.le (nrm_nonneg _ _ _ _), ← map_sub, ← norm_eq_nrm h]
    congr 2; ring
  rw [lintegral_cov_pair hK.measurableSet (φ := fun v => ENNReal.ofReal (‖v‖ ^ (3 - β - 3))) (by fun_prop) (fun v => by rw [norm_neg]), hKA] at h1
  have m1 : ∀ x : Plane, Measurable fun y => ENNReal.ofReal (nrm (edgeA α c i j) (edgeB α i j) 1 (x - y) ^ (-β)) := fun x =>
    ((hm.comp (measurable_const.sub measurable_id)).pow_const _).ennreal_ofReal
  have m2 : Measurable fun x : Plane => ∫⁻ y in A, ENNReal.ofReal (nrm (edgeA α c i j) (edgeB α i j) 1 (x - y) ^ (-β)) := by
    have : Measurable (Function.uncurry fun x y : Plane => ENNReal.ofReal (nrm (edgeA α c i j) (edgeB α i j) 1 (x - y) ^ (-β))) :=
      ((hm.comp (measurable_fst.sub measurable_snd)).pow_const _).ennreal_ofReal
    exact this.lintegral_prod_right'
  have s1 : ∀ x : Plane, ∫⁻ y in formMap α c i j ⁻¹' A, ENNReal.ofReal (‖x - y‖ ^ (3 - β - 3)) =
      ENNReal.ofReal (Real.exp (c j) ^ (-β)) * (ENNReal.ofReal (formJac α c i j) *
        ∫⁻ y in A, ENNReal.ofReal (nrm (edgeA α c i j) (edgeB α i j) 1 (formMap α c i j x - y) ^ (-β))) := fun x => by
    simp only [n1]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, setLIntegral_formMap h hA (m1 _)]
  simp only [s1] at h1
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, setLIntegral_formMap h hA m2, e1,
    ← ENNReal.ofReal_mul hJ.le, ← ENNReal.ofReal_mul hJ.le, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by have : 0 < 2 - β := by linarith
                             have : 0 < 3 - β := by linarith
                             have : 3 - β - 1 = 2 - β := by ring
                             rw [this]; positivity), ← hKA] at h1
  have h0 : 0 ≤ chordInt (3 - β) K := integral_nonneg fun p => Real.rpow_nonneg (chord_nonneg _ _ _) _
  have p1 : 0 < 2 - β := by linarith
  have p2 : 0 < 3 - β := by linarith
  rw [ENNReal.ofReal_eq_ofReal_iff h0 (by rw [show 3 - β - 1 = 2 - β by ring]; positivity)] at h1
  rw [h1]; ring

end InverseConstants
