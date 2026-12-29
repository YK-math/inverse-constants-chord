/-
Copyright (c) 2026 YK-math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: YK-math
-/
module

public import InverseConstants.PairVolume

/-!
# The logarithmic Brunn–Minkowski inequality for the volume in dimension four

The logarithmic Brunn–Minkowski inequality for the volume of origin-symmetric convex bodies in dimension four enters as a
hypothesis. Applied to the bodies `{(x, y) | x ∈ K, y ∈ K, |x - y| ≤ a}` it gives the inequality of the geometric means for the
volumes of pairs.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal RealInnerProductSpace

namespace InverseConstants

/-- An origin-symmetric convex body in `ℝⁿ`. -/
structure IsSymmBody {n : ℕ} (A : Set (EuclideanSpace ℝ (Fin n))) : Prop where
  convex : Convex ℝ A
  compact : IsCompact A
  symm : ∀ x ∈ A, -x ∈ A
  interior_nonempty : (interior A).Nonempty

/-- The support function of an origin-symmetric set in `ℝⁿ`. -/
noncomputable def suppN {n : ℕ} (A : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n)) : ℝ :=
  sSup ((fun x => |⟪u, x⟫|) '' A)

/-- The logarithmic Brunn–Minkowski inequality for the volume of origin-symmetric convex bodies in `ℝⁿ`. -/
def VolumeLogBrunnMinkowski (n : ℕ) : Prop := ∀ A B : Set (EuclideanSpace ℝ (Fin n)), IsSymmBody A → IsSymmBody B →
  ∀ t ∈ Icc (0 : ℝ) 1, (volume A).toReal ^ (1 - t) * (volume B).toReal ^ t ≤
    (volume {x : EuclideanSpace ℝ (Fin n) | ∀ u, ‖u‖ = 1 → |⟪u, x⟫| ≤ suppN A u ^ (1 - t) * suppN B u ^ t}).toReal

/-- The first two coordinates. -/
noncomputable def fstPt (x : EuclideanSpace ℝ (Fin 4)) : Plane := !₂[x 0, x 1]

/-- The last two coordinates. -/
noncomputable def sndPt (x : EuclideanSpace ℝ (Fin 4)) : Plane := !₂[x 2, x 3]

/-- The point with the given pairs of coordinates. -/
noncomputable def pairPt (x y : Plane) : EuclideanSpace ℝ (Fin 4) := !₂[x 0, x 1, y 0, y 1]

@[simp] lemma fstPt_pairPt (x y : Plane) : fstPt (pairPt x y) = x := by ext i; fin_cases i <;> simp [fstPt, pairPt]
@[simp] lemma sndPt_pairPt (x y : Plane) : sndPt (pairPt x y) = y := by ext i; fin_cases i <;> simp [sndPt, pairPt]
@[simp] lemma pairPt_fst_snd (x : EuclideanSpace ℝ (Fin 4)) : pairPt (fstPt x) (sndPt x) = x := by
  ext i; fin_cases i <;> simp [fstPt, sndPt, pairPt]

@[fun_prop] lemma continuous_fstPt : Continuous fstPt := by unfold fstPt; fun_prop
@[fun_prop] lemma continuous_sndPt : Continuous sndPt := by unfold sndPt; fun_prop

lemma continuous_pairPt : Continuous fun p : Plane × Plane => pairPt p.1 p.2 := by unfold pairPt; fun_prop

lemma inner_pairPt (u v : Plane) (x : EuclideanSpace ℝ (Fin 4)) : ⟪pairPt u v, x⟫ = ⟪u, fstPt x⟫ + ⟪v, sndPt x⟫ := by
  simp [PiLp.inner_apply, Fin.sum_univ_four, pairPt, fstPt, sndPt]; ring

lemma norm_sq_pairPt (u v : Plane) : ‖pairPt u v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, pairPt]; ring

/-- The two pairs of coordinates as an isometry. -/
noncomputable def pairIso : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] WithLp 2 (Plane × Plane) where
  toFun x := WithLp.toLp 2 (fstPt x, sndPt x)
  invFun p := pairPt (WithLp.ofLp p).1 (WithLp.ofLp p).2
  left_inv x := by simp
  right_inv p := by simp only [fstPt_pairPt, sndPt_pairPt]
  map_add' x y := by
    refine congrArg (WithLp.toLp 2) (Prod.ext ?_ ?_) <;> ext i <;> fin_cases i <;> simp [fstPt, sndPt]
  map_smul' c x := by
    refine congrArg (WithLp.toLp 2) (Prod.ext ?_ ?_) <;> ext i <;> fin_cases i <;> simp [fstPt, sndPt]
  norm_map' x := by
    have h := norm_sq_pairPt (fstPt x) (sndPt x)
    rw [pairPt_fst_snd] at h
    have h' : ‖WithLp.toLp 2 (fstPt x, sndPt x)‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [h, WithLp.prod_norm_sq_eq_of_L2]; rfl
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h'

/-- The two pairs of coordinates preserve the volume. -/
lemma measurePreserving_pairs : MeasurePreserving (fun x : EuclideanSpace ℝ (Fin 4) => (fstPt x, sndPt x)) :=
  (WithLp.volume_preserving_ofLp Plane Plane).comp pairIso.measurePreserving

/-- The pairs of points of `K` at distance at most `a`, as a set in dimension four. -/
def pairSet (K : Set Plane) (a : ℝ) : Set (EuclideanSpace ℝ (Fin 4)) := {x | fstPt x ∈ K ∧ sndPt x ∈ K ∧ ‖fstPt x - sndPt x‖ ≤ a}

variable {K L W : Set Plane} {a b : ℝ}

lemma fstPt_comb (x y : EuclideanSpace ℝ (Fin 4)) (s t : ℝ) : fstPt (s • x + t • y) = s • fstPt x + t • fstPt y := by
  ext i; fin_cases i <;> simp [fstPt]

lemma sndPt_comb (x y : EuclideanSpace ℝ (Fin 4)) (s t : ℝ) : sndPt (s • x + t • y) = s • sndPt x + t • sndPt y := by
  ext i; fin_cases i <;> simp [sndPt]

lemma fstPt_neg (x : EuclideanSpace ℝ (Fin 4)) : fstPt (-x) = -fstPt x := by ext i; fin_cases i <;> simp [fstPt]
lemma sndPt_neg (x : EuclideanSpace ℝ (Fin 4)) : sndPt (-x) = -sndPt x := by ext i; fin_cases i <;> simp [sndPt]

lemma IsBody.isSymmBody_pairSet (hK : IsBody K) (ha : 0 < a) : IsSymmBody (pairSet K a) := by
  have hc : IsClosed (pairSet K a) := by
    have h1 := hK.compact.isClosed.preimage continuous_fstPt
    have h2 := hK.compact.isClosed.preimage continuous_sndPt
    have h3 : IsClosed {x | ‖fstPt x - sndPt x‖ ≤ a} := isClosed_le (by fun_prop) continuous_const
    exact h1.inter (h2.inter h3)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx y hy s t hs ht hst
    refine ⟨?_, ?_, ?_⟩
    · rw [fstPt_comb]; exact hK.convex hx.1 hy.1 hs ht hst
    · rw [sndPt_comb]; exact hK.convex hx.2.1 hy.2.1 hs ht hst
    · rw [fstPt_comb, sndPt_comb, show s • fstPt x + t • fstPt y - (s • sndPt x + t • sndPt y) =
        s • (fstPt x - sndPt x) + t • (fstPt y - sndPt y) by module]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hs, Real.norm_of_nonneg ht]
      nlinarith [mul_le_mul_of_nonneg_left hx.2.2 hs, mul_le_mul_of_nonneg_left hy.2.2 ht]
  · refine ((hK.compact.prod hK.compact).image continuous_pairPt).of_isClosed_subset hc fun x hx => ?_
    exact ⟨(fstPt x, sndPt x), ⟨hx.1, hx.2.1⟩, pairPt_fst_snd x⟩
  · intro x hx
    refine ⟨?_, ?_, ?_⟩
    · rw [fstPt_neg]; exact hK.symm _ hx.1
    · rw [sndPt_neg]; exact hK.symm _ hx.2.1
    · rw [fstPt_neg, sndPt_neg, show -fstPt x - -sndPt x = -(fstPt x - sndPt x) by abel, norm_neg]; exact hx.2.2
  · refine ⟨0, ?_⟩
    have h0 : fstPt 0 = 0 ∧ sndPt 0 = 0 := by constructor <;> ext i <;> fin_cases i <;> simp [fstPt, sndPt]
    have hK0 := hK.zero_mem_interior
    refine mem_interior.2 ⟨fstPt ⁻¹' interior K ∩ (sndPt ⁻¹' interior K ∩ {x | ‖fstPt x - sndPt x‖ < a}), ?_, ?_, ?_⟩
    · exact fun x hx => ⟨interior_subset hx.1, interior_subset hx.2.1, le_of_lt hx.2.2⟩
    · exact (isOpen_interior.preimage continuous_fstPt).inter ((isOpen_interior.preimage continuous_sndPt).inter
        (isOpen_lt (by fun_prop) continuous_const))
    · exact ⟨by rw [mem_preimage, h0.1]; exact hK0, by rw [mem_preimage, h0.2]; exact hK0, by simp [h0.1, h0.2, ha]⟩

lemma IsBody.volume_pairSet (hK : IsBody K) (a : ℝ) : (volume (pairSet K a)).toReal = pairVol K a := by
  have hS3 : MeasurableSet {p : Plane × Plane | ‖p.1 - p.2‖ ≤ a} := measurableSet_le (by fun_prop) measurable_const
  have hS : MeasurableSet {p : Plane × Plane | p.1 ∈ K ∧ p.2 ∈ K ∧ ‖p.1 - p.2‖ ≤ a} :=
    (measurable_fst hK.measurableSet).inter ((measurable_snd hK.measurableSet).inter hS3)
  have hm : Measurable (K.indicator (1 : Plane → ℝ≥0∞)) := measurable_one.indicator hK.measurableSet
  have hb : Measurable ((Metric.closedBall (0 : Plane) a).indicator (1 : Plane → ℝ≥0∞)) :=
    measurable_one.indicator Metric.isClosed_closedBall.measurableSet
  have e0 : volume (pairSet K a) = volume {p : Plane × Plane | p.1 ∈ K ∧ p.2 ∈ K ∧ ‖p.1 - p.2‖ ≤ a} :=
    measurePreserving_pairs.measure_preimage hS.nullMeasurableSet
  have e1 : volume {p : Plane × Plane | p.1 ∈ K ∧ p.2 ∈ K ∧ ‖p.1 - p.2‖ ≤ a} =
      ∫⁻ x, ∫⁻ d, K.indicator (1 : Plane → ℝ≥0∞) x * K.indicator 1 (x + d) * (Metric.closedBall (0 : Plane) a).indicator 1 d := by
    rw [Measure.volume_eq_prod, Measure.prod_apply hS]
    refine lintegral_congr fun x => ?_
    rw [← lintegral_indicator_one (measurable_prodMk_left hS), ← lintegral_add_left_eq_self _ x]
    refine lintegral_congr fun d => ?_
    by_cases h1 : x ∈ K <;> by_cases h2 : x + d ∈ K <;> by_cases h3 : ‖d‖ ≤ a <;>
      simp [indicator, h1, h2, h3]
  rw [e0, e1, lintegral_lintegral_swap, ← ENNReal.toReal_ofReal (pairVol_nonneg K a), hK.ofReal_pairVol,
    ← lintegral_indicator Metric.isClosed_closedBall.measurableSet]
  · congr 1
    refine lintegral_congr fun d => ?_
    rw [lintegral_mul_const _ (show Measurable fun x => K.indicator (1 : Plane → ℝ≥0∞) x * K.indicator 1 (x + d) from
      hm.mul (hm.comp (measurable_add_const d))), ← cov]
    by_cases h : d ∈ Metric.closedBall (0 : Plane) a
    · simp [indicator_of_mem h]
    · simp [indicator_of_notMem h]
  · exact (((hm.comp measurable_fst).mul (hm.comp (measurable_fst.add measurable_snd))).mul (hb.comp measurable_snd)).aemeasurable

lemma proj_eq_inner (θ : ℝ) (x : Plane) : proj θ x = |⟪unitVec θ, x⟫| := by
  rw [proj_coe]; simp [PiLp.inner_apply, unitVec]

lemma suppN_fst_le (hK : IsBody K) (ha : 0 < a) (θ : ℝ) : suppN (pairSet K a) (pairPt (unitVec θ) 0) ≤ supp K θ := by
  obtain ⟨x, hx⟩ := (hK.isSymmBody_pairSet ha).interior_nonempty
  refine csSup_le ⟨_, x, interior_subset hx, rfl⟩ ?_
  rintro _ ⟨y, hy, rfl⟩
  simp only [inner_pairPt, inner_zero_left, add_zero]
  exact (proj_eq_inner θ _).symm.le.trans (hK.proj_le_supp hy.1 _)

lemma suppN_snd_le (hK : IsBody K) (ha : 0 < a) (θ : ℝ) : suppN (pairSet K a) (pairPt 0 (unitVec θ)) ≤ supp K θ := by
  obtain ⟨x, hx⟩ := (hK.isSymmBody_pairSet ha).interior_nonempty
  refine csSup_le ⟨_, x, interior_subset hx, rfl⟩ ?_
  rintro _ ⟨y, hy, rfl⟩
  simp only [inner_pairPt, inner_zero_left, zero_add]
  exact (proj_eq_inner θ _).symm.le.trans (hK.proj_le_supp hy.2.1 _)

lemma suppN_nonneg {n : ℕ} (A : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n)) : 0 ≤ suppN A u :=
  Real.sSup_nonneg (by rintro _ ⟨x, -, rfl⟩; exact abs_nonneg _)

/-- The inequality of the geometric means for the volumes of pairs. -/
theorem pairVol_mul_le (h4 : VolumeLogBrunnMinkowski 4) (hK : IsBody K) (hL : IsBody L) (hW : IsBody W)
    (H : ∀ x, (∀ θ : ℝ, proj θ x ^ 2 ≤ supp K θ * supp L θ) → x ∈ W) (ha : 0 < a) (hb : 0 < b) :
    pairVol K a * pairVol L b ≤ pairVol W √(a * b) ^ 2 := by
  have hr : ∀ x : ℝ, 0 ≤ x → ∀ y, 0 ≤ y → x ^ (1 - 1 / 2 : ℝ) * y ^ (1 / 2 : ℝ) = √(x * y) := fun x hx y hy => by
    rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, ← Real.mul_rpow hx hy, Real.sqrt_eq_rpow]
  have key := h4 _ _ (hK.isSymmBody_pairSet ha) (hL.isSymmBody_pairSet hb) (1 / 2) (by norm_num)
  rw [hK.volume_pairSet, hL.volume_pairSet, hr _ (pairVol_nonneg _ _) _ (pairVol_nonneg _ _)] at key
  have hab : 0 < √(a * b) := Real.sqrt_pos.2 (mul_pos ha hb)
  rw [← Real.sqrt_le_sqrt_iff (sq_nonneg _), Real.sqrt_sq (pairVol_nonneg _ _), ← hW.volume_pairSet]
  refine key.trans (ENNReal.toReal_mono (hW.isSymmBody_pairSet hab).compact.measure_lt_top.ne (measure_mono fun x hx => ?_))
  have hx' : ∀ u : EuclideanSpace ℝ (Fin 4), ‖u‖ = 1 →
      |⟪u, x⟫| ^ 2 ≤ suppN (pairSet K a) u * suppN (pairSet L b) u := fun u hu => by
    have h := hx u hu
    rw [hr _ (suppN_nonneg _ _) _ (suppN_nonneg _ _)] at h
    exact (Real.le_sqrt (abs_nonneg _) (mul_nonneg (suppN_nonneg _ _) (suppN_nonneg _ _))).1 h
  have n1 : ∀ u v : Plane, ‖u‖ ^ 2 + ‖v‖ ^ 2 = 1 → ‖pairPt u v‖ = 1 := fun u v h => by
    have := norm_sq_pairPt u v
    rw [h] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this
  refine ⟨H _ fun θ => ?_, H _ fun θ => ?_, ?_⟩
  · have h := hx' (pairPt (unitVec θ) 0) (n1 _ _ (by simp [norm_unitVec]))
    rw [inner_pairPt, inner_zero_left, add_zero, ← proj_eq_inner] at h
    exact h.trans (mul_le_mul (suppN_fst_le hK ha θ) (suppN_fst_le hL hb θ) (suppN_nonneg _ _) ((suppN_nonneg _ _).trans (suppN_fst_le hK ha θ)))
  · have h := hx' (pairPt 0 (unitVec θ)) (n1 _ _ (by simp [norm_unitVec]))
    rw [inner_pairPt, inner_zero_left, zero_add, ← proj_eq_inner] at h
    exact h.trans (mul_le_mul (suppN_snd_le hK ha θ) (suppN_snd_le hL hb θ) (suppN_nonneg _ _) ((suppN_nonneg _ _).trans (suppN_snd_le hK ha θ)))
  · set d := fstPt x - sndPt x with hd
    rcases eq_or_ne d 0 with h0 | h0
    · rw [h0, norm_zero]; exact hab.le
    have hn : 0 < ‖d‖ := norm_pos_iff.2 h0
    set k := (√2 * ‖d‖)⁻¹ with hk
    have hk0 : 0 < k := by positivity
    have hk2 : k ^ 2 * ‖d‖ ^ 2 = 1 / 2 := by
      rw [hk, inv_pow, mul_pow, Real.sq_sqrt two_pos.le]; field_simp
    have hi : ∀ y, ⟪pairPt (k • d) (-(k • d)), y⟫ = k * ⟪d, fstPt y - sndPt y⟫ := fun y => by
      rw [inner_pairPt, inner_neg_left, inner_smul_left, inner_smul_left, inner_sub_right]; simp; ring
    have h := hx' (pairPt (k • d) (-(k • d))) (n1 _ _ (by
      rw [norm_neg, norm_smul, Real.norm_of_nonneg hk0.le, mul_pow]; linarith))
    have hs : ∀ (M : Set Plane) (e : ℝ), IsBody M → 0 < e → suppN (pairSet M e) (pairPt (k • d) (-(k • d))) ≤ k * ‖d‖ * e :=
      fun M e hM he => by
        obtain ⟨z, hz⟩ := (hM.isSymmBody_pairSet he).interior_nonempty
        refine csSup_le ⟨_, z, interior_subset hz, rfl⟩ ?_
        rintro _ ⟨y, hy, rfl⟩
        simp only [hi]
        rw [abs_mul, abs_of_pos hk0, mul_assoc]
        gcongr
        exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hy.2.2 hn.le)
    have h2 := h.trans (mul_le_mul (hs K a hK ha) (hs L b hL hb) (suppN_nonneg _ _) (by positivity))
    rw [hi, ← hd, real_inner_self_eq_norm_sq, abs_of_nonneg (by positivity)] at h2
    refine Real.le_sqrt_of_sq_le ?_
    have h3 : (k * ‖d‖ ^ 2) ^ 2 = 1 / 2 * ‖d‖ ^ 2 := by rw [← hk2]; ring
    have h4 : k * ‖d‖ * a * (k * ‖d‖ * b) = 1 / 2 * (a * b) := by rw [← hk2]; ring
    linarith

end InverseConstants
