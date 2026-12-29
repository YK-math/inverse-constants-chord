/-
Copyright (c) 2026 YK-math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: YK-math
-/
module

public import InverseConstants.BandCore
public import InverseConstants.HighPolygon

/-!
# The polygons with a small second variation of the area are images of polygons close to a square
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal Pointwise

namespace InverseConstants

variable {ι : Type} {u v : ι → Dir} {α β c z ε : ι → ℝ} {i j : ι} {κ s : ℝ} {S : Plane ≃L[ℝ] Plane}

/-- The second variation of the area is invariant under linear maps. -/
lemma IsImage.curv_area [Fintype ι] (H : IsImage S u v ε) (hP : IsPolygon u c) (z : ι → ℝ) :
    curv areaFun v (fun i => c i + ε i) z = curv areaFun u c z := by
  have hdet : (S : Plane →L[ℝ] Plane).det ≠ 0 := (S.toLinearEquiv.isUnit_det').ne_zero
  have e : (fun t : ℝ => areaFun (wulff v fun i => c i + ε i + t * z i)) =
      fun t => Real.log |(S : Plane →L[ℝ] Plane).det| / 2 + areaFun (wulff u fun i => c i + t * z i) := by
    funext t
    have hB : IsBody (wulff u fun i => c i + t * z i) := isBody_all hP.bounded _
    have hB' : IsBody (wulff v fun i => c i + ε i + t * z i) := by
      have h := isBody_all (H.isPolygon hP).bounded fun i => c i + ε i + t * z i
      exact h
    have V : 0 < (volume (wulff u fun i => c i + t * z i)).toReal := hB.volume_pos'
    have ev : (volume (wulff v fun i => c i + ε i + t * z i)).toReal =
        |(S : Plane →L[ℝ] Plane).det| * (volume (wulff u fun i => c i + t * z i)).toReal := by
      rw [H.image_line, Measure.addHaar_image_continuousLinearEquiv, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]
      rfl
    rw [areaFun_eq hB, areaFun_eq hB', ev, Real.log_mul Real.pi_pos.ne' (mul_pos (abs_pos.2 hdet) V).ne',
      Real.log_mul (abs_pos.2 hdet).ne' V.ne', Real.log_mul Real.pi_pos.ne' V.ne']
    ring
  rw [curv, curv, e, iteratedDeriv_const_add two_pos]

lemma det_half_formMap (h : Real.sin (α i - α j) ≠ 0) : LinearMap.det ((1 / 2 : ℝ) • formMap α c i j) ≠ 0 := by
  rw [LinearMap.det_smul]
  exact mul_ne_zero (by positivity) (det_formMap h)

/-- The coordinates given by two edges, scaled so that the edges are at the distance one half. -/
noncomputable def sqMap (α c : ι → ℝ) (i j : ι) (h : Real.sin (α i - α j) ≠ 0) : Plane ≃L[ℝ] Plane :=
  (LinearMap.equivOfDetNeZero _ (det_half_formMap (c := c) h)).toContinuousLinearEquiv

lemma formMap_sqMap (h : Real.sin (α i - α j) ≠ 0) (x : Plane) : formMap α c i j x = (2 : ℝ) • sqMap α c i j h x := by
  have : sqMap α c i j h x = (1 / 2 : ℝ) • formMap α c i j x := rfl
  rw [this, smul_smul]; norm_num

/-- The norm in the coordinates of the two edges. -/
lemma norm_sqMap_symm (h : Real.sin (α i - α j) ≠ 0) (hc : c j ≤ c i) (r : ℝ) :
    ‖(sqMap α c i j h).symm (rayP r)‖ = 2 * Real.exp (c j) * edgeA α c i j * √((r - -(edgeB α i j) / edgeA α c i j) ^ 2 + (1 / edgeA α c i j) ^ 2) := by
  have ha := (edge_sq h hc).1
  have e := formMap_sqMap (c := c) h ((sqMap α c i j h).symm (rayP r))
  rw [ContinuousLinearEquiv.apply_symm_apply] at e
  rw [norm_eq_nrm (c := c) h, e, nrm]
  set a := edgeA α c i j
  set b := edgeB α i j
  have e1 : qf a b 1 ((2 : ℝ) • rayP r) = (2 * a) ^ 2 * ((r - -b / a) ^ 2 + (1 / a) ^ 2) := by
    simp only [qf, rayP, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.toLp_apply]
    field_simp
    ring
  rw [e1, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  ring

/-- A polygon which is a linear image of a polygon close to a square. -/
structure SqFrame [Fintype ι] [DecidableEq ι] (u : ι → Dir) (c : ι → ℝ) (s κ : ℝ) (α' : ι → ℝ) (v : ι → Dir) (c' ε z' : ι → ℝ) (T : Plane ≃L[ℝ] Plane)
    (μ A w r₀ : ℝ) : Prop where
  net : SqNet α' v c' z' (8 * s) μ
  data : NetData α' v c' z' (1 / 4)
  image : IsImage T v u ε
  add : ∀ k, c' k + ε k = c k
  hA : 0 < A
  hw : 0 < w
  hw1 : w ≤ 1
  hr : |r₀| ≤ 1
  hT : ∀ r, ‖T (rayP r)‖ = A * √((r - r₀) ^ 2 + w ^ 2)
  hκ : κ ≤ Real.exp (8 * s) * w

variable [Fintype ι]

lemma exists_sqFrame_aux [DecidableEq ι] (hBM : ∀ q ∈ Icc (1 : ℝ) 3, LogBrunnMinkowski q) (hP : IsPolygon u c) (hα : ∀ k, (α k : Dir) = u k) (hij : Real.sin (α i - α j) ≠ 0) (hc : c j ≤ c i)
    (hκ : 0 < κ) (hr : Round κ (wulff u c)) (hs : 0 < s) (hs1 : 8 * s ≤ 1)
    (h2 : z i - z j = 2) (hi : ∀ k, z k ≤ z i) (hj : ∀ k, z j ≤ z k)
    (H : ∀ k, 1 ≤ |coefP α c i j k| + |coefQ α c i j k| ∧ |coefP α c i j k| + |coefQ α c i j k| ≤ 1 + 8 * s ∧
        |z k - (z i + z j) / 2 - (|coefP α c i j k| - |coefQ α c i j k|)| ≤ 14 * s) :
    ∃ (α' : ι → ℝ) (v : ι → Dir) (c' ε : ι → ℝ) (T : Plane ≃L[ℝ] Plane) (μ A w r₀ m : ℝ),
      SqFrame u c s κ α' v c' ε (fun k => z k - m) T μ A w r₀ := by
  obtain ⟨ha, hab⟩ := edge_sq hij hc
  set N := sqMap α c i j hij with hN
  obtain ⟨v, ε, HN⟩ := exists_isImage N u
  choose β hβ using fun k => QuotientAddGroup.mk_surjective (v k)
  have hβ' : ∀ k, (β k : Dir) = v k := hβ
  set c' : ι → ℝ := fun k => c k + ε k with hc'
  have P' : IsPolygon v c' := HN.isPolygon hP
  have net := IsNet.of_polygon P' hβ'
  -- the forms in the new coordinates
  have key : ∀ (k : ι) (y : Plane), |Real.cos (β k) * y 0 + Real.sin (β k) * y 1| = Real.exp (c' k) * (2 * |coefP α c i j k * y 0 + coefQ α c i j k * y 1|) := fun k y => by
    obtain ⟨x, rfl⟩ := N.surjective y
    have e := formMap_sqMap (c := c) hij x
    have e0 : nform α c i x = 2 * N x 0 := by rw [← formMap_zero (α := α) (c := c) (j := j), e]; rfl
    have e1 : nform α c j x = 2 * N x 1 := by rw [← formMap_one (α := α) (c := c) (i := i), e]; rfl
    have h1 := abs_nform (c := c) hα k x
    rw [nform_eq hij k x, e0, e1, show coefP α c i j k * (2 * N x 0) + coefQ α c i j k * (2 * N x 1) = 2 * (coefP α c i j k * N x 0 + coefQ α c i j k * N x 1) by ring,
      abs_mul, abs_two, eq_div_iff (Real.exp_ne_zero _)] at h1
    rw [← proj_ang net, HN.proj_eq, ← h1, hc', Real.exp_add]; ring
  have hx : ∀ k, cx β c' k = |coefP α c i j k| := fun k => by
    have := key k !₂[1, 0]
    simp only [PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, add_zero] at this
    rw [cx, this]; field_simp
  have hy : ∀ k, cy β c' k = |coefQ α c i j k| := fun k => by
    have := key k !₂[0, 1]
    simp only [PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, zero_add] at this
    rw [cy, this]; field_simp
  have LA : (∀ k, 0 ≤ weight areaFun v c' k) ∧ ∑ k, weight areaFun v c' k = 1 :=
    ⟨(logFunctional_logChord (ExpLaw.single expOne) hBM).weight_nonneg P', sum_weight_area P'⟩
  set m := ∑ k, weight areaFun v c' k * z k with hm
  have S : SqNet β v c' (fun k => z k - m) (8 * s) ((z i + z j) / 2 - m) :=
    { net := net
      one_le := fun k => by rw [hx, hy]; exact (H k).1
      le := fun k => by rw [hx, hy]; exact (H k).2.1
      vert := ⟨i, by rw [hx, (coef_first hij).1, abs_one], by
        have := abs_sin_eq β c' i
        rw [hy, (coef_first hij).2, abs_zero, zero_mul] at this
        exact abs_eq_zero.1 this⟩
      hor := ⟨j, by rw [hy, (coef_second hij).2, abs_one], by
        have := abs_cos_eq β c' j
        rw [hx, (coef_second hij).1, abs_zero, zero_mul] at this
        exact abs_eq_zero.1 this⟩
      vel := fun k => by
        rw [hx, hy]
        have := (H k).2.2
        calc _ = |z k - (z i + z j) / 2 - (|coefP α c i j k| - |coefQ α c i j k|)| := by congr 1; ring
          _ ≤ 14 * s := this
          _ ≤ _ := by linarith }
  have m1 : m ≤ z i := by
    calc m ≤ ∑ k, weight areaFun v c' k * z i := Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hi k) (LA.1 k)
      _ = z i := by rw [← Finset.sum_mul, LA.2, one_mul]
  have m2 : z j ≤ m := by
    calc z j = ∑ k, weight areaFun v c' k * z j := by rw [← Finset.sum_mul, LA.2, one_mul]
      _ ≤ m := Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hj k) (LA.1 k)
  have D : NetData β v c' (fun k => z k - m) (1 / 4) :=
    { poly := P'
      ang := hβ'
      k_pos := by norm_num
      k_le := by norm_num
      ball := fun y hy' => by
        rw [mem_closedBall_zero_iff] at hy'
        rw [mem_wulff]
        intro k
        have y0 : |y 0| ≤ 1 / 4 := (PiLp.norm_apply_le y 0).trans hy'
        have y1 : |y 1| ≤ 1 / 4 := (PiLp.norm_apply_le y 1).trans hy'
        rw [proj_ang net]
        calc _ ≤ |Real.cos (β k)| * |y 0| + |Real.sin (β k)| * |y 1| := by rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
          _ ≤ |Real.cos (β k)| * (1 / 4) + |Real.sin (β k)| * (1 / 4) := by gcongr
          _ = (cx β c' k + cy β c' k) * (Real.exp (c' k) / 2) := by rw [abs_cos_eq β c', abs_sin_eq β c']; ring
          _ ≤ 2 * (Real.exp (c' k) / 2) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            linarith [S.le k]
          _ = _ := by ring
      le := fun x hx => S.norm_le hx
      vel := fun k => abs_le.2 ⟨by linarith [hj k], by linarith [hi k]⟩
      mean := by simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, LA.2, ← hm]; ring }
  have hB : κ * edgeA α c i j ≤ Real.exp (8 * s) := by
    have h1 := edgeA_le hα hij hc hP.isBody hκ hr fun k => (H k).2.1
    have h2 : sideBound κ s ≤ κ⁻¹ * Real.exp (8 * s) := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      rw [mul_pow, ← Real.exp_natCast_mul, show ((2 : ℕ) : ℝ) * (8 * s) = 16 * s by push_cast; ring]
      linarith
    calc _ ≤ κ * (κ⁻¹ * Real.exp (8 * s)) := mul_le_mul_of_nonneg_left (h1.trans h2) hκ.le
      _ = _ := by rw [← mul_assoc, mul_inv_cancel₀ hκ.ne', one_mul]
  refine ⟨β, v, c', fun k => -ε k, N.symm, (z i + z j) / 2 - m, 2 * Real.exp (c j) * edgeA α c i j, 1 / edgeA α c i j, -(edgeB α i j) / edgeA α c i j, m,
    { net := S, data := D, image := ⟨fun k y => ?_⟩, add := fun k => by simp [hc'], hA := by positivity, hw := by positivity
      hw1 := ?_, hr := ?_, hT := fun r => norm_sqMap_symm hij hc r, hκ := ?_ }⟩
  · obtain ⟨x, rfl⟩ := N.surjective y
    rw [ContinuousLinearEquiv.symm_apply_apply, HN.proj_eq, ← mul_assoc, ← Real.exp_add]; simp
  · rw [div_le_one ha]; nlinarith [sq_nonneg (edgeB α i j)]
  · rw [abs_div, abs_neg, abs_of_pos ha, div_le_one ha]
    exact abs_le_of_sq_le_sq (by linarith) ha.le
  · rw [mul_one_div, le_div_iff₀ ha]; exact hB

/-- **The frame of a polygon with a small second variation of the area.** -/
theorem exists_sqFrame [DecidableEq ι] (hBM : ∀ q ∈ Icc (1 : ℝ) 3, LogBrunnMinkowski q) (hP : IsPolygon u c) (hz : halfOsc z = 1)
    (hκ : 0 < κ) (hr : Round κ (wulff u c)) (hs : 0 < s) (hsA : √(2 * curv areaFun u c z) ≤ s) (hs1 : 8 * s ≤ 1) :
    ∃ (α' : ι → ℝ) (v : ι → Dir) (c' ε z' : ι → ℝ) (T : Plane ≃L[ℝ] Plane) (μ A w r₀ : ℝ),
      SqFrame u c s κ α' v c' ε z' T μ A w r₀ ∧ curv areaFun v c' z' = curv areaFun u c z ∧
      ∀ q : Icc (1 : ℝ) 3, curv (logChord (ExpLaw.single q).law) u c z' = curv (logChord (ExpLaw.single q).law) u c z := by
  choose α hα using fun k => QuotientAddGroup.mk_surjective (u k)
  have hα' : ∀ k, (α k : Dir) = u k := hα
  obtain ⟨i, j, hij, h2, hi, hj, H⟩ := exists_parallel hBM hP hα' hz hsA hs1
  have L := fun q : Icc (1 : ℝ) 3 => logFunctional_logChord (ExpLaw.single q) hBM
  have ar : ∀ {α' v c' ε z' T μ A w r₀}, SqFrame u c s κ α' v c' ε z' T μ A w r₀ → curv areaFun v c' z' = curv areaFun u c z' := fun F => by
    rw [← F.image.curv_area F.data.poly]; congr 1; funext k; exact F.add k
  rcases le_total (c j) (c i) with hc | hc
  · obtain ⟨α', v, c', ε, T, μ, A, w, r₀, m, F⟩ := exists_sqFrame_aux hBM hP hα' hij hc hκ hr hs hs1 h2 hi hj H
    exact ⟨α', v, c', ε, _, T, μ, A, w, r₀, F, by rw [ar F]; exact (L expOne).curv_sub_const hP z m, fun q => (L q).curv_sub_const hP z m⟩
  · have hji : Real.sin (α j - α i) ≠ 0 := by rw [← neg_sub, Real.sin_neg]; exact neg_ne_zero.2 hij
    have en : ∀ q : Icc (1 : ℝ) 3, curv (logChord (ExpLaw.single q).law) u c (fun k => -z k) = curv (logChord (ExpLaw.single q).law) u c z := fun q => by
      rw [(L q).curv_eq hP, (L q).curv_eq hP, show (fun k => -z k) = -z from rfl, Matrix.mulVec_neg, neg_dotProduct_neg]
    obtain ⟨α', v, c', ε, T, μ, A, w, r₀, m, F⟩ := exists_sqFrame_aux (z := fun k => -z k) hBM hP hα' hji hc hκ hr hs hs1 (by linarith)
      (fun k => neg_le_neg (hj k)) (fun k => neg_le_neg (hi k)) fun k => by
        obtain ⟨a0, a1, a2⟩ := H k
        rw [(coef_swap (i := i) (j := j) k).1, (coef_swap (i := i) (j := j) k).2]
        refine ⟨by linarith, by linarith, ?_⟩
        rw [← abs_neg]
        convert a2 using 2; ring
    exact ⟨α', v, c', ε, _, T, μ, A, w, r₀, F, by rw [ar F]; exact ((L expOne).curv_sub_const hP _ m).trans (en expOne),
      fun q => ((L q).curv_sub_const hP _ m).trans (en q)⟩

end InverseConstants
