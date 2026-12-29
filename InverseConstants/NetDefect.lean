/-
Copyright (c) 2026 YK-math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: YK-math
-/
module

public import InverseConstants.NetAverage
public import InverseConstants.NetSlice

/-!
# Second differences of slices

We compare the second differences of the areas of the slices of a polygon with the quadratic form of the edge lengths, and
compute the limit of this form for the polygon itself.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal Pointwise

namespace InverseConstants

variable {ι : Type} [Fintype ι] {u : ι → Dir} {α : ι → ℝ} {c z x y : ι → ℝ} {t s k : ℝ} {d : Plane}

/-! ### A limit of one variable -/

lemma twiceDiffAt_of_deriv {h : ℝ → ℝ} {t : ℝ} (h1 : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ h s) (h2 : DifferentiableAt ℝ (deriv h) t) :
    TwiceDiffAt h t := by
  refine ⟨h1, ?_⟩
  have e : fderiv ℝ h = fun s => deriv h s • (1 : ℝ →L[ℝ] ℝ) := by
    funext s; ext; simp
  rw [e]; exact h2.smul_const _

/-- The second order expansion of `exp (2 g)`. -/
lemma tendsto_exp_two_mul {g : ℝ → ℝ} (hg : TwiceDiffAt g 0) :
    Tendsto (fun t => (Real.exp (2 * g t) - Real.exp (2 * g 0) - 2 * Real.exp (2 * g 0) * deriv g 0 * t) / t ^ 2) (𝓝[≠] 0)
      (𝓝 (Real.exp (2 * g 0) * (2 * deriv g 0 ^ 2 + iteratedDeriv 2 g 0))) := by
  have e : deriv (fun t => Real.exp (2 * g t)) =ᶠ[𝓝 0] fun t => Real.exp (2 * g t) * (2 * deriv g t) := by
    filter_upwards [hg.near] with t ht
    exact (ht.hasDerivAt.const_mul 2).exp.deriv
  have h1 : HasDerivAt (fun t => Real.exp (2 * g t)) (Real.exp (2 * g 0) * (2 * deriv g 0)) 0 :=
    (hg.near.self_of_nhds.hasDerivAt.const_mul 2).exp
  have h2 := h1.mul (hg.deriv.hasDerivAt.const_mul 2)
  have h3 : HasDerivAt (deriv fun t => Real.exp (2 * g t)) _ 0 := h2.congr_of_eventuallyEq e
  have hT : TwiceDiffAt (fun t => Real.exp (2 * g t)) 0 :=
    twiceDiffAt_of_deriv (hg.near.mono fun t ht => (ht.hasDerivAt.const_mul 2).exp.differentiableAt) h3.differentiableAt
  have h := tendsto_taylor_two hT
  rw [iteratedDeriv_two, h3.deriv, h1.deriv] at h
  rw [iteratedDeriv_two]
  convert h using 2
  · ring
  · ring

lemma abs_exp_cubic {s : ℝ} (hs : |s| ≤ 1) : |2 * (Real.exp s - 1) - (Real.exp s - 1) ^ 2 - 2 * s| ≤ 4 * |s| ^ 3 := by
  have h := Real.exp_bound hs (n := 3) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
  norm_num at h
  set r := Real.exp s - (1 + s + s ^ 2 / 2) with hr
  have e : Real.exp s = 1 + s + s ^ 2 / 2 + r := by rw [hr]; ring
  have h0 := abs_nonneg s
  have a3 : 0 ≤ |s| ^ 3 := by positivity
  have hr1 : |r| ≤ 2 / 9 * |s| ^ 3 := by linarith
  have a31 : |s| ^ 3 ≤ 1 := pow_le_one₀ h0 hs
  have hr2 : |r| ≤ 2 / 9 := by linarith
  rw [e, show 2 * (1 + s + s ^ 2 / 2 + r - 1) - (1 + s + s ^ 2 / 2 + r - 1) ^ 2 - 2 * s =
    r * (2 - 2 * s - s ^ 2 - r) + -(s ^ 3 * (1 + s / 4)) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg, abs_mul, abs_mul, abs_pow]
  have s1 := abs_le.1 hs
  have r1 := abs_le.1 hr2
  have b1 : |2 - 2 * s - s ^ 2 - r| ≤ 6 := by rw [abs_le]; constructor <;> nlinarith
  have b2 : |1 + s / 4| ≤ 5 / 4 := by rw [abs_le]; constructor <;> linarith
  have c1 := mul_le_mul hr1 b1 (abs_nonneg _) (by positivity)
  have c2 := mul_le_mul_of_nonneg_left b2 a3
  linarith

/-- The velocity of the support numbers at the time `t`. -/
noncomputable def dvel (z : ι → ℝ) (t : ℝ) (i : ι) : ℝ := t⁻¹ * (Real.exp (t * z i) - 1)

/-- The points of a line of support numbers. -/
abbrev lineC (c z : ι → ℝ) (t : ℝ) : ι → ℝ := fun i => c i + t * z i

omit [Fintype ι] in
lemma tendsto_dvel (z : ι → ℝ) (i : ι) : Tendsto (fun t => dvel z t i) (𝓝[≠] 0) (𝓝 (z i)) := by
  have h : HasDerivAt (fun t : ℝ => Real.exp (t * z i)) (z i) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (z i)).exp
  refine h.tendsto_slope.congr fun t => ?_
  rw [slope_def_field, dvel, div_eq_inv_mul]; simp

omit [Fintype ι] in
lemma abs_dvel_le (hz : |z i| ≤ 2) (ht : 2 * |t| ≤ 1) : |dvel z t i| ≤ 4 := by
  rcases eq_or_ne t 0 with rfl | h0
  · simp [dvel]
  have h1 : |t * z i| ≤ |t| * 2 := by rw [abs_mul]; gcongr
  have h2 := Real.abs_exp_sub_one_le (x := t * z i) (by linarith)
  rw [dvel, abs_mul, abs_inv, inv_mul_le_iff₀ (abs_pos.2 h0)]
  linarith

/-! ### The slices -/

/-- The difference quotient of the edge lengths of the slices. -/
noncomputable def dcut (α : ι → ℝ) (u : ι → Dir) (c z : ι → ℝ) (d : Plane) (t : ℝ) : ι → ℝ :=
  t⁻¹ • (edgeLen α u (cutC u (lineC c z t) d) - edgeLen α u (cutC u c d))

/-- The difference quotient of the edge lengths. -/
noncomputable def dlen (α : ι → ℝ) (u : ι → Dir) (c z : ι → ℝ) (t : ℝ) : ι → ℝ :=
  t⁻¹ • (edgeLen α u (lineC c z t) - edgeLen α u c)

/-- The quadratic form of a slice. -/
noncomputable def cutForm (α : ι → ℝ) (u : ι → Dir) (c z : ι → ℝ) (d : Plane) (t : ℝ) : ℝ :=
  -pol α (dcut α u c z d t) (dcut α u c z d t) - ∑ i, edgeLen α u (cutC u c d) i * (Real.exp (c i) * dvel z t i ^ 2)

/-- The quadratic form of the polygon. -/
noncomputable def lenForm (α : ι → ℝ) (u : ι → Dir) (c z : ι → ℝ) (t : ℝ) : ℝ :=
  -pol α (dlen α u c z t) (dlen α u c z t) - ∑ i, edgeLen α u c i * (Real.exp (c i) * dvel z t i ^ 2)

lemma pol_self_eq (a b : ι → ℝ) : pol α b b = pol α a a + 2 * pol α a (b - a) + pol α (b - a) (b - a) := by
  have e : b = a + (1 : ℝ) • (b - a) := by rw [one_smul]; abel
  have := pol_self_add_smul (α := α) (x := a) (y := b - a) 1
  rw [← e] at this; linarith

lemma IsNet.covR_eq_pol (H : IsNet α u c) (h : ∀ i, proj (u i) d ≤ Real.exp (c i)) :
    covR (wulff u c) d = pol α (edgeLen α u (cutC u c d)) (edgeLen α u (cutC u c d)) := by
  rw [← H.isBody.volume_sliceBody, sliceBody_eq h, (H.congr (cutC u c d)).area_eq]

lemma IsNet.covR_line_le (H : IsNet α u c) (h : ∀ i, proj (u i) d ≤ Real.exp (c i)) (h' : ∀ i, proj (u i) d ≤ Real.exp (lineC c z t i))
    (ht : t ≠ 0) : covR (wulff u (lineC c z t)) d + t ^ 2 * cutForm α u c z d t ≤ covR (wulff u c) d +
      ∑ i, edgeLen α u (cutC u c d) i * (Real.exp (c i) * (2 * (Real.exp (t * z i) - 1) - (Real.exp (t * z i) - 1) ^ 2)) := by
  set l := edgeLen α u (cutC u c d) with hl
  set l' := edgeLen α u (cutC u (lineC c z t) d) with hl'
  have H1 := H.congr (cutC u c d)
  have H2 := H.congr (cutC u (lineC c z t) d)
  have e1 := pol_self_eq (α := α) l l'
  have e2 : pol α (l' - l) (l' - l) = t ^ 2 * pol α (dcut α u c z d t) (dcut α u c z d t) := by
    rw [dcut, ← hl, ← hl', pol_smul_left, pol_smul_right]; field_simp
  have e3 : pol α l (l' - l) ≤ ∑ i, l i * (Real.exp (c i) * (Real.exp (t * z i) - 1)) := by
    rw [pol_sub_right, H1.sum_mul_exp]
    refine (sub_le_sub_right (H2.pol_le fun i => edgeLen_nonneg i) _).trans (le_of_eq ?_)
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [exp_cutC (h i), exp_cutC (h' i), lineC, Real.exp_add]; ring
  rw [H.covR_eq_pol h, (H.congr _).covR_eq_pol h', ← hl, ← hl', e1, e2, cutForm, ← hl]
  have e4 : ∑ i, l i * (Real.exp (c i) * (2 * (Real.exp (t * z i) - 1) - (Real.exp (t * z i) - 1) ^ 2)) =
      2 * (∑ i, l i * (Real.exp (c i) * (Real.exp (t * z i) - 1))) - t ^ 2 * ∑ i, l i * (Real.exp (c i) * dvel z t i ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [dvel]; field_simp
  rw [e4]; linarith

/-- **The second difference of the area of a slice.** -/
lemma IsNet.cutForm_le (H : IsNet α u c) (h : ∀ i, proj (u i) d ≤ Real.exp (c i)) (h1 : ∀ i, proj (u i) d ≤ Real.exp (lineC c z t i))
    (h2 : ∀ i, proj (u i) d ≤ Real.exp (lineC c z (-t) i)) (ht : t ≠ 0) : t ^ 2 * (cutForm α u c z d t + cutForm α u c z d (-t)) ≤
      2 * covR (wulff u c) d - covR (wulff u (lineC c z t)) d - covR (wulff u (lineC c z (-t))) d := by
  have a := H.covR_line_le h h1 ht
  have b := H.covR_line_le h h2 (neg_ne_zero.2 ht)
  have key : (∑ i, edgeLen α u (cutC u c d) i * (Real.exp (c i) * (2 * (Real.exp (t * z i) - 1) - (Real.exp (t * z i) - 1) ^ 2))) +
      ∑ i, edgeLen α u (cutC u c d) i * (Real.exp (c i) * (2 * (Real.exp (-t * z i) - 1) - (Real.exp (-t * z i) - 1) ^ 2)) ≤ 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_nonpos fun i _ => ?_
    have e : Real.exp (t * z i) * Real.exp (-t * z i) = 1 := by rw [← Real.exp_add]; simp
    have : (2 * (Real.exp (t * z i) - 1) - (Real.exp (t * z i) - 1) ^ 2) + (2 * (Real.exp (-t * z i) - 1) - (Real.exp (-t * z i) - 1) ^ 2) =
        -(Real.exp (t * z i) + Real.exp (-t * z i) - 2) ^ 2 := by linear_combination 2 * e
    rw [← mul_add, ← mul_add, this]
    exact mul_nonpos_of_nonneg_of_nonpos (edgeLen_nonneg i) (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by nlinarith [sq_nonneg (Real.exp (t * z i) + Real.exp (-t * z i) - 2)]))
  rw [neg_sq] at b
  linarith

/-- The uniform lower bound of the quadratic form. -/
lemma IsNet.neg_le_cutForm (H : IsNet α u c) (h : ∀ i, proj (u i) d ≤ Real.exp (c i)) (h1 : ∀ i, proj (u i) d ≤ Real.exp (lineC c z t i))
    (hz : ∀ i, |z i| ≤ 2) (ht : 16 * |t| ≤ 1) (hR : ∀ x ∈ wulff u c, ‖x‖ ≤ 1) (hb : ∀ i, Real.exp (c i) ≤ 1) : -5000 ≤ cutForm α u c z d t := by
  have hp := Real.pi_pos
  have hp4 := Real.pi_le_four
  have hB := H.isBody
  have hs : ∀ θ : Dir, supp (wulff u c) θ ≤ 1 := fun θ => hB.supp_le fun x hx => (proj_le_norm θ x).trans (hR x hx)
  have w : ∀ θ : ℝ, |wid α (dcut α u c z d t) θ| ≤ 32 := fun θ => by
    rcases eq_or_ne t 0 with rfl | h0
    · simp [dcut, wid]
    have := H.abs_wid_le (θ := θ) h h1 (η := 2 * |t|) (by positivity) (by linarith) (fun i => by
      rw [lineC, add_sub_cancel_left, abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (hz i) (abs_nonneg _)) (hs _)
    rw [dcut, wid_smul, abs_mul, abs_inv, inv_mul_le_iff₀ (abs_pos.2 h0)]
    linarith
  have a1 : |∑ i, dcut α u c z d t i| ≤ 32 * Real.pi := by
    rw [← integral_wid (α := α)]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := Real.pi) (f := wid α (dcut α u c z d t)) (C := 32)
      fun θ _ => w θ
    rwa [sub_zero, abs_of_pos hp] at this
  have a2 := energy_le (α := α) (x := dcut α u c z d t)
  have a3 : 0 ≤ ∫ θ in (0 : ℝ)..Real.pi, wid1 α (dcut α u c z d t) θ ^ 2 :=
    intervalIntegral.integral_nonneg hp.le fun θ _ => sq_nonneg _
  have a4 : (∑ i, dcut α u c z d t i) ^ 2 / Real.pi ≤ 1024 * Real.pi := by
    rw [div_le_iff₀ hp, ← sq_abs]
    calc _ ≤ (32 * Real.pi) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) a1 2
      _ = _ := by ring
  have b1 : ∑ i, edgeLen α u (cutC u c d) i * (Real.exp (c i) * dvel z t i ^ 2) ≤ 16 * Real.pi := by
    have l1 : ∑ i, edgeLen α u c i ≤ Real.pi := by
      rw [← integral_wid (α := α)]
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := Real.pi) (f := wid α (edgeLen α u c)) (C := 1)
        fun θ _ => by rw [H.wid_eq, Real.norm_of_nonneg (hB.supp_pos _).le]; exact hs _
      rw [sub_zero, abs_of_pos hp, one_mul] at this
      exact (le_abs_self _).trans this
    calc _ ≤ ∑ i, edgeLen α u c i * 16 := Finset.sum_le_sum fun i _ => by
          have h1 := edgeLen_cutC_le H.ang H.bdd h i
          have h2 := abs_dvel_le (z := z) (t := t) (hz i) (by linarith [abs_nonneg t])
          have h3 : dvel z t i ^ 2 ≤ 16 := by
            rw [← sq_abs]; calc _ ≤ (4 : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h2 2
              _ = 16 := by norm_num
          have h4 : Real.exp (c i) * dvel z t i ^ 2 ≤ 1 * 16 := mul_le_mul (hb i) h3 (sq_nonneg _) zero_le_one
          rw [one_mul] at h4
          exact mul_le_mul h1 h4 (by positivity) (edgeLen_nonneg i)
      _ = (∑ i, edgeLen α u c i) * 16 := (Finset.sum_mul ..).symm
      _ ≤ _ := by linarith
  rw [cutForm]
  linarith

/-! ### The limit for the polygon -/

section Limit

variable [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
lemma IsNet.of_polygon (hP : IsPolygon u c) (hα : ∀ k, (α k : Dir) = u k) : IsNet α u c := ⟨hP.injective, hα, hP.bounded⟩

lemma IsPolygon.edgeLen_mul_exp (hP : IsPolygon u c) (hα : ∀ k, (α k : Dir) = u k) (i : ι) :
    edgeLen α u c i * Real.exp (c i) = (volume (wulff u c)).toReal * weight areaFun u c i := by
  have h := edgeLen_weight hP hα i
  rw [hP.isBody.chordInt_one] at h
  refine mul_left_cancel₀ Real.pi_ne_zero ?_
  linarith

lemma volume_eq_exp {K : Set Plane} (hK : IsBody K) : (volume K).toReal = Real.pi⁻¹ * Real.exp (2 * areaFun K) := by
  have := hK.volume_toReal_pos
  have hp := Real.pi_pos
  rw [areaFun_eq hK, mul_div_cancel₀ _ two_ne_zero, Real.exp_log (by positivity)]; field_simp

omit [DecidableEq ι] in
lemma IsPolygon.twice (hP : IsPolygon u c) : TwiceDiffAt (fun c' : ι → ℝ => areaFun (wulff u c')) c :=
  twiceDiffAt_logChord_polygon (ExpLaw.single expOne).mem hP

/-- The edge lengths are continuous at a polygon. -/
lemma IsPolygon.continuousAt_edgeLen (hP : IsPolygon u c) (hα : ∀ k, (α k : Dir) = u k) (i : ι) :
    ContinuousAt (fun c' => edgeLen α u c' i) c := by
  have h := hP.twice
  have e : (fun c' => edgeLen α u c' i) =ᶠ[𝓝 c] fun c' => Real.pi⁻¹ * Real.exp (2 * areaFun (wulff u c')) *
      fderiv ℝ (fun c' : ι → ℝ => areaFun (wulff u c')) c' (Pi.single i 1) * (Real.exp (c' i))⁻¹ := by
    filter_upwards [hP.eventually] with c' h'
    rw [← volume_eq_exp h'.isBody, eq_mul_inv_iff_mul_eq₀ (Real.exp_pos _).ne']
    exact h'.edgeLen_mul_exp hα i
  refine ContinuousAt.congr ?_ e.symm
  have h1 : ContinuousAt (fun c' : ι → ℝ => areaFun (wulff u c')) c := h.near.self_of_nhds.continuousAt
  have h2 := h.second.continuousAt.clm_apply (continuousAt_const (y := (Pi.single i 1 : ι → ℝ)))
  have h3 : ContinuousAt (fun c' : ι → ℝ => (Real.exp (c' i))⁻¹) c :=
    ((Real.continuous_exp.comp (continuous_apply i)).continuousAt).inv₀ (Real.exp_pos _).ne'
  exact ((continuousAt_const.mul (Real.continuous_exp.continuousAt.comp (continuousAt_const.mul h1))).mul h2).mul h3

lemma IsPolygon.hasDerivAt_area (hP : IsPolygon u c) (z : ι → ℝ) :
    HasDerivAt (fun t : ℝ => areaFun (wulff u (lineC c z t))) (∑ i, weight areaFun u c i * z i) 0 := by
  have hline : HasDerivAt (fun t : ℝ => lineC c z t) z 0 := by
    rw [hasDerivAt_pi]; intro k
    simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (z k)).const_add (c k)
  have h1 : HasFDerivAt (fun c' : ι → ℝ => areaFun (wulff u c')) (fderiv ℝ (fun c' : ι → ℝ => areaFun (wulff u c')) c) (lineC c z 0) := by
    have : lineC c z 0 = c := by funext i; simp
    rw [this]; exact hP.twice.near.self_of_nhds.hasFDerivAt
  refine (h1.comp_hasDerivAt 0 hline).congr_deriv ?_
  rw [clm_eq_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [weight, mul_comm]

omit [DecidableEq ι] in
lemma IsPolygon.eventually_wid_dlen (hP : IsPolygon u c) (hα : ∀ k, (α k : Dir) = u k) (z : ι → ℝ) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i, wid α (dlen α u c z t) (α i) = Real.exp (c i) * dvel z t i := by
  have H := IsNet.of_polygon hP hα
  filter_upwards [eventually_line hP.eventually z] with t ht i
  have H' := H.congr (lineC c z t)
  rw [dlen, wid_smul, wid_sub, H.wid_ang, H'.wid_ang, ← hP.isBody.exp_logSupp, ← ht.isBody.exp_logSupp, hP.logSupp_eq, ht.logSupp_eq,
    dvel, Real.exp_add]
  ring

omit [DecidableEq ι] in
lemma IsPolygon.tendsto_pol_dlen (hP : IsPolygon u c) (hα : ∀ k, (α k : Dir) = u k) (z x : ι → ℝ) :
    Tendsto (fun t => pol α x (dlen α u c z t)) (𝓝[≠] 0) (𝓝 (∑ i, x i * (Real.exp (c i) * z i))) := by
  have h : Tendsto (fun t => ∑ i, x i * (Real.exp (c i) * dvel z t i)) (𝓝[≠] 0) (𝓝 (∑ i, x i * (Real.exp (c i) * z i))) :=
    tendsto_finsetSum _ fun i _ => ((tendsto_dvel z i).const_mul _).const_mul _
  refine h.congr' ?_
  filter_upwards [(hP.eventually_wid_dlen hα z).filter_mono nhdsWithin_le_nhds] with t ht
  exact Finset.sum_congr rfl fun i _ => by rw [ht i]

/-- **The limit of the quadratic form of the polygon.** -/
lemma IsPolygon.tendsto_lenForm (hP : IsPolygon u c) (hα : ∀ k, (α k : Dir) = u k) (z : ι → ℝ) :
    Tendsto (lenForm α u c z) (𝓝[≠] 0) (𝓝 ((volume (wulff u c)).toReal *
      (curv areaFun u c z - 2 * (∑ i, weight areaFun u c i * z i) ^ 2))) := by
  set V := (volume (wulff u c)).toReal with hV
  set μ := ∑ i, weight areaFun u c i * z i with hμ
  have H := IsNet.of_polygon hP hα
  have c0 : lineC c z 0 = c := by funext i; simp
  have hg : TwiceDiffAt (fun t : ℝ => areaFun (wulff u (lineC c z t))) 0 := by
    convert twiceDiffAt_line hP.twice z 0 using 1
    funext t; congr 2; funext i; simp
  have T := (tendsto_exp_two_mul hg).const_mul Real.pi⁻¹
  rw [(hP.hasDerivAt_area z).deriv, c0, ← mul_assoc, ← volume_eq_exp hP.isBody, ← hμ, ← hV] at T
  have e2 : iteratedDeriv 2 (fun t : ℝ => areaFun (wulff u (lineC c z t))) 0 = -curv areaFun u c z := (neg_neg _).symm
  rw [e2] at T
  have S : Tendsto (fun t : ℝ => ∑ i, edgeLen α u c i * (Real.exp (c i) *
      ((2 * (Real.exp (t * z i) - 1) - (Real.exp (t * z i) - 1) ^ 2 - 2 * (t * z i)) / t ^ 2))) (𝓝[≠] 0) (𝓝 0) := by
    have h0 : ∑ i, edgeLen α u c i * (Real.exp (c i) * 0) = 0 := by simp
    refine Eq.subst (motive := fun r => Tendsto _ (𝓝[≠] (0 : ℝ)) (𝓝 r)) h0 (tendsto_finsetSum _ fun i _ => Tendsto.const_mul _ (Tendsto.const_mul _ ?_))
    have h1 : Tendsto (fun t : ℝ => 4 * |z i| ^ 3 * |t|) (𝓝[≠] 0) (𝓝 0) := by
      have : Continuous fun t : ℝ => 4 * |z i| ^ 3 * |t| := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ h1
    have h2 : ∀ᶠ t : ℝ in 𝓝 0, |t * z i| < 1 := by
      have : Continuous fun t : ℝ => |t * z i| := by fun_prop
      exact this.continuousAt.eventually (eventually_lt_nhds (by simp))
    filter_upwards [h2.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t h3 (h4 : t ≠ 0)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (show 0 < t ^ 2 by positivity), div_le_iff₀ (by positivity)]
    refine (abs_exp_cubic h3.le).trans (le_of_eq ?_)
    rw [abs_mul, ← sq_abs t]; ring
  have R := T.neg.add S
  rw [add_zero, show -(V * (2 * μ ^ 2 + -curv areaFun u c z)) = V * (curv areaFun u c z - 2 * μ ^ 2) by ring] at R
  refine R.congr' ?_
  filter_upwards [(eventually_line hP.eventually z).filter_mono nhdsWithin_le_nhds,
    (hP.eventually_wid_dlen hα z).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t h1 h2 (h3 : t ≠ 0)
  have H' := H.congr (lineC c z t)
  have a1 := pol_self_eq (α := α) (edgeLen α u c) (edgeLen α u (lineC c z t))
  have a2 : edgeLen α u (lineC c z t) - edgeLen α u c = t • dlen α u c z t := by rw [dlen, smul_smul, mul_inv_cancel₀ h3, one_smul]
  rw [H.area_eq, H'.area_eq, a2, pol_smul_right, pol_smul_right, pol_smul_left, ← hV] at a1
  have a3 : pol α (edgeLen α u c) (dlen α u c z t) = ∑ i, edgeLen α u c i * (Real.exp (c i) * dvel z t i) :=
    Finset.sum_congr rfl fun i _ => by rw [h2 i]
  have a4 : V * μ = ∑ i, edgeLen α u c i * (Real.exp (c i) * z i) := by
    rw [hμ, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [← mul_assoc, ← mul_assoc, hP.edgeLen_mul_exp hα i]
  have a5 : ∑ i, edgeLen α u c i * (Real.exp (c i) *
      ((2 * (Real.exp (t * z i) - 1) - (Real.exp (t * z i) - 1) ^ 2 - 2 * (t * z i)) / t ^ 2)) =
      2 / t * (∑ i, edgeLen α u c i * (Real.exp (c i) * dvel z t i)) - ∑ i, edgeLen α u c i * (Real.exp (c i) * dvel z t i ^ 2) -
        2 / t * ∑ i, edgeLen α u c i * (Real.exp (c i) * z i) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [dvel]; field_simp
  rw [a5, ← a4, ← a3, lenForm]
  have b1 : Real.pi⁻¹ * ((Real.exp (2 * areaFun (wulff u (lineC c z t))) - Real.exp (2 * areaFun (wulff u c)) -
      2 * Real.exp (2 * areaFun (wulff u c)) * μ * t) / t ^ 2) =
      ((volume (wulff u (lineC c z t))).toReal - V - 2 * V * μ * t) / t ^ 2 := by
    rw [hV, volume_eq_exp hP.isBody, volume_eq_exp h1.isBody]; ring
  rw [b1, a1]
  field_simp
  ring

/-- **The reverse Minkowski inequality for the edge lengths.** -/
lemma IsPolygon.neg_pol_ge (hBM : ∀ q ∈ Icc (1 : ℝ) 3, LogBrunnMinkowski q) (hP : IsPolygon u c) (hα : ∀ k, (α k : Dir) = u k) (x : ι → ℝ) :
    -(2 / (volume (wulff u c)).toReal * pol α (edgeLen α u c) x ^ 2) ≤
      -pol α x x - ∑ i, edgeLen α u c i * wid α x (α i) ^ 2 / Real.exp (c i) := by
  set V := (volume (wulff u c)).toReal with hV
  have V0 : 0 < V := hP.isBody.volume_toReal_pos
  set z : ι → ℝ := fun i => wid α x (α i) / Real.exp (c i) with hz
  have ez : ∀ i, Real.exp (c i) * z i = wid α x (α i) := fun i => by rw [hz]; field_simp
  have hm := hP.tendsto_lenForm hα z
  set μ := ∑ i, weight areaFun u c i * z i with hμ
  have a4 : V * μ = pol α (edgeLen α u c) x := by
    rw [hμ, Finset.mul_sum, pol]
    exact Finset.sum_congr rfl fun i _ => by rw [← ez, ← mul_assoc, ← mul_assoc, hP.edgeLen_mul_exp hα i]
  have lim : Tendsto (lenForm α u c z) (𝓝[≠] 0) (𝓝 (-pol α x x - ∑ i, edgeLen α u c i * wid α x (α i) ^ 2 / Real.exp (c i))) := by
    have s1 : Tendsto (fun t => ∑ i, edgeLen α u c i * (Real.exp (c i) * dvel z t i ^ 2)) (𝓝[≠] 0)
        (𝓝 (∑ i, edgeLen α u c i * wid α x (α i) ^ 2 / Real.exp (c i))) := by
      refine tendsto_finsetSum _ fun i _ => ?_
      have := (((tendsto_dvel z i).pow 2).const_mul (Real.exp (c i))).const_mul (edgeLen α u c i)
      convert this using 2
      rw [← ez]; field_simp
    have s2 : Tendsto (fun t => pol α (dlen α u c z t) (dlen α u c z t)) (𝓝[≠] 0) (𝓝 (pol α x x)) := by
      -- the difference with `x` has small support numbers
      have q1 : Tendsto (fun t => pol α x (dlen α u c z t)) (𝓝[≠] 0) (𝓝 (pol α x x)) := by
        have := hP.tendsto_pol_dlen hα z x
        simp only [ez] at this
        exact this
      have q2 : Tendsto (fun t => ∑ i, (edgeLen α u (lineC c z t) i - edgeLen α u c i - t * x i) *
          (Real.exp (c i) * ((dvel z t i - z i) / t))) (𝓝[≠] 0) (𝓝 0) := by
        have h0 : ∑ i, (edgeLen α u c i - edgeLen α u c i - 0 * x i) * (Real.exp (c i) * (z i ^ 2 / 2)) = 0 := by simp
        refine Eq.subst (motive := fun r => Tendsto _ (𝓝[≠] (0 : ℝ)) (𝓝 r)) h0 (tendsto_finsetSum _ fun i _ => Tendsto.mul ?_ (Tendsto.const_mul _ ?_))
        · have h1 : Tendsto (fun t : ℝ => lineC c z t) (𝓝 0) (𝓝 c) := by
            have h : Continuous fun t : ℝ => lineC c z t := by unfold lineC; fun_prop
            have := h.tendsto 0
            rwa [show lineC c z 0 = c by funext i; simp] at this
          have h2 := ((hP.continuousAt_edgeLen hα i).tendsto.comp h1).sub_const (edgeLen α u c i)
          exact (h2.sub (tendsto_id.mul_const (x i))).mono_left nhdsWithin_le_nhds
        · have h1 : TwiceDiffAt (fun t : ℝ => Real.exp (t * z i)) 0 := twiceDiffAt_of_contDiffAt (by fun_prop)
          have h2 := tendsto_taylor_two h1
          have d1 : deriv (fun t : ℝ => Real.exp (t * z i)) = fun t => Real.exp (t * z i) * z i := by
            funext t
            have := ((hasDerivAt_id' t).mul_const (z i)).exp.deriv
            rwa [one_mul] at this
          have d2 : HasDerivAt (fun t : ℝ => Real.exp (t * z i) * z i) (z i ^ 2) 0 := by
            have := ((hasDerivAt_id' (0 : ℝ)).mul_const (z i)).exp.mul_const (z i)
            refine this.congr_deriv ?_
            simp [sq]
          rw [iteratedDeriv_two, d1, d2.deriv] at h2
          refine h2.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
          rw [dvel, zero_mul, Real.exp_zero]; field_simp
      have q3 := (q1.const_mul 2).sub_const (pol α x x) |>.add q2
      rw [add_zero, show 2 * pol α x x - pol α x x = pol α x x by ring] at q3
      refine q3.congr' ?_
      filter_upwards [(hP.eventually_wid_dlen hα z).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t h1 (ht : t ≠ 0)
      have e1 := pol_self_eq (α := α) x (dlen α u c z t)
      have e2 : pol α (dlen α u c z t - x) (dlen α u c z t - x) = ∑ i, (edgeLen α u (lineC c z t) i - edgeLen α u c i - t * x i) *
          (Real.exp (c i) * ((dvel z t i - z i) / t)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [wid_sub, h1 i, ← ez, dlen]
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        field_simp
      rw [e1, e2, pol_sub_right]; ring
    exact s2.neg.sub s1
  have e := tendsto_nhds_unique lim hm
  rw [e, ← a4]
  have Q0 : 0 ≤ curv areaFun u c z := (logFunctional_logChord (ExpLaw.single expOne) hBM).curv_nonneg hP z
  have : 2 / V * (V * μ) ^ 2 = 2 * V * μ ^ 2 := by field_simp
  rw [this]
  nlinarith

end Limit

end InverseConstants
