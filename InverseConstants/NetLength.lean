/-
Copyright (c) 2026 YK-math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: YK-math
-/
module

public import InverseConstants.AreaDegree
public import InverseConstants.SmallScale

/-!
# Edge lengths of polygons with redundant constraints

The support function of a polygon is half the sum of the projections of its edges, also if some constraints are redundant. The derivative
of the support function is determined by any contact point.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal Pointwise

namespace InverseConstants

variable {ι : Type} {u : ι → Dir} {α c c' x y : ι → ℝ} {i : ι}

/-- Finitely many different normals which bound a set. -/
structure IsNet (α : ι → ℝ) (u : ι → Dir) (c : ι → ℝ) : Prop where
  inj : Function.Injective u
  ang : ∀ k, (α k : Dir) = u k
  bdd : Bornology.IsBounded (wulff u c)

/-- The support function of the zonotope with the edge lengths `x`. -/
noncomputable def wid [Fintype ι] (α x : ι → ℝ) (θ : ℝ) : ℝ := 2⁻¹ * ∑ i, x i * |Real.sin (α i - θ)|

/-- The derivative of `wid` away from the normals. -/
noncomputable def wid1 [Fintype ι] (α x : ι → ℝ) (θ : ℝ) : ℝ := -(2⁻¹ * ∑ i, x i * (sg (Real.sin (α i - θ)) * Real.cos (α i - θ)))

/-- The polarized area. -/
noncomputable def pol [Fintype ι] (α x y : ι → ℝ) : ℝ := ∑ i, x i * wid α y (α i)

lemma sin_sub_ne (hu : Function.Injective u) (hα : ∀ k, (α k : Dir) = u k) {i j : ι} (h : i ≠ j) : Real.sin (α i - α j) ≠ 0 := by
  intro h0
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 h0
  refine h (hu ?_)
  rw [← hα, ← hα, ← sub_eq_zero, ← AddCircle.coe_sub, ← hn]
  exact (AddCircle.coe_eq_zero_iff Real.pi).2 ⟨n, by rw [zsmul_eq_mul]⟩

lemma proj_pt (hα : ∀ k, (α k : Dir) = u k) (i j : ι) (X : ℝ) :
    proj (u j) (pt α i c X) = |Real.exp (c i) * Real.cos (α j - α i) + X * Real.sin (α j - α i)| := by
  rw [← hα, proj_coe_eq, pt, inner_unitVec_linePt]

lemma proj_pt_self (hα : ∀ k, (α k : Dir) = u k) (i : ι) (X : ℝ) : proj (u i) (pt α i c X) = Real.exp (c i) := by
  rw [proj_pt hα]; simp

lemma volume_edgeSet_ne_top (hb : Bornology.IsBounded (wulff u c)) (i : ι) : volume (edgeSet α u c i) ≠ ∞ := by
  obtain ⟨R, hR⟩ := hb.exists_norm_le
  exact chord_set_ne_top hR _ _

/-- An edge of positive length has a point where the other constraints are strict. -/
lemma exists_strict (hu : Function.Injective u) (hα : ∀ k, (α k : Dir) = u k) (h : 0 < edgeLen α u c i) :
    ∃ X, ∀ j, j ≠ i → proj (u j) (pt α i c X) < Real.exp (c j) := by
  have h1 : ¬ (edgeSet α u c i).Subsingleton := fun hs => by
    rw [edgeLen, hs.measure_zero] at h; simp at h
  rw [not_subsingleton_iff] at h1
  obtain ⟨X₁, h1, X₂, h2, h12⟩ := h1
  refine ⟨(X₁ + X₂) / 2, fun j hj => ?_⟩
  have s := sin_sub_ne hu hα hj
  have a1 := h1 j
  have a2 := h2 j
  rw [proj_pt hα] at a1 a2 ⊢
  rw [abs_le] at a1 a2
  have ne : X₁ * Real.sin (α j - α i) ≠ X₂ * Real.sin (α j - α i) := fun e => h12 (mul_right_cancel₀ s e)
  have hE := Real.exp_pos (c j)
  rw [abs_lt]
  rcases lt_or_gt_of_ne ne with g | g <;> constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]

lemma isOpen_strict [Finite ι] (hα : ∀ k, (α k : Dir) = u k) (i : ι) (c : ι → ℝ) :
    IsOpen {X : ℝ | ∀ j, j ≠ i → proj (u j) (pt α i c X) < Real.exp (c j)} := by
  have : {X : ℝ | ∀ j, j ≠ i → proj (u j) (pt α i c X) < Real.exp (c j)} =
      ⋂ j, {X : ℝ | j ≠ i → |Real.exp (c i) * Real.cos (α j - α i) + X * Real.sin (α j - α i)| < Real.exp (c j)} := by
    ext X; simp [proj_pt hα]
  rw [this]
  refine isOpen_iInter_of_finite fun j => ?_
  by_cases h : j = i
  · simp [h]
  · simp only [ne_eq, h, not_false_eq_true, true_imp_iff]
    exact isOpen_lt (by fun_prop) continuous_const

lemma edgeLen_pos_of_strict [Finite ι] (hα : ∀ k, (α k : Dir) = u k) (hb : Bornology.IsBounded (wulff u c)) {X : ℝ}
    (h : ∀ j, j ≠ i → proj (u j) (pt α i c X) < Real.exp (c j)) : 0 < edgeLen α u c i := by
  refine ENNReal.toReal_pos (ne_of_gt ?_) (volume_edgeSet_ne_top hb i)
  refine ((isOpen_strict hα i c).measure_pos volume ⟨X, h⟩).trans_le (measure_mono fun Y hY j => ?_)
  by_cases hj : j = i
  · subst hj; exact (proj_pt_self hα _ _).le
  · exact (hY j hj).le

/-- A positive edge length remains positive under small changes of the constraints. -/
lemma eventually_edgeLen_pos [Finite ι] (hu : Function.Injective u) (hα : ∀ k, (α k : Dir) = u k)
    (hb : ∀ c', Bornology.IsBounded (wulff u c')) (h : 0 < edgeLen α u c i) : ∀ᶠ c' in 𝓝 c, 0 < edgeLen α u c' i := by
  obtain ⟨X, hX⟩ := exists_strict hu hα h
  have : ∀ᶠ c' in 𝓝 c, ∀ j, j ≠ i → proj (u j) (pt α i c' X) < Real.exp (c' j) := by
    refine eventually_all.2 fun j => ?_
    by_cases hj : j = i
    · simp [hj]
    have h1 := hX j hj
    simp only [proj_pt hα] at h1 ⊢
    have a : ContinuousAt (fun c' : ι → ℝ => |Real.exp (c' i) * Real.cos (α j - α i) + X * Real.sin (α j - α i)|) c :=
      ((((Real.continuous_exp.comp (continuous_apply i)).mul continuous_const).add continuous_const).abs).continuousAt
    have b : ContinuousAt (fun c' : ι → ℝ => Real.exp (c' j)) c := (Real.continuous_exp.comp (continuous_apply j)).continuousAt
    exact (a.eventually_lt b h1).mono fun _ h _ => h
  exact this.mono fun c' h' => edgeLen_pos_of_strict hα (hb c') h'

/-- The weights of the area have total mass one. -/
lemma sum_weight_area [Fintype ι] [DecidableEq ι] (hP : IsPolygon u c) : ∑ i, weight areaFun u c i = 1 := by
  have h1 := (eventually_deriv_line (twiceDiffAt_logChord_polygon (ExpLaw.single expOne).mem hP) (fun _ => 1) 0).self_of_nhds
  have h2 : (fun s : ℝ => areaFun (wulff u (c + (s - 0) • fun _ => (1 : ℝ)))) = fun s => areaFun (wulff u c) + s := by
    funext s
    rw [← logChord_exp_smul (ExpLaw.single expOne).mem hP.isBody, smul_wulff]
    congr 2; funext i; simp
  rw [h2] at h1
  have h3 := h1.unique ((hasDerivAt_id (0 : ℝ)).const_add _)
  rw [clm_eq_sum] at h3
  simpa [weight] using h3

variable [Fintype ι]

/-- The formula for the support function, and the constraints with an edge are attained. -/
lemma IsNet.main (H : IsNet α u c) : (∀ θ : ℝ, wid α (edgeLen α u c) θ = supp (wulff u c) θ) ∧
    (∀ i, 0 < edgeLen α u c i → supp (wulff u c) (u i) = Real.exp (c i)) ∧
    ∑ i, edgeLen α u c i * Real.exp (c i) = (volume (wulff u c)).toReal := by
  classical
  set f : Dir → ℝ := Function.extend u c 0 with hf
  have fu : ∀ i, f (u i) = c i := fun i => H.inj.extend_apply c 0 i
  set S : Finset Dir := Finset.univ.image u with hS
  have eS : net S f = wulff u c := by
    ext x; rw [mem_net]; simp [hS, mem_wulff, fu]
  obtain ⟨S₀, hS₀, e0, hP⟩ := exists_reduced S f (by rw [eS]; exact H.bdd)
  have e0' : wulff (fun i : S₀ => (i : Dir)) (fun i : S₀ => f i) = wulff u c := e0.trans eS
  have hs : ∀ s : S₀, ∃ i, u i = s := fun s => by
    have := hS₀ s.2; simpa [hS] using this
  choose e he using hs
  have ce : ∀ s : S₀, f s = c (e s) := fun s => by rw [← he, fu]
  have ein : Function.Injective e := fun s t h => Subtype.ext (by rw [← he, ← he, h])
  have hα0 : ∀ s : S₀, ((α (e s) : ℝ) : Dir) = (s : Dir) := fun s => by rw [H.ang, he]
  have eL : ∀ s : S₀, edgeLen (fun s => α (e s)) (fun i : S₀ => (i : Dir)) (fun i : S₀ => f i) s = edgeLen α u c (e s) := fun s => by
    unfold edgeLen edgeSet pt
    rw [e0']
    simp only [ce]
  have zero : ∀ i, i ∉ Set.range e → edgeLen α u c i = 0 := fun i hi => by
    by_contra h0
    obtain ⟨X, hX⟩ := exists_strict H.inj H.ang (lt_of_le_of_ne (edgeLen_nonneg i) (Ne.symm h0))
    have h1 : ∀ᶠ r in 𝓝 (1 : ℝ), ∀ j, j ≠ i → |r| * proj (u j) (pt α i c X) < Real.exp (c j) := by
      refine eventually_all.2 fun j => ?_
      by_cases hj : j = i
      · simp [hj]
      have a : ContinuousAt (fun r : ℝ => |r| * proj (u j) (pt α i c X)) 1 := by fun_prop
      exact (a.eventually_lt continuousAt_const (by simpa using hX j hj)).mono fun _ h _ => h
    obtain ⟨r, hr, hr1⟩ := ((h1.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (1 : ℝ)))).exists
    have hr1 : 1 < r := hr1
    have hm : r • pt α i c X ∈ wulff u c := by
      rw [← e0']; intro s
      show proj (s : Dir) _ ≤ Real.exp (f s)
      rw [ce, ← he, proj_smul]
      exact (hr _ fun h => hi ⟨s, h⟩).le
    have h2 := hm i
    rw [proj_smul, proj_pt_self H.ang, abs_of_pos (by linarith)] at h2
    nlinarith [Real.exp_pos (c i)]
  refine ⟨?_, ?_, ?_⟩
  · intro θ
    have h := sum_edgeLen hP hα0 θ
    rw [e0'] at h
    rw [wid, show supp (wulff u c) (θ : Dir) = 2⁻¹ * (2 * supp (wulff u c) θ) by ring, ← h]
    congr 1
    symm
    refine Fintype.sum_of_injective e ein _ _ (fun i hi => by rw [zero i hi, zero_mul]) fun s => by rw [eL]
  · intro i hi
    have : i ∈ Set.range e := by
      by_contra h; rw [zero i h] at hi; exact lt_irrefl _ hi
    obtain ⟨s, rfl⟩ := this
    have h := hP.logSupp_eq s
    rw [e0', ce] at h
    rw [← h, he, (isBody_of_finite H.bdd).exp_logSupp]
  · have h1 : ∑ i, edgeLen α u c i * Real.exp (c i) =
        ∑ s : S₀, edgeLen (fun s => α (e s)) (fun i : S₀ => (i : Dir)) (fun i : S₀ => f i) s * Real.exp (f s) := by
      symm
      exact Fintype.sum_of_injective e ein _ _ (fun i hi => by rw [zero i hi, zero_mul]) fun s => by rw [eL, ce]
    have h2 : Real.pi * ∑ s : S₀, edgeLen (fun s => α (e s)) (fun i : S₀ => (i : Dir)) (fun i : S₀ => f i) s * Real.exp (f s) =
        Real.pi * (volume (wulff u c)).toReal := by
      have h3 := sum_weight_area hP
      rw [Finset.mul_sum, ← (isBody_of_finite H.bdd).chordInt_one, ← e0']
      refine Eq.trans ?_ (mul_one _)
      refine Eq.trans ?_ (congrArg (chordInt 1 (wulff (fun i : S₀ => (i : Dir)) fun i : S₀ => f i) * ·) h3)
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ => by rw [← edgeLen_weight hP hα0 s]; ring
    rw [h1]
    exact mul_left_cancel₀ Real.pi_ne_zero h2

lemma IsNet.isBody (H : IsNet α u c) : IsBody (wulff u c) := isBody_of_finite H.bdd

lemma IsNet.wid_eq (H : IsNet α u c) (θ : ℝ) : wid α (edgeLen α u c) θ = supp (wulff u c) θ := H.main.1 θ

lemma IsNet.wid_ang (H : IsNet α u c) (i : ι) : wid α (edgeLen α u c) (α i) = supp (wulff u c) (u i) := by
  rw [H.wid_eq, H.ang]

lemma IsNet.supp_eq (H : IsNet α u c) (h : 0 < edgeLen α u c i) : supp (wulff u c) (u i) = Real.exp (c i) := H.main.2.1 i h

lemma IsNet.supp_le (H : IsNet α u c) (i : ι) : supp (wulff u c) (u i) ≤ Real.exp (c i) := supp_wulff_le H.isBody i

lemma IsNet.congr (H : IsNet α u c) (c' : ι → ℝ) : IsNet α u c' := ⟨H.inj, H.ang, (isBody_all H.bdd c').compact.isBounded⟩

/-! ### Linear operations -/

lemma wid_add (θ : ℝ) : wid α (x + y) θ = wid α x θ + wid α y θ := by
  simp only [wid, Pi.add_apply, add_mul, Finset.sum_add_distrib]; ring

lemma wid_sub (θ : ℝ) : wid α (x - y) θ = wid α x θ - wid α y θ := by
  simp only [wid, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]; ring

lemma wid_smul (r θ : ℝ) : wid α (r • x) θ = r * wid α x θ := by
  simp only [wid, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]; ring

lemma wid1_sub (θ : ℝ) : wid1 α (x - y) θ = wid1 α x θ - wid1 α y θ := by
  simp only [wid1, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]; ring

lemma wid1_smul (r θ : ℝ) : wid1 α (r • x) θ = r * wid1 α x θ := by
  simp only [wid1, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]; ring

lemma pol_symm : pol α x y = pol α y x := by
  simp only [pol, wid, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← abs_neg (Real.sin (α i - α j)), ← Real.sin_neg, neg_sub]; ring

lemma pol_sub_right (z : ι → ℝ) : pol α x (y - z) = pol α x y - pol α x z := by
  simp only [pol, wid_sub, mul_sub, Finset.sum_sub_distrib]

lemma pol_add_right (z : ι → ℝ) : pol α x (y + z) = pol α x y + pol α x z := by
  simp only [pol, wid_add, mul_add, Finset.sum_add_distrib]

lemma pol_smul_right (r : ℝ) : pol α x (r • y) = r * pol α x y := by
  simp only [pol, wid_smul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma pol_smul_left (r : ℝ) : pol α (r • x) y = r * pol α x y := by rw [pol_symm, pol_smul_right, pol_symm]

/-! ### The derivative and contact points -/

lemma hasDerivAt_abs_sin {a θ : ℝ} (h : Real.sin (a - θ) ≠ 0) :
    HasDerivAt (fun θ => |Real.sin (a - θ)|) (-(sg (Real.sin (a - θ)) * Real.cos (a - θ))) θ := by
  have h1 : HasDerivAt (fun θ => Real.sin (a - θ)) (-Real.cos (a - θ)) θ := by
    have := ((hasDerivAt_id' θ).const_sub a).sin
    simpa using this
  rcases lt_or_gt_of_ne h with g | g
  · refine (h1.neg.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [h1.continuousAt.eventually (eventually_lt_nhds g)] with t ht
      exact abs_of_neg ht
    · rw [sg, ite_eq_right (by linarith)]; ring
  · refine (h1.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [h1.continuousAt.eventually (eventually_gt_nhds g)] with t ht
      exact abs_of_pos ht
    · rw [sg, ite_eq_left g]; ring

lemma hasDerivAt_wid {θ : ℝ} (h : ∀ i, Real.sin (α i - θ) ≠ 0) : HasDerivAt (wid α x) (wid1 α x θ) θ := by
  have := (HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) => (hasDerivAt_abs_sin (h i)).const_mul (x i)).const_mul (2⁻¹ : ℝ)
  refine this.congr_deriv ?_
  rw [wid1, ← mul_neg, ← Finset.sum_neg_distrib]; simp only [mul_neg]

lemma inner_along_eq (θ : ℝ) (y : Plane) : HasDerivAt (fun φ => inner ℝ (unitVec φ) y) (inner ℝ (along θ) y) θ := by
  obtain ⟨s, τ, rfl⟩ := exists_linePt θ y
  have e : ∀ φ, inner ℝ (unitVec φ) (linePt θ s τ) = s * Real.cos (φ - θ) + τ * Real.sin (φ - θ) := fun φ => inner_unitVec_linePt _ _ _ _
  have e2 : inner ℝ (along θ) (linePt θ s τ) = τ := by
    rw [along, inner_unitVec_linePt]; simp
  simp only [e, e2]
  have h := (hasDerivAt_id' θ).sub_const θ
  refine ((h.cos.const_mul s).add (h.sin.const_mul τ)).congr_deriv (by simp)

/-- Any contact point determines the derivative of the support function. -/
lemma IsNet.wid1_eq (H : IsNet α u c) {θ : ℝ} (h : ∀ i, Real.sin (α i - θ) ≠ 0) {y : Plane} (hy : y ∈ wulff u c)
    (hy' : inner ℝ (unitVec θ) y = supp (wulff u c) θ) : wid1 α (edgeLen α u c) θ = inner ℝ (along θ) y := by
  have d := (hasDerivAt_wid (x := edgeLen α u c) h).sub (inner_along_eq θ y)
  have m : IsLocalMin (fun φ => wid α (edgeLen α u c) φ - inner ℝ (unitVec φ) y) θ := by
    refine Eventually.of_forall fun φ => ?_
    simp only [H.wid_eq, hy', sub_self]
    have := H.isBody.proj_le_supp hy (φ : Dir)
    rw [proj_coe_eq] at this
    linarith [le_abs_self (inner ℝ (unitVec φ) y)]
  exact sub_eq_zero.1 (m.hasDerivAt_eq_zero d)

/-- The contact point given by the edge lengths. -/
noncomputable def ctc (α x : ι → ℝ) (θ : ℝ) : Plane := (2⁻¹ : ℝ) • ∑ i, (x i * -sg (Real.sin (α i - θ))) • along (α i)

lemma inner_ctc (φ θ : ℝ) : inner ℝ (unitVec φ) (ctc α x θ) = 2⁻¹ * ∑ i, x i * (sg (Real.sin (α i - θ)) * Real.sin (α i - φ)) := by
  rw [ctc, inner_smul_right, inner_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_smul_right, inner_unitVec_along, ← neg_sub φ (α i), Real.sin_neg]; ring

lemma inner_ctc_self (θ : ℝ) : inner ℝ (unitVec θ) (ctc α x θ) = wid α x θ := by
  rw [inner_ctc, wid]; simp only [sg_mul_self]

lemma IsNet.ctc_mem (H : IsNet α u c) (θ : ℝ) : ctc α (edgeLen α u c) θ ∈ wulff u c := by
  refine H.isBody.mem_of_forall fun φ => ?_
  induction φ using QuotientAddGroup.induction_on with
  | H φ =>
  rw [proj_coe_eq, inner_ctc, ← H.wid_eq, wid, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)) (by norm_num)
  rw [abs_mul, abs_sg_mul, abs_of_nonneg (edgeLen_nonneg i)]

lemma norm_ctc_sub (θ : ℝ) : ‖ctc α x θ - ctc α y θ‖ ≤ ∑ i, |x i - y i| := by
  have e : ctc α x θ - ctc α y θ = (2⁻¹ : ℝ) • ∑ i, ((x i - y i) * -sg (Real.sin (α i - θ))) • along (α i) := by
    rw [ctc, ctc, ← smul_sub, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun i _ => ?_
    rw [← sub_smul]; congr 1; ring
  rw [e, norm_smul]
  have h : ‖∑ i, ((x i - y i) * -sg (Real.sin (α i - θ))) • along (α i)‖ ≤ ∑ i, |x i - y i| := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_smul, norm_along, mul_one, Real.norm_eq_abs, abs_mul, abs_neg]
    rcases sg_eq (Real.sin (α i - θ)) with h | h <;> rw [h] <;> simp
  have h2 : 0 ≤ ∑ i, |x i - y i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  rw [Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
  linarith [norm_nonneg (∑ i, ((x i - y i) * -sg (Real.sin (α i - θ))) • along (α i))]

/-! ### The area -/

lemma IsNet.sum_mul_exp (H : IsNet α u c) : pol α (edgeLen α u c) (edgeLen α u c) = ∑ i, edgeLen α u c i * Real.exp (c i) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases (edgeLen_nonneg (α := α) (u := u) (c := c) i).eq_or_lt with h | h
  · rw [← h]; simp
  · rw [H.wid_ang, H.supp_eq h]

lemma IsNet.area_eq (H : IsNet α u c) : pol α (edgeLen α u c) (edgeLen α u c) = (volume (wulff u c)).toReal :=
  H.sum_mul_exp.trans H.main.2.2

lemma IsNet.pol_le (H : IsNet α u c') (hx : ∀ i, 0 ≤ x i) : pol α x (edgeLen α u c') ≤ ∑ i, x i * Real.exp (c' i) :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (by rw [H.wid_ang]; exact H.supp_le i) (hx i)

end InverseConstants
