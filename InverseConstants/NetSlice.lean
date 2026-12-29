/-
Copyright (c) 2026 YK-math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: YK-math
-/
module

public import InverseConstants.NetLength

/-!
# The intersection of a polygon with a translate

The centred intersection is given by the same normals. Its edges are not longer than the edges of the polygon, the total loss of length
is at most proportional to the translation, and contact points are moved by half the translation.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal Pointwise

namespace InverseConstants

variable {ι : Type} {u : ι → Dir} {α c c' x y : ι → ℝ} {i : ι} {d : Plane} {k η θ σ : ℝ}

/-- The constraints of the centred intersection of two translates. -/
noncomputable def cutC (u : ι → Dir) (c : ι → ℝ) (d : Plane) (i : ι) : ℝ := Real.log (Real.exp (c i) - proj (u i) d / 2)

lemma cutC_pos (h : proj (u i) d ≤ Real.exp (c i)) : 0 < Real.exp (c i) - proj (u i) d / 2 := by
  linarith [Real.exp_pos (c i)]

lemma exp_cutC (h : proj (u i) d ≤ Real.exp (c i)) : Real.exp (cutC u c d i) = Real.exp (c i) - proj (u i) d / 2 :=
  Real.exp_log (cutC_pos h)

lemma sliceBody_eq (h : ∀ i, proj (u i) d ≤ Real.exp (c i)) : sliceBody (wulff u c) d = wulff u (cutC u c d) := by
  ext x
  constructor
  · intro hx i
    rw [exp_cutC (h i)]
    linarith [proj_add_half_le (hx.1 i) (hx.2 i)]
  · intro hx
    have e : ∀ i, proj (u i) ((1 / 2 : ℝ) • d) = proj (u i) d / 2 := fun i => by
      rw [proj_smul, abs_of_pos (by norm_num)]; ring
    refine ⟨fun i => ?_, fun i => ?_⟩ <;> have h1 := hx i <;> rw [exp_cutC (h i)] at h1
    · linarith [proj_add_le (u i) x ((1 / 2 : ℝ) • d), e i]
    · have := proj_add_le (u i) x (-((1 / 2 : ℝ) • d))
      rw [proj_neg, ← sub_eq_add_neg] at this
      linarith [e i]

lemma continuousAt_cutC [Finite ι] (h : ∀ i, proj (u i) d ≤ Real.exp (c i)) : ContinuousAt (fun c' => cutC u c' d) c := by
  refine continuousAt_pi.2 fun i => ?_
  have h1 : ContinuousAt (fun c' : ι → ℝ => Real.exp (c' i) - proj (u i) d / 2) c :=
    ((Real.continuous_exp.comp (continuous_apply i)).sub continuous_const).continuousAt
  exact h1.log (cutC_pos (h i)).ne'

/-- The edges of the intersection are not longer. -/
lemma edgeLen_cutC_le (H : ∀ k, (α k : Dir) = u k) (hb : Bornology.IsBounded (wulff u c)) (h : ∀ i, proj (u i) d ≤ Real.exp (c i)) (i : ι) :
    edgeLen α u (cutC u c d) i ≤ edgeLen α u c i := by
  obtain ⟨s, t, hd⟩ := exists_linePt (α i) d
  have hs : proj (u i) d = |s| := by rw [← H, hd, proj_linePt_self]
  obtain ⟨σ, hσ, hσs⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ σ * s = |s| := ⟨sg s, sg_eq s, sg_mul_self s⟩
  have sub : edgeSet α u (cutC u c d) i ⊆ (fun X => X + σ * t / 2) ⁻¹' edgeSet α u c i := by
    intro X hX
    change pt α i (cutC u c d) X ∈ wulff u (cutC u c d) at hX
    rw [← sliceBody_eq h] at hX
    have e : pt α i c (X + σ * t / 2) = pt α i (cutC u c d) X + (σ * (1 / 2)) • d := by
      have e1 : Real.exp (c i) = Real.exp (cutC u c d i) + σ * s / 2 := by rw [exp_cutC (h i), hs, hσs]; ring
      have e2 : (σ * (1 / 2)) • d = (σ * (1 / 2)) • linePt (α i) s t := by rw [← hd]
      rw [e2, pt, pt, e1]
      simp only [linePt]
      module
    change pt α i c (X + σ * t / 2) ∈ wulff u c
    rw [e]
    rcases hσ with rfl | rfl
    · simpa using hX.1
    · have := hX.2
      rw [sub_eq_add_neg, ← neg_smul] at this
      convert this using 2; norm_num
  have m := measure_mono (μ := volume) sub
  rw [measure_preimage_add_right] at m
  exact ENNReal.toReal_mono (volume_edgeSet_ne_top hb i) m

lemma smul_subset_sliceBody {K : Set Plane} (hK : IsBody K) (hk : 0 < k) (hb : Metric.closedBall 0 k ⊆ K) (hd : ‖d‖ ≤ k) {x : Plane}
    (hx : x ∈ K) : (1 - ‖d‖ / (2 * k)) • x ∈ sliceBody K d := by
  have h0 := norm_nonneg d
  have l1 : ‖d‖ / (2 * k) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have key : ∀ e : Plane, ‖e‖ = ‖d‖ → (1 - ‖d‖ / (2 * k)) • x + (1 / 2 : ℝ) • e ∈ K := fun e he => by
    rcases h0.eq_or_lt with h | h
    · have : e = 0 := norm_eq_zero.1 (he.trans h.symm)
      rw [this, ← h]; simpa using hx
    · have hy : (k / ‖d‖) • e ∈ K := hb (by
        rw [mem_closedBall_zero_iff, norm_smul, he, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ h.ne'])
      have := hK.convex hx hy (a := 1 - ‖d‖ / (2 * k)) (b := ‖d‖ / (2 * k)) (by linarith) (by positivity) (by ring)
      convert this using 2
      rw [smul_smul]; congr 1; field_simp
  refine ⟨key d rfl, ?_⟩
  have := key (-d) (norm_neg d)
  rwa [smul_neg, ← sub_eq_add_neg] at this

lemma supp_sub_supp_sliceBody_le {K : Set Plane} (hK : IsBody K) (hk : 0 < k) (hb : Metric.closedBall 0 k ⊆ K) (hd : ‖d‖ ≤ k)
    (h1 : ∀ x ∈ K, ‖x‖ ≤ 1) (θ : Dir) : supp K θ - supp (sliceBody K d) θ ≤ ‖d‖ / (2 * k) := by
  have h0 := norm_nonneg d
  have l0 : 0 ≤ ‖d‖ / (2 * k) := by positivity
  have l1 : ‖d‖ / (2 * k) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  obtain ⟨x, hx, hxθ⟩ := hK.exists_supp_eq θ
  have h2 := (hK.isBody_sliceBody hk hb hd).proj_le_supp (smul_subset_sliceBody hK hk hb hd hx) θ
  rw [proj_smul, abs_of_nonneg (by linarith), hxθ] at h2
  have h3 : supp K θ ≤ 1 := by rw [← hxθ]; exact (proj_le_norm _ _).trans (h1 x hx)
  nlinarith

lemma one_le_abs_sin_add (a : ℝ) : 1 ≤ |Real.sin (a - 0)| + |Real.sin (a - Real.pi / 2)| := by
  rw [sub_zero, Real.sin_sub_pi_div_two, abs_neg]
  have h1 := Real.abs_sin_le_one a
  have h2 := Real.abs_cos_le_one a
  have h3 := Real.sin_sq_add_cos_sq a
  rw [← sq_abs (Real.sin a), ← sq_abs (Real.cos a)] at h3
  nlinarith [abs_nonneg (Real.sin a), abs_nonneg (Real.cos a)]

/-- Perturbing the constraints and then cutting. -/
lemma cutC_le (h : proj (u i) d ≤ Real.exp (c i)) (h' : proj (u i) d ≤ Real.exp (c' i)) (hη : 0 ≤ η) (hc : c' i ≤ c i + η) (hη1 : η ≤ 1) :
    cutC u c' d i ≤ cutC u c d i + 4 * η := by
  have p := cutC_pos h
  have p' := cutC_pos h'
  have e := Real.exp_pos (c i)
  rw [← Real.exp_le_exp, Real.exp_add, exp_cutC h, exp_cutC h']
  have h1 : Real.exp (c' i) ≤ Real.exp (c i) * Real.exp η := by rw [← Real.exp_add]; exact Real.exp_le_exp.2 hc
  have h2 := Real.abs_exp_sub_one_le (x := η) (by rwa [abs_of_nonneg hη])
  rw [abs_of_nonneg hη] at h2
  have h3 := (abs_le.1 h2).2
  have h4 := Real.add_one_le_exp (4 * η)
  have h5 : Real.exp (c i) * Real.exp η ≤ Real.exp (c i) * (1 + 2 * η) := by gcongr; linarith
  have h6 : (Real.exp (c i) - proj (u i) d / 2) * (4 * η + 1) ≤ (Real.exp (c i) - proj (u i) d / 2) * Real.exp (4 * η) := by gcongr
  nlinarith [mul_nonneg hη (sub_nonneg.2 h)]

variable [Fintype ι]

/-- The total loss of length. -/
lemma IsNet.sum_sub_edgeLen_le (H : IsNet α u c) (hk : 0 < k) (hb : Metric.closedBall 0 k ⊆ wulff u c) (hd : ‖d‖ ≤ k)
    (h1 : ∀ x ∈ wulff u c, ‖x‖ ≤ 1) (h : ∀ i, proj (u i) d ≤ Real.exp (c i)) :
    ∑ i, (edgeLen α u c i - edgeLen α u (cutC u c d) i) ≤ 2 * ‖d‖ / k := by
  have H' := H.congr (cutC u c d)
  have a := supp_sub_supp_sliceBody_le H.isBody hk hb hd h1 ((0 : ℝ) : Dir)
  have b := supp_sub_supp_sliceBody_le H.isBody hk hb hd h1 ((Real.pi / 2 : ℝ) : Dir)
  rw [sliceBody_eq h, ← H.wid_eq, ← H'.wid_eq, ← wid_sub] at a b
  have key : ∑ i, (edgeLen α u c i - edgeLen α u (cutC u c d) i) ≤
      2 * (wid α (edgeLen α u c - edgeLen α u (cutC u c d)) 0 + wid α (edgeLen α u c - edgeLen α u (cutC u c d)) (Real.pi / 2)) := by
    rw [wid, wid, ← mul_add, ← mul_assoc, mul_inv_cancel₀ (two_ne_zero), one_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have := edgeLen_cutC_le H.ang H.bdd h i
    rw [← mul_add]
    exact le_mul_of_one_le_right (sub_nonneg.2 this) (one_le_abs_sin_add _)
  refine key.trans ?_
  calc _ ≤ 2 * (‖d‖ / (2 * k) + ‖d‖ / (2 * k)) := by gcongr
    _ = _ := by field_simp; ring

/-- The contact point of the intersection. -/
lemma contact_slice {K : Set Plane} (hK : IsBody K) (hS : IsBody (sliceBody K d)) {x : Plane} (hx : x ∈ K)
    (hxθ : inner ℝ (unitVec θ) x = supp K θ) (hσ : σ = 1 ∨ σ = -1) (hd : x - σ • d ∈ K) :
    x - (σ / 2) • d ∈ sliceBody K d ∧ inner ℝ (unitVec θ) (x - (σ / 2) • d) = supp (sliceBody K d) θ := by
  have m : x - (σ / 2) • d ∈ sliceBody K d := by
    rcases hσ with rfl | rfl
    · exact ⟨by convert hx using 1; module, by convert hd using 1; module⟩
    · exact ⟨by convert hd using 1; module, by convert hx using 1; module⟩
  refine ⟨m, le_antisymm ?_ (hS.supp_le fun y hy => ?_)⟩
  · have := hS.proj_le_supp m (θ : Dir)
    rw [proj_coe_eq] at this
    exact (le_abs_self _).trans this
  · have h1 := hK.proj_le_supp hd (θ : Dir)
    have h2 := hK.proj_le_supp hy.1 (θ : Dir)
    have h3 := hK.proj_le_supp hy.2 (θ : Dir)
    rw [proj_coe_eq, ← hxθ] at h1 h2 h3
    rw [proj_coe_eq]
    simp only [inner_sub_right, inner_add_right, inner_smul_right] at h1 h2 h3 ⊢
    rw [abs_le] at h1 h2 h3 ⊢
    rcases hσ with rfl | rfl <;> constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

/-- The change of the support function under a perturbation is not affected by the cut in the directions where the contact point stays. -/
lemma IsNet.wid_error (H : IsNet α u c) (h : ∀ i, proj (u i) d ≤ Real.exp (c i)) (h' : ∀ i, proj (u i) d ≤ Real.exp (c' i))
    (hθ : ∀ i, Real.sin (α i - θ) ≠ 0) (hσ : σ = 1 ∨ σ = -1) {x x' : Plane} (hx : x ∈ wulff u c) (hx' : x' ∈ wulff u c')
    (e : inner ℝ (unitVec θ) x = supp (wulff u c) θ) (e' : inner ℝ (unitVec θ) x' = supp (wulff u c') θ)
    (hd : x - σ • d ∈ wulff u c) (hd' : x' - σ • d ∈ wulff u c') :
    wid α ((edgeLen α u c' - edgeLen α u c) - (edgeLen α u (cutC u c' d) - edgeLen α u (cutC u c d))) θ = 0 ∧
    wid1 α ((edgeLen α u c' - edgeLen α u c) - (edgeLen α u (cutC u c' d) - edgeLen α u (cutC u c d))) θ = 0 := by
  have H' := H.congr c'
  have G := H.congr (cutC u c d)
  have G' := H.congr (cutC u c' d)
  have a := contact_slice H.isBody (by rw [sliceBody_eq h]; exact G.isBody) hx e hσ hd
  have a' := contact_slice H'.isBody (by rw [sliceBody_eq h']; exact G'.isBody) hx' e' hσ hd'
  rw [sliceBody_eq h] at a
  rw [sliceBody_eq h'] at a'
  constructor
  · rw [wid_sub, wid_sub, wid_sub, H.wid_eq, H'.wid_eq, G.wid_eq, G'.wid_eq, ← e, ← e', ← a.2, ← a'.2]
    simp only [inner_sub_right]; ring
  · rw [wid1_sub, wid1_sub, wid1_sub, H.wid1_eq hθ hx e, H'.wid1_eq hθ hx' e', G.wid1_eq hθ a.1 a.2, G'.wid1_eq hθ a'.1 a'.2]
    simp only [inner_sub_right]; ring

/-- The support numbers depend continuously on the constraints. -/
lemma IsNet.supp_le_mul (H : IsNet α u c) {s : ℝ} (hc : ∀ i, c' i ≤ c i + s) (θ : Dir) :
    supp (wulff u c') θ ≤ Real.exp s * supp (wulff u c) θ :=
  supp_le_of_subset (H.congr c').isBody H.isBody (wulff_sub_subset hc) θ

lemma IsNet.continuousAt_supp (H : IsNet α u c) (θ : Dir) : ContinuousAt (fun c' => supp (wulff u c') θ) c := by
  have h1 : Tendsto (fun c' : ι → ℝ => Real.exp (dist c' c) * supp (wulff u c) θ) (𝓝 c) (𝓝 (supp (wulff u c) θ)) := by
    have : ContinuousAt (fun c' : ι → ℝ => Real.exp (dist c' c) * supp (wulff u c) θ) c := by fun_prop
    simpa [ContinuousAt] using this
  have h2 : Tendsto (fun c' : ι → ℝ => Real.exp (-dist c' c) * supp (wulff u c) θ) (𝓝 c) (𝓝 (supp (wulff u c) θ)) := by
    have : ContinuousAt (fun c' : ι → ℝ => Real.exp (-dist c' c) * supp (wulff u c) θ) c := by fun_prop
    simpa [ContinuousAt] using this
  have b : ∀ (c' : ι → ℝ) i, |c' i - c i| ≤ dist c' c := fun c' i => by rw [← Real.dist_eq]; exact dist_le_pi_dist c' c i
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h2 h1 (fun c' => ?_) fun c' => ?_
  · have := (H.congr c').supp_le_mul (c' := c) (s := dist c' c) (fun i => by linarith [(abs_le.1 (b c' i)).1]) θ
    show Real.exp (-dist c' c) * _ ≤ _
    rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]; exact this
  · exact H.supp_le_mul (fun i => by linarith [(abs_le.1 (b c' i)).2]) θ

/-- For small perturbations the error is orthogonal to the change of the lengths. -/
lemma IsNet.eventually_pol_eq_zero (H : IsNet α u c) (h : ∀ i, proj (u i) d < Real.exp (c i)) (hP : IsPolygon u c) :
    ∀ᶠ c' in 𝓝 c, ∀ i, edgeLen α u (cutC u c' d) i - edgeLen α u (cutC u c d) i = 0 ∨
      wid α ((edgeLen α u c' - edgeLen α u c) - (edgeLen α u (cutC u c' d) - edgeLen α u (cutC u c d))) (α i) = 0 := by
  have h0 : ∀ i, proj (u i) d ≤ Real.exp (c i) := fun i => (h i).le
  have hcut : Tendsto (fun c' => cutC u c' d) (𝓝 c) (𝓝 (cutC u c d)) := continuousAt_cutC h0
  have G := H.congr (cutC u c d)
  have h1 : ∀ᶠ c' in 𝓝 c, ∀ i, proj (u i) d < Real.exp (c' i) := eventually_all.2 fun i =>
    ((Real.continuous_exp.comp (continuous_apply i)).continuousAt).eventually (eventually_gt_nhds (h i))
  have h2 : ∀ᶠ c' in 𝓝 c, ∀ i, 0 < edgeLen α u (cutC u c d) i → 0 < edgeLen α u (cutC u c' d) i := eventually_all.2 fun i => by
    by_cases hi : 0 < edgeLen α u (cutC u c d) i
    · exact (hcut.eventually (eventually_edgeLen_pos H.inj H.ang (fun c' => (H.congr c').bdd) hi)).mono fun _ a _ => a
    · exact Eventually.of_forall fun _ a => absurd a hi
  have h3 : ∀ᶠ c' in 𝓝 c, ∀ i, supp (wulff u (cutC u c d)) (u i) < Real.exp (cutC u c d i) →
      supp (wulff u (cutC u c' d)) (u i) < Real.exp (cutC u c' d i) := eventually_all.2 fun i => by
    by_cases hi : supp (wulff u (cutC u c d)) (u i) < Real.exp (cutC u c d i)
    · have a : ContinuousAt (fun c' : ι → ℝ => Real.exp (c' i)) (cutC u c d) := (Real.continuous_exp.comp (continuous_apply i)).continuousAt
      exact (hcut.eventually ((G.continuousAt_supp (u i)).eventually_lt a hi)).mono fun _ a _ => a
    · exact Eventually.of_forall fun _ a => absurd a hi
  filter_upwards [h1, h2, h3, hP.eventually] with c' h1 h2 h3 hP' i
  have H' := H.congr c'
  have G' := H.congr (cutC u c' d)
  by_cases hi : edgeLen α u (cutC u c' d) i = 0
  · left
    have : edgeLen α u (cutC u c d) i = 0 := by
      by_contra hne
      exact (h2 i (lt_of_le_of_ne (edgeLen_nonneg i) (Ne.symm hne))).ne' hi
    rw [hi, this, sub_zero]
  · right
    have a1 := G'.supp_eq (lt_of_le_of_ne (edgeLen_nonneg i) (Ne.symm hi))
    have a2 : supp (wulff u (cutC u c d)) (u i) = Real.exp (cutC u c d i) := by
      by_contra hne
      exact (h3 i (lt_of_le_of_ne (G.supp_le i) hne)).ne a1
    have b1 : supp (wulff u c) (u i) = Real.exp (c i) := by rw [← hP.isBody.exp_logSupp, hP.logSupp_eq]
    have b2 : supp (wulff u c') (u i) = Real.exp (c' i) := by rw [← hP'.isBody.exp_logSupp, hP'.logSupp_eq]
    rw [wid_sub, wid_sub, wid_sub, H.wid_ang, H'.wid_ang, G.wid_ang, G'.wid_ang, a1, a2, b1, b2, exp_cutC (h0 i), exp_cutC (h1 i).le]
    ring

/-- The change of the support numbers of the intersections. -/
lemma IsNet.abs_wid_le (H : IsNet α u c) (h : ∀ i, proj (u i) d ≤ Real.exp (c i)) (h' : ∀ i, proj (u i) d ≤ Real.exp (c' i))
    (hη : 0 ≤ η) (hη1 : 8 * η ≤ 1) (hc : ∀ i, |c' i - c i| ≤ η) (hs : supp (wulff u c) θ ≤ 1) :
    |wid α (edgeLen α u (cutC u c' d) - edgeLen α u (cutC u c d)) θ| ≤ 16 * η := by
  have G := H.congr (cutC u c d)
  have G' := H.congr (cutC u c' d)
  have a := G.supp_le_mul (c' := cutC u c' d) (s := 4 * η)
    (fun i => cutC_le (h i) (h' i) hη (by linarith [(abs_le.1 (hc i)).2]) (by linarith)) θ
  have b := G'.supp_le_mul (c' := cutC u c d) (s := 4 * η)
    (fun i => cutC_le (h' i) (h i) hη (by linarith [(abs_le.1 (hc i)).1]) (by linarith)) θ
  have e := Real.abs_exp_sub_one_le (x := 4 * η) (by rw [abs_of_nonneg (by linarith)]; linarith)
  rw [abs_of_nonneg (show 0 ≤ 4 * η by linarith)] at e
  have e1 := (abs_le.1 e).2
  have s0 := G.isBody.supp_pos (θ : Dir)
  have s0' := G'.isBody.supp_pos (θ : Dir)
  have s1 : supp (wulff u (cutC u c d)) θ ≤ 1 := by
    refine (supp_mono G.isBody H.isBody (wulff_mono fun i => ?_) θ).trans hs
    rw [← Real.exp_le_exp, exp_cutC (h i)]; linarith [proj_nonneg (u i) d]
  have s2 : supp (wulff u (cutC u c' d)) θ ≤ 2 := a.trans (by nlinarith [Real.exp_pos (4 * η)])
  rw [wid_sub, G.wid_eq, G'.wid_eq, abs_le]
  constructor <;> nlinarith

end InverseConstants
