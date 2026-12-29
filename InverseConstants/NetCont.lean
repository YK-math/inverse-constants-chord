/-
Copyright (c) 2026 YK-math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: YK-math
-/
module

public import InverseConstants.RaySlice

/-!
# The derivative of the area for redundant constraints

The lengths of the edges are continuous in the constraints also where some constraints are redundant. Hence the area is differentiable
there, and so is the area of the intersection with a translate for almost every translation.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal Pointwise

namespace InverseConstants

variable {ι : Type} [Fintype ι] {u : ι → Dir} {α c z v : ι → ℝ} {i j : ι} {d : Plane}

omit [Fintype ι] in
lemma IsNet.sin_ne_zero (H : IsNet α u c) (h : j ≠ i) : Real.sin (α j - α i) ≠ 0 := fun h0 => by
  refine h (H.inj ?_)
  rw [← H.ang, ← H.ang]
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 h0
  rw [show α j = n * Real.pi + α i by linarith, QuotientAddGroup.mk_add]
  have : ((n * Real.pi : ℝ) : Dir) = 0 := (QuotientAddGroup.eq_zero_iff _).2 ⟨n, by simp⟩
  rw [this, zero_add]

/-- **The lengths of the edges are continuous.** -/
lemma IsNet.continuousAt_edgeLen (H : IsNet α u c) (i : ι) : ContinuousAt (fun c' => edgeLen α u c' i) c := by
  have mE : ∀ c', MeasurableSet (edgeSet α u c' i) := fun c' => by
    have : edgeSet α u c' i = ⋂ j, {X | |Real.exp (c' i) * Real.cos (α j - α i) + X * Real.sin (α j - α i)| ≤ Real.exp (c' j)} := by
      ext X; simp only [mem_iInter]
      exact forall_congr' fun j => by rw [mem_ofPred_eq, ← proj_pt H.ang]
    rw [this]
    exact MeasurableSet.iInter fun j => measurableSet_le (by fun_prop) (by fun_prop)
  obtain ⟨R, hR⟩ := (H.congr fun i => c i + 1).bdd.exists_norm_le
  have near : ∀ᶠ c' in 𝓝 c, ∀ j, c' j ≤ c j + 1 := eventually_all.2 fun j =>
    ((continuous_apply j).tendsto c).eventually (eventually_le_nhds (by linarith))
  refine (ENNReal.tendsto_toReal (volume_edgeSet_ne_top H.bdd i)).comp ?_
  refine tendsto_measure_of_ae_tendsto_indicator (𝓝 c) (mE c) mE (B := Icc (-R) R) measurableSet_Icc measure_Icc_lt_top.ne ?_ ?_
  · filter_upwards [near] with c' h X hX
    have h1 : pt α i c' X ∈ wulff u fun i => c i + 1 := fun j => (hX j).trans (Real.exp_le_exp.2 (h j))
    have h2 := (abs_real_inner_le_norm (along (α i)) (pt α i c' X)).trans (by rw [norm_along, one_mul])
    have h2 := h2.trans (hR _ h1)
    have h3 : inner ℝ (along (α i)) (pt α i c' X) = X := by
      simp [pt, linePt, along, unitVec, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, inner, Fin.sum_univ_two]
      linear_combination X * Real.sin_sq_add_cos_sq (α i)
    rw [h3] at h2
    exact abs_le.1 h2
  · have hn : ∀ j, j ≠ i → ∀ᵐ X : ℝ, |Real.exp (c i) * Real.cos (α j - α i) + X * Real.sin (α j - α i)| ≠ Real.exp (c j) := fun j hj => by
      have hs := H.sin_ne_zero hj
      have hf : ({(Real.exp (c j) - Real.exp (c i) * Real.cos (α j - α i)) / Real.sin (α j - α i),
        (-Real.exp (c j) - Real.exp (c i) * Real.cos (α j - α i)) / Real.sin (α j - α i)} : Set ℝ).Finite := Set.toFinite _
      filter_upwards [compl_mem_ae_iff.2 (hf.measure_zero volume)] with X hX h
      refine hX ?_
      rcases (abs_eq (Real.exp_pos _).le).1 h with h | h
      · left; rw [eq_div_iff hs]; linarith
      · right; rw [mem_singleton_iff, eq_div_iff hs]; linarith
    have hn' : ∀ᵐ X : ℝ, ∀ j, j ≠ i → |Real.exp (c i) * Real.cos (α j - α i) + X * Real.sin (α j - α i)| ≠ Real.exp (c j) := by
      rw [ae_all_iff]; intro j
      by_cases hj : j = i
      · exact ae_of_all _ fun _ h => absurd hj h
      · filter_upwards [hn j hj] with X hX _ using hX
    filter_upwards [hn'] with X hX
    have : ∀ᶠ c' in 𝓝 c, ∀ j, (proj (u j) (pt α i c' X) ≤ Real.exp (c' j) ↔ proj (u j) (pt α i c X) ≤ Real.exp (c j)) := by
      refine eventually_all.2 fun j => ?_
      by_cases hj : j = i
      · subst hj
        exact Eventually.of_forall fun c' => by rw [proj_pt_self H.ang, proj_pt_self H.ang]; simp
      have c1 : ContinuousAt (fun c' : ι → ℝ => proj (u j) (pt α i c' X)) c := by
        simp only [proj_pt H.ang]; exact Continuous.continuousAt (by fun_prop)
      have c2 : ContinuousAt (fun c' : ι → ℝ => Real.exp (c' j)) c := Continuous.continuousAt (by fun_prop)
      have h0 := hX j hj
      rw [← proj_pt H.ang] at h0
      rcases h0.lt_or_gt with h | h
      · filter_upwards [c1.eventually_lt c2 h] with c' h' using iff_of_true h'.le h.le
      · filter_upwards [c2.eventually_lt c1 h] with c' h' using iff_of_false (not_le.2 h') (not_le.2 h)
    filter_upwards [this] with c' h
    exact forall_congr' h

/-- **The derivative of the area.** -/
lemma IsNet.hasDerivAt_volume (H : IsNet α u c) {γ : ℝ → ι → ℝ} {a : ℝ} (h0 : γ a = c) (hγ : ContinuousAt γ a)
    (hv : ∀ i, HasDerivAt (fun t => Real.exp (γ t i)) (v i) a) :
    HasDerivAt (fun t => (volume (wulff u (γ t))).toReal) (2 * ∑ i, edgeLen α u c i * v i) a := by
  have V0 := H.isBody.volume_pos'
  set V : ℝ → ℝ := fun t => (volume (wulff u (γ t))).toReal with hV
  set D := ∑ i, edgeLen α u c i * v i with hD
  have hL : ∀ i, Tendsto (fun t => edgeLen α u (γ t) i) (𝓝[≠] a) (𝓝 (edgeLen α u c i)) := fun i => by
    have := H.continuousAt_edgeLen i
    rw [← h0] at this ⊢
    exact (Tendsto.comp this hγ).mono_left nhdsWithin_le_nhds
  have hE : ∀ i, Tendsto (fun t => Real.exp (γ t i)) (𝓝[≠] a) (𝓝 (Real.exp (c i))) := fun i => by
    rw [← h0]; exact (hv i).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hS : ∀ i, Tendsto (fun t => (t - a)⁻¹ * (Real.exp (γ t i) - Real.exp (c i))) (𝓝[≠] a) (𝓝 (v i)) := fun i => by
    have := (hasDerivAt_iff_tendsto_slope.1 (hv i))
    simpa only [slope_fun_def_field, div_eq_inv_mul, h0] using this
  have hVt : Tendsto V (𝓝[≠] a) (𝓝 (volume (wulff u c)).toReal) := by
    rw [H.volume_eq_sum]
    refine (tendsto_finsetSum _ fun i _ => (hL i).mul (hE i)).congr fun t => ?_
    exact ((H.congr (γ t)).volume_eq_sum).symm
  set s0 := √(volume (wulff u c)).toReal with hs0
  have s0p : 0 < s0 := Real.sqrt_pos.2 V0
  have hs : Tendsto (fun t => √(V t)) (𝓝[≠] a) (𝓝 s0) := hVt.sqrt
  set A : ℝ → ℝ := fun t => ∑ i, edgeLen α u c i * ((t - a)⁻¹ * (Real.exp (γ t i) - Real.exp (c i))) with hA
  set B : ℝ → ℝ := fun t => ∑ i, edgeLen α u (γ t) i * ((t - a)⁻¹ * (Real.exp (γ t i) - Real.exp (c i))) with hB
  have tA : Tendsto A (𝓝[≠] a) (𝓝 D) := tendsto_finsetSum _ fun i _ => (hS i).const_mul _
  have tB : Tendsto B (𝓝[≠] a) (𝓝 D) := tendsto_finsetSum _ fun i _ => (hL i).mul (hS i)
  have t1 : Tendsto (fun t => |A t * (√(V t) / s0 + 1) - 2 * D| + |B t * (s0 / √(V t) + 1) - 2 * D|) (𝓝[≠] a) (𝓝 0) := by
    have q1 := (tA.mul ((hs.div_const s0).add_const 1)).sub_const (2 * D)
    have q2 := (tB.mul ((tendsto_const_nhds (x := s0).div hs s0p.ne').add_const 1)).sub_const (2 * D)
    rw [div_self s0p.ne', show D * (1 + 1) - 2 * D = 0 by ring] at q1 q2
    have := q1.abs.add q2.abs
    simpa using this
  rw [hasDerivAt_iff_tendsto_slope, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun t => ?_) t1
  have H' := H.congr (γ t)
  have Vt := H'.isBody.volume_pos'
  have st : 0 < √(V t) := Real.sqrt_pos.2 Vt
  have a1 := H.sqrt_le_sum (γ t)
  have a2 := H'.sqrt_le_sum c
  rw [Real.sqrt_mul V0.le] at a1
  rw [Real.sqrt_mul Vt.le] at a2
  change s0 * √(V t) ≤ _ at a1
  change √(V t) * s0 ≤ _ at a2
  have e0 : s0 * s0 = (volume (wulff u c)).toReal := Real.mul_self_sqrt V0.le
  have et : √(V t) * √(V t) = V t := Real.mul_self_sqrt Vt.le
  have b1 : s0 * (√(V t) - s0) ≤ ∑ i, edgeLen α u c i * (Real.exp (γ t i) - Real.exp (c i)) := by
    simp only [mul_sub, Finset.sum_sub_distrib]; rw [e0, H.volume_eq_sum]; linarith
  have b2 : ∑ i, edgeLen α u (γ t) i * (Real.exp (γ t i) - Real.exp (c i)) ≤ √(V t) * (√(V t) - s0) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    have := H'.volume_eq_sum
    change V t = _ at this
    rw [et]; linarith [this]
  have eA : A t = (t - a)⁻¹ * ∑ i, edgeLen α u c i * (Real.exp (γ t i) - Real.exp (c i)) := by
    rw [hA, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  have eB : B t = (t - a)⁻¹ * ∑ i, edgeLen α u (γ t) i * (Real.exp (γ t i) - Real.exp (c i)) := by
    rw [hB, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  set a' := ∑ i, edgeLen α u c i * (Real.exp (γ t i) - Real.exp (c i))
  set b' := ∑ i, edgeLen α u (γ t) i * (Real.exp (γ t i) - Real.exp (c i))
  set s := √(V t)
  have eV : slope V a t = (t - a)⁻¹ * ((s - s0) * (s + s0)) := by
    rw [slope_def_field, div_eq_inv_mul]; congr 1
    have : V a = s0 * s0 := by rw [e0, hV]; simp only [h0]
    rw [this, ← et]; ring
  rw [eV, eA, eB, Real.norm_eq_abs]
  have c1 : (s - s0) * (s + s0) ≤ a' * (s / s0 + 1) := by
    have : (s - s0) * (s + s0) = s0 * (s - s0) * (s / s0 + 1) := by field_simp
    rw [this]; gcongr
  have c2 : b' * (s0 / s + 1) ≤ (s - s0) * (s + s0) := by
    have : (s - s0) * (s + s0) = s * (s - s0) * (s0 / s + 1) := by field_simp; ring
    rw [this]; gcongr
  have key : ∀ {τ x lo hi e : ℝ}, lo ≤ x → x ≤ hi → |τ * x - e| ≤ |τ * hi - e| + |τ * lo - e| := fun {τ x lo hi e} h1 h2 => by
    rcases le_total 0 τ with h | h
    · refine abs_le.2 ⟨?_, ?_⟩
      · have := mul_le_mul_of_nonneg_left h1 h
        linarith [neg_abs_le (τ * lo - e), abs_nonneg (τ * hi - e)]
      · have := mul_le_mul_of_nonneg_left h2 h
        linarith [le_abs_self (τ * hi - e), abs_nonneg (τ * lo - e)]
    · refine abs_le.2 ⟨?_, ?_⟩
      · have := mul_le_mul_of_nonpos_left h2 h
        linarith [neg_abs_le (τ * hi - e), abs_nonneg (τ * lo - e)]
      · have := mul_le_mul_of_nonpos_left h1 h
        linarith [le_abs_self (τ * lo - e), abs_nonneg (τ * hi - e)]
  have := key (τ := (t - a)⁻¹) (e := 2 * D) c2 c1
  rw [mul_assoc, mul_assoc]; exact this

end InverseConstants
