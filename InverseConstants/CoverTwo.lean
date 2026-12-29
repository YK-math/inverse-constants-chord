/-
Copyright (c) 2026 YK-math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: YK-math
-/
module


public import InverseConstants.SeenDir

/-!
# Two directions that cover all contact points when the vertical edges are long
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal Pointwise

namespace InverseConstants

variable {ι : Type} [Fintype ι] {u : ι → Dir} {α c z : ι → ℝ} {k a r g x lam E₁ : ℝ} {K : Set Plane} {X : Plane}

lemma inner_unitVec_zero (x : Plane) : inner ℝ (unitVec 0) x = x 0 := by simp [unitVec, PiLp.inner_apply]

lemma inner_unitVec_half (x : Plane) : inner ℝ (unitVec (Real.pi / 2)) x = x 1 := by simp [unitVec, PiLp.inner_apply]

/-- The end points of the nearly vertical boundary part. -/
lemma IsNet.exists_vertical (H : IsNet α u c) (W : Finset ι) (ha0 : 0 ≤ a) (ha : a ≤ 1 / 2) (hW : ∀ i ∈ W, |Real.sin (α i)| ≤ a) :
    ∃ U ∈ wulff u c, ∃ V ∈ wulff u c, (∀ Y ∈ wulff u c, Y 0 - a * ∑ i ∈ W, edgeLen α u c i ≤ U 0) ∧
      (∀ Y ∈ wulff u c, Y 0 - a * ∑ i ∈ W, edgeLen α u c i ≤ V 0) ∧ (∑ i ∈ W, edgeLen α u c i) / 2 ≤ U 1 - V 1 := by
  classical
  set τ : ℝ → ι → ℝ := fun σ i => if i ∈ W then σ * sg (Real.cos (α i)) else -sg (Real.sin (α i)) with hτ
  have key : ∀ σ : ℝ, |σ| = 1 → zpt α (edgeLen α u c) (τ σ) ∈ wulff u c ∧
      ∀ Y ∈ wulff u c, Y 0 - a * ∑ i ∈ W, edgeLen α u c i ≤ zpt α (edgeLen α u c) (τ σ) 0 := by
    intro σ hσ
    have t1 : ∀ i, |τ σ i| = 1 := fun i => by
      simp only [hτ]; split_ifs
      · rw [abs_mul, abs_sg, hσ, one_mul]
      · rw [abs_neg, abs_sg]
    refine ⟨H.zpt_mem fun i => (t1 i).le, fun Y hY => ?_⟩
    have h1 : Y 0 ≤ wid α (edgeLen α u c) 0 := by
      rw [H.wid_eq]
      have := H.isBody.proj_le_supp hY ((0 : ℝ) : Dir)
      rw [proj_coe_eq, inner_unitVec_zero] at this
      exact (le_abs_self _).trans this
    rw [← inner_unitVec_zero (zpt _ _ _), inner_zpt]
    refine (sub_le_sub_right h1 _).trans ?_
    have eS : ∑ i ∈ W, a * edgeLen α u c i = ∑ i, if i ∈ W then a * edgeLen α u c i else 0 := by
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    rw [wid, sub_le_iff_le_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, eS, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have l0 : 0 ≤ edgeLen α u c i := edgeLen_nonneg i
    simp only [sub_zero]
    by_cases hi : i ∈ W
    · have h2 := hW i hi
      have h3 : -(a) ≤ -τ σ i * Real.sin (α i) := by
        have := abs_le.1 (show |-τ σ i * Real.sin (α i)| ≤ a by rw [abs_mul, abs_neg, t1, one_mul]; exact h2)
        exact this.1
      simp only [hi, ite_true]
      nlinarith [mul_le_mul_of_nonneg_left h2 l0, mul_le_mul_of_nonneg_left h3 l0]
    · have : -τ σ i * Real.sin (α i) = |Real.sin (α i)| := by simp only [hτ, hi, ite_false, neg_neg]; exact sg_mul_self _
      simp only [hi, ite_false, this, add_zero, le_refl]
  obtain ⟨m1, k1⟩ := key 1 (by norm_num)
  obtain ⟨m2, k2⟩ := key (-1) (by norm_num)
  refine ⟨_, m1, _, m2, k1, k2, ?_⟩
  rw [← inner_unitVec_half (zpt _ _ _), ← inner_unitVec_half (zpt _ _ (τ (-1))), inner_zpt, inner_zpt, ← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum,
    Finset.sum_div]
  refine (Finset.sum_le_sum (g := fun i => 2⁻¹ * (edgeLen α u c i * (-τ 1 i * Real.sin (α i - Real.pi / 2)) -
    edgeLen α u c i * (-τ (-1) i * Real.sin (α i - Real.pi / 2)))) fun i hi => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ W) fun i _ hi => ?_)
  · have l0 : 0 ≤ edgeLen α u c i := edgeLen_nonneg i
    have h2 := abs_le.1 (hW i hi)
    have h3 : (1 : ℝ) / 2 ≤ |Real.cos (α i)| := by
      by_contra hn; push Not at hn
      have := pow_lt_pow_left₀ hn (abs_nonneg _) two_ne_zero
      rw [sq_abs] at this
      nlinarith [Real.sin_sq_add_cos_sq (α i)]
    have h4 := sg_mul_self (Real.cos (α i))
    simp only [hτ, hi, ite_true, Real.sin_sub_pi_div_two]
    have : 2⁻¹ * (edgeLen α u c i * (-(1 * sg (Real.cos (α i))) * -Real.cos (α i)) - edgeLen α u c i * (-(-1 * sg (Real.cos (α i))) * -Real.cos (α i))) =
        edgeLen α u c i * (sg (Real.cos (α i)) * Real.cos (α i)) := by ring
    rw [this, h4]
    nlinarith
  · simp only [hτ, hi, ite_false, sub_self, mul_zero, le_refl]

/-- Every point is moved into the interior along one of two directions. -/
lemma exists_two_dir_pos (hK : IsBody K) (hk : 0 < k) (hk1 : k ≤ 1) (ball : Metric.closedBall 0 k ⊆ K) (le : ∀ x ∈ K, ‖x‖ ≤ 1) {U V : Plane} (hU : U ∈ K)
    (hV : V ∈ K) (hUa : ∀ Y ∈ K, Y 0 - a ≤ U 0) (hVa : ∀ Y ∈ K, Y 0 - a ≤ V 0) (hg : 2 * g ≤ U 1 - V 1) (g0 : 0 < g) (hr : 0 < r) (hrk : 2 * r ≤ k)
    (har : 2 * a ≤ r * g) (hX : X ∈ K) (hX0 : 0 ≤ X 0) :
    ∃ σ T : ℝ, (σ = 1 ∨ σ = -1) ∧ Metric.closedBall (X + T • rayP (σ * r)) (r * g * k / 16) ⊆ K := by
  have co : ∀ (Y : Plane), Y ∈ K → |Y 0| ≤ 1 ∧ |Y 1| ≤ 1 := fun Y hY => by
    have h := le Y hY
    have h0 := PiLp.norm_apply_le Y 0
    have h1 := PiLp.norm_apply_le Y 1
    rw [Real.norm_eq_abs] at h0 h1
    exact ⟨h0.trans h, h1.trans h⟩
  obtain ⟨q, hq, s, hs, hqa, hgap⟩ : ∃ q ∈ K, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ X 0 - a ≤ q 0 ∧ g ≤ s * (q 1 - X 1) := by
    rcases le_total (X 1) ((U 1 + V 1) / 2) with h | h
    · exact ⟨U, hU, 1, Or.inl rfl, hUa X hX, by linarith⟩
    · exact ⟨V, hV, -1, Or.inr rfl, hVa X hX, by linarith⟩
  have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  set g0' := q 0 - X 0 + s * r * (q 1 - X 1) with hg0
  set g1 := k / 2 + X 0 + s * r * X 1 with hg1
  obtain ⟨X0, X1⟩ := co X hX
  obtain ⟨q0, q1⟩ := co q hq
  have sX : |s * r * X 1| ≤ r := by
    rw [abs_mul, abs_mul, abs_of_pos hr, show |s| = 1 by rcases hs with rfl | rfl <;> norm_num, one_mul]
    exact mul_le_of_le_one_right hr.le X1
  have sq : |s * r * q 1| ≤ r := by
    rw [abs_mul, abs_mul, abs_of_pos hr, show |s| = 1 by rcases hs with rfl | rfl <;> norm_num, one_mul]
    exact mul_le_of_le_one_right hr.le q1
  have e0 : r * g / 2 ≤ g0' := by
    have := mul_le_mul_of_nonneg_left hgap hr.le
    rw [hg0]; nlinarith
  have e1 : 0 ≤ g1 := by rw [hg1]; have := (abs_le.1 sX).1; linarith
  have rg : 0 < r * g := mul_pos hr g0
  have es : g0' + g1 = q 0 + k / 2 + s * r * q 1 := by rw [hg0, hg1]; ring
  have e2 : g0' + g1 ≤ 4 := by rw [es]; have := (abs_le.1 sq).2; have := (abs_le.1 q0).2; linarith
  have e3 : 0 < g0' + g1 := by linarith
  set μ := g0' / (g0' + g1) with hμ
  have μ0 : r * g / 8 ≤ μ := by
    rw [hμ, le_div_iff₀ e3]
    nlinarith
  have μ1 : μ ≤ 1 := (div_le_one e3).2 (by linarith)
  have μp : 0 < μ := by linarith
  have eμ : (1 - μ) * g0' = μ * g1 := by rw [hμ]; field_simp; ring
  refine ⟨-s, (1 - μ) * (q 1 - X 1) - μ * X 1, by rcases hs with rfl | rfl <;> simp, fun p hp => ?_⟩
  have eW : X + ((1 - μ) * (q 1 - X 1) - μ * X 1) • rayP (-s * r) = (1 - μ) • q + μ • (!₂[-(k / 2), 0] : Plane) := by
    ext i; fin_cases i
    · simp only [rayP, hg0, hg1] at eμ ⊢
      simp
      linarith
    · simp [rayP]; ring
  rw [eW, mem_closedBall_iff_norm] at hp
  have p2 : (!₂[-(k / 2), 0] : Plane) + μ⁻¹ • (p - ((1 - μ) • q + μ • (!₂[-(k / 2), 0] : Plane))) ∈ K := ball (by
    rw [mem_closedBall_zero_iff]
    refine (norm_add_le _ _).trans ?_
    have n1 : ‖(!₂[-(k / 2), 0] : Plane)‖ = k / 2 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [Real.sqrt_sq_eq_abs, abs_of_pos hk]; try positivity
    rw [n1, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 μp)]
    have : μ⁻¹ * ‖p - ((1 - μ) • q + μ • (!₂[-(k / 2), 0] : Plane))‖ ≤ k / 2 := by
      rw [inv_mul_le_iff₀ μp]; nlinarith
    linarith)
  have := hK.convex hq p2 (sub_nonneg.2 μ1) μp.le (by ring)
  convert this using 1
  rw [smul_add, smul_smul, mul_inv_cancel₀ μp.ne', one_smul]; abel

lemma exists_two_dir (hK : IsBody K) (hk : 0 < k) (hk1 : k ≤ 1) (ball : Metric.closedBall 0 k ⊆ K) (le : ∀ x ∈ K, ‖x‖ ≤ 1) {U V : Plane} (hU : U ∈ K)
    (hV : V ∈ K) (hUa : ∀ Y ∈ K, Y 0 - a ≤ U 0) (hVa : ∀ Y ∈ K, Y 0 - a ≤ V 0) (hg : 2 * g ≤ U 1 - V 1) (g0 : 0 < g) (hr : 0 < r) (hrk : 2 * r ≤ k)
    (har : 2 * a ≤ r * g) (hX : X ∈ K) :
    ∃ σ T : ℝ, (σ = 1 ∨ σ = -1) ∧ Metric.closedBall (X + T • rayP (σ * r)) (r * g * k / 16) ⊆ K := by
  rcases le_total 0 (X 0) with h | h
  · exact exists_two_dir_pos hK hk hk1 ball le hU hV hUa hVa hg g0 hr hrk har hX h
  · obtain ⟨σ, T, hσ, hb⟩ := exists_two_dir_pos (X := -X) hK hk hk1 ball le hU hV hUa hVa hg g0 hr hrk har (hK.symm X hX) (by simpa using h)
    refine ⟨σ, -T, hσ, fun p hp => ?_⟩
    have : -p ∈ K := hb (by
      rw [mem_closedBall_iff_norm] at hp ⊢
      rw [← norm_neg]; convert hp using 2; module)
    simpa using hK.symm _ this

lemma norm_rayP_le_two (hr : |r| ≤ 1) : ‖rayP r‖ ≤ 2 := (norm_rayP_le r).trans (by linarith)

/-- A short translation in one of the two directions keeps the point inside. -/
lemma exists_two_step (hK : Convex ℝ K) {ρ σ T : ℝ} (hσ : σ = 1 ∨ σ = -1) (hr : |r| ≤ 1) (hx : 0 < x) (hxρ : 4 * x ≤ ρ)
    (hb : Metric.closedBall (X + T • rayP (σ * r)) (ρ / 2) ⊆ K) (hX : X ∈ K) :
    ∃ s : ℝ, s = (if 0 ≤ T then -1 else 1) ∧ X - s • (x • rayP (σ * r)) ∈ K := by
  have hr' : |σ * r| ≤ 1 := by rcases hσ with rfl | rfl <;> simpa using hr
  set s : ℝ := if 0 ≤ T then -1 else 1 with hs
  have hT : T = -s * |T| := by
    rw [hs]; split_ifs with h
    · rw [abs_of_nonneg h]; ring
    · rw [abs_of_neg (not_le.1 h)]; ring
  have hs1 : |s| = 1 := by rw [hs]; split_ifs <;> norm_num
  refine ⟨s, rfl, ?_⟩
  rw [smul_comm]
  refine sub_smul_mem hK (ρ := |T| + x) (by positivity) hx.le (by linarith [abs_nonneg T]) hX (hb ?_)
  rw [mem_closedBall_iff_norm]
  have e : X - (|T| + x) • s • rayP (σ * r) - (X + T • rayP (σ * r)) = (-(x * s)) • rayP (σ * r) := by
    nth_rw 2 [hT]; module
  rw [e, norm_smul, Real.norm_eq_abs, abs_neg, abs_mul, hs1, mul_one, abs_of_pos hx]
  have := mul_le_mul_of_nonneg_left (norm_rayP_le_two hr') hx.le
  linarith

/-- The two translations. -/
noncomputable def twoDir (x r : ℝ) (j : Fin 2) : Plane := x • rayP (if j = 0 then r else -1 * r)

variable [DecidableEq ι]

lemma NetData.eventually_cover_two (D : NetData α u c z k) (W : Finset ι) (ha0 : 0 ≤ a) (ha : a ≤ 1 / 2) (hW : ∀ i ∈ W, |Real.sin (α i)| ≤ a)
    (hl : lam ≤ ∑ i ∈ W, edgeLen α u c i) (lam0 : 0 < lam) (hr : 0 < r) (hrk : 2 * r ≤ k) (har : 32 * a ≤ r * lam) (hx : 0 < x) (hxs : 256 * x ≤ r * lam * k)
    (hxk : 8 * x ≤ k) : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∀ᵐ θ : ℝ, ∃ j : Fin 2, wid1 α (dlen α u c z t - dcut α u c z (twoDir x r j) t) θ = 0 := by
  have hk := D.k_pos
  have hk1 := D.k_le
  have H := D.net
  have hB := D.poly.isBody
  obtain ⟨U, hU, V, hV, hUa, hVa, hg⟩ := H.exists_vertical W ha0 ha hW
  have hS : ∑ i ∈ W, edgeLen α u c i ≤ 4 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ W) fun i _ _ => edgeLen_nonneg i).trans (D.sum_len_le.trans Real.pi_le_four)
  have a4 : a * ∑ i ∈ W, edgeLen α u c i ≤ 4 * a := by nlinarith
  set ρ := r * (lam / 4) * k / 16 with hρ
  have ρ0 : 0 < ρ := by positivity
  have hxρ : 4 * x ≤ ρ := by rw [hρ]; linarith
  have ev1 : ∀ᶠ t in 𝓝 (0 : ℝ), ∑ i, |edgeLen α u c i - edgeLen α u (lineC c z t) i| < ρ / 8 := by
    have h1 : Tendsto (fun t : ℝ => lineC c z t) (𝓝 0) (𝓝 c) := by
      have h : Continuous fun t : ℝ => lineC c z t := by unfold lineC; fun_prop
      have := h.tendsto 0
      rwa [show lineC c z 0 = c by funext i; simp] at this
    have h2 : Tendsto (fun t : ℝ => ∑ i, |edgeLen α u c i - edgeLen α u (lineC c z t) i|) (𝓝 0) (𝓝 (∑ i, |edgeLen α u c i - edgeLen α u c i|)) :=
      tendsto_finsetSum _ fun i _ => (((D.poly.continuousAt_edgeLen D.ang i).tendsto.comp h1).const_sub _).abs
    simp only [sub_self, abs_zero, Finset.sum_const_zero] at h2
    exact h2.eventually (eventually_lt_nhds (by positivity))
  have ev2 : ∀ᶠ t in 𝓝 (0 : ℝ), 16 * |t| ≤ 1 := by
    have : Continuous fun t : ℝ => 16 * |t| := by fun_prop
    exact this.continuousAt.eventually (eventually_le_nhds (by simp))
  have ev3 : ∀ᶠ t in 𝓝 (0 : ℝ), 16 * |t| ≤ ρ := by
    have : Continuous fun t : ℝ => 16 * |t| := by fun_prop
    exact this.continuousAt.eventually (eventually_le_nhds (by simpa using ρ0))
  filter_upwards [ev1.filter_mono nhdsWithin_le_nhds, ev2.filter_mono nhdsWithin_le_nhds, ev3.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t h1 h2 h2' (h3 : t ≠ 0)
  have hsin : ∀ᵐ θ : ℝ, ∀ i, Real.sin (α i - θ) ≠ 0 := ae_all_iff.2 fun i => ae_sin_ne (α i)
  filter_upwards [hsin] with θ hθ
  have H' := H.congr (lineC c z t)
  set X := ctc α (edgeLen α u c) θ with hX
  set X' := ctc α (edgeLen α u (lineC c z t)) θ with hX'
  have mX : X ∈ wulff u c := H.ctc_mem θ
  have mX' : X' ∈ wulff u (lineC c z t) := H'.ctc_mem θ
  have iX : inner ℝ (unitVec θ) X = supp (wulff u c) θ := by rw [inner_ctc_self, H.wid_eq]
  have iX' : inner ℝ (unitVec θ) X' = supp (wulff u (lineC c z t)) θ := by rw [inner_ctc_self, H'.wid_eq]
  have dX : ‖X' - X‖ ≤ ρ / 8 := by rw [norm_sub_rev]; exact (norm_ctc_sub θ).trans h1.le
  obtain ⟨σ, T, hσ, hb⟩ := exists_two_dir (g := lam / 4) (a := 4 * a) hB hk hk1 D.ball D.le hU hV (fun Y hY => by linarith [hUa Y hY])
    (fun Y hY => by linarith [hVa Y hY]) (by linarith) (by positivity) hr hrk (by linarith) mX
  rw [← hρ] at hb
  have hr1 : |r| ≤ 1 := by rw [abs_of_pos hr]; linarith
  -- the smaller disk lies in the moved polygon
  have hb' : Metric.closedBall (X' + T • rayP (σ * r)) (ρ / 2) ⊆ wulff u (lineC c z t) := by
    intro p hp i
    rw [mem_closedBall_iff_norm] at hp
    set b := X + T • rayP (σ * r) with hbdef
    have h4 : ‖p - b‖ ≤ 5 * ρ / 8 := by
      have : p - b = (p - (X' + T • rayP (σ * r))) + (X' - X) := by rw [hbdef]; abel
      rw [this]; exact (norm_add_le _ _).trans (by linarith)
    -- push the point outwards
    have h5 : ∀ σ' : ℝ, |σ'| = 1 → p + (σ' * (3 * ρ / 8)) • unitVec (α i) ∈ wulff u c := fun σ' h => hb (by
      rw [mem_closedBall_iff_norm, add_sub_right_comm]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_unitVec, mul_one, Real.norm_eq_abs, abs_mul, h, one_mul, abs_of_pos (by positivity)]
      linarith)
    have h6 : proj (u i) p + 3 * ρ / 8 ≤ Real.exp (c i) := by
      have A := h5 1 (by norm_num) i
      have B := h5 (-1) (by norm_num) i
      rw [← D.ang, proj_coe_eq, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_unitVec] at A B
      rw [← D.ang, proj_coe_eq]
      rcases abs_cases (inner ℝ (unitVec (α i)) p) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e]
      · have := (le_abs_self _).trans A; linarith
      · have := (neg_le_abs _).trans B; linarith
    have h7 : Real.exp (c i) - 2 * |t| ≤ Real.exp (lineC c z t i) := by
      rw [lineC, Real.exp_add]
      have e1 := Real.add_one_le_exp (t * z i)
      have e2 : |t * z i| ≤ |t| * 2 := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (D.vel i) (abs_nonneg _)
      have e3 := neg_abs_le (t * z i)
      have e4 := D.exp_le i
      have e5 := Real.exp_pos (c i)
      nlinarith [abs_nonneg t]
    linarith
  obtain ⟨s, hs, c1⟩ := exists_two_step hB.convex hσ hr1 hx hxρ ((Metric.closedBall_subset_closedBall (by linarith)).trans hb) mX
  obtain ⟨s', hs', c2⟩ := exists_two_step H'.isBody.convex hσ hr1 hx hxρ hb' mX'
  rw [hs', ← hs] at c2
  have hsσ : s = 1 ∨ s = -1 := by rw [hs]; split_ifs <;> simp
  obtain ⟨j, hj⟩ : ∃ j : Fin 2, twoDir x r j = x • rayP (σ * r) := by
    rcases hσ with rfl | rfl
    · exact ⟨0, by simp [twoDir]⟩
    · exact ⟨1, by simp [twoDir]⟩
  have hσr : |σ * r| ≤ 1 := by rcases hσ with rfl | rfl <;> simpa using hr1
  have hdj : ‖x • rayP (σ * r)‖ ≤ k / 4 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hx]
    have := mul_le_mul_of_nonneg_left (norm_rayP_le_two hσr) hx.le
    linarith
  have Wd := (H.wid_error (fun i => (D.cut_lt hdj i).le) (D.cut_line hdj h2) hθ hsσ mX mX' iX iX' c1 c2).2
  refine ⟨j, ?_⟩
  rw [hj, dlen, dcut, ← smul_sub, wid1_smul, Wd, mul_zero]

/-- The gain in the two directions. -/
theorem NetData.eventually_gain_two (D : NetData α u c z k) (hBM : ∀ q ∈ Icc (1 : ℝ) 3, LogBrunnMinkowski q) (W : Finset ι) (ha0 : 0 ≤ a) (ha : a ≤ 1 / 2)
    (hW : ∀ i ∈ W, |Real.sin (α i)| ≤ a) (hl : lam ≤ ∑ i ∈ W, edgeLen α u c i) (lam0 : 0 < lam) (hr : 0 < r) (hrk : 2 * r ≤ k) (har : 32 * a ≤ r * lam)
    (hx : 0 < x) (hxs : 256 * x ≤ r * lam * k) (hxk : 8 * x ≤ k) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ t in 𝓝[≠] (0 : ℝ), 2 * (gainConst k 2 * ((volume (wulff u c)).toReal * curv areaFun u c z) - lossConst k * (2 * x)) - η ≤
      (covDefect u c z (x • rayP r) t + covDefect u c z (x • rayP (-1 * r)) t) / 2 := by
  have hr1 : |r| ≤ 1 := by rw [abs_of_pos hr]; linarith [D.k_le]
  have nd : ∀ j, ‖twoDir x r j‖ ≤ 2 * x := fun j => by
    rw [twoDir, norm_smul, Real.norm_eq_abs, abs_of_pos hx, mul_comm]
    refine mul_le_mul_of_nonneg_right (norm_rayP_le_two ?_) hx.le
    split_ifs <;> simpa using hr1
  have cov := D.eventually_cover_two W ha0 ha hW hl lam0 hr hrk har hx hxs hxk
  have ev := D.eventually_mean_cutForm_of hBM two_pos nd (by linarith) (cov) (η := η / 2) (by positivity)
  have tn : Tendsto (fun t : ℝ => -t) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by simpa using (continuous_neg (G := ℝ)).tendsto 0
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht; simpa using ht
  filter_upwards [ev, tn.eventually ev, eventually_small, self_mem_nhdsWithin] with t h1 h2 h3 (h4 : t ≠ 0)
  have C := fun j => D.cutForm_le_covDefect D.vel ((nd j).trans (by linarith)) h3 h4
  rw [Fin.sum_univ_two] at h1 h2
  have C0 := C 0
  have C1 := C 1
  have t0 : twoDir x r 0 = x • rayP r := by simp [twoDir]
  have t1 : twoDir x r 1 = x • rayP (-1 * r) := by simp [twoDir]
  rw [t0] at h1 h2 C0
  rw [t1] at h1 h2 C1
  push_cast at h1 h2
  linarith

end InverseConstants
