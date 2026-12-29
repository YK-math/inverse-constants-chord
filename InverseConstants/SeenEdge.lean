/-
Copyright (c) 2026 YK-math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: YK-math
-/
module


public import InverseConstants.NearEdge

/-!
# The quadratic form of a slice which sees three edges

An edge remains an edge of the slice when a translate of one of its points is an interior point. When the slice contains parts of an
edge and of its two neighbours, and the neighbours move with almost the same velocity, the quadratic form of the slice is almost at
least the area.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal Pointwise

namespace InverseConstants

variable {ι : Type} [Fintype ι] {u : ι → Dir} {α c z w : ι → ℝ} {k t δ ε η σ : ℝ} {i j A B : ι} {d Y : Plane}

lemma IsNet.edgeLen_cutC_pos_aux (H : IsNet α u c) (hl : 0 < edgeLen α u c j) (h : ∀ i, proj (u i) d ≤ Real.exp (c i))
    (hY : Y ∈ wulff u c) (hYj : inner ℝ (unitVec (α j)) Y = Real.exp (c j)) (hYd : ∀ i, proj (u i) (Y - d) < Real.exp (c i)) :
    0 < edgeLen α u (cutC u c d) j := by
  obtain ⟨X₀, h0⟩ := exists_strict H.inj H.ang hl
  set P := pt α j c X₀ with hP
  have iP : inner ℝ (unitVec (α j)) P = Real.exp (c j) := by rw [hP, pt, inner_unitVec_linePt]; simp
  have op : IsOpen {x : Plane | ∀ i, proj (u i) x < Real.exp (c i)} := by
    have : {x : Plane | ∀ i, proj (u i) x < Real.exp (c i)} = ⋂ i, {x | proj (u i) x < Real.exp (c i)} := by ext; simp
    rw [this]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (continuous_proj_right _) continuous_const
  have ev : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ i, proj (u i) ((1 - s) • Y + s • P - d) < Real.exp (c i) := by
    have cf : Continuous fun s : ℝ => (1 - s) • Y + s • P - d := by fun_prop
    have g := cf.continuousAt.preimage_mem_nhds (x := 0) (op.mem_nhds (show _ ∈ {x : Plane | ∀ i, proj (u i) x < Real.exp (c i)} by simpa using hYd))
    exact nhdsWithin_le_nhds g
  obtain ⟨s, hs, s0, s1⟩ := (ev.and (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num))).exists
  set Q := (1 - s) • Y + s • P with hQ
  have iQ : inner ℝ (unitVec (α j)) Q = Real.exp (c j) := by
    rw [hQ, inner_add_right, inner_smul_right, inner_smul_right, hYj, iP]; ring
  have Qi : ∀ i, i ≠ j → proj (u i) Q < Real.exp (c i) := fun i hi => by
    refine (proj_add_le _ _ _).trans_lt ?_
    rw [proj_smul, proj_smul, abs_of_pos s0, abs_of_pos (by linarith : 0 < 1 - s)]
    have h1 := mul_le_mul_of_nonneg_left (hY i) (by linarith : 0 ≤ 1 - s)
    have h2 := mul_lt_mul_of_pos_left (h0 i hi) s0
    linarith
  have dj : 0 < inner ℝ (unitVec (α j)) d := by
    have := hs j
    rw [← H.ang, proj_coe_eq, inner_sub_right, iQ] at this
    linarith [(abs_lt.1 this).2]
  have iZ : inner ℝ (unitVec (α j)) (Q - (1 / 2 : ℝ) • d) = Real.exp (cutC u c d j) := by
    rw [exp_cutC (h j), inner_sub_right, inner_smul_right, iQ, ← H.ang, proj_coe_eq, abs_of_pos dj]; ring
  obtain ⟨a, X, e⟩ := exists_linePt (α j) (Q - (1 / 2 : ℝ) • d)
  have ea : a = Real.exp (cutC u c d j) := by rw [← iZ, e, inner_unitVec_linePt]; simp
  refine edgeLen_pos_of_strict H.ang (H.congr _).bdd (X := X) fun i hi => ?_
  rw [pt, ← ea, ← e, exp_cutC (h i)]
  have h1 := Qi i hi
  have h2 := hs i
  rw [← H.ang, proj_coe_eq] at h1 h2 ⊢
  rw [proj_coe_eq]
  rw [inner_sub_right] at h2 ⊢
  rw [inner_smul_right]
  rw [abs_lt] at h1 h2 ⊢
  rcases abs_cases (inner ℝ (unitVec (α i)) d) with ⟨e1, -⟩ | ⟨e1, -⟩ <;> rw [e1] <;> constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

omit [Fintype ι] in
lemma cutC_neg (d : Plane) : cutC u c (-d) = cutC u c d := by funext i; rw [cutC, cutC, proj_neg]

/-- **An edge of the slice.** -/
lemma IsNet.edgeLen_cutC_pos (H : IsNet α u c) (hl : 0 < edgeLen α u c j) (h : ∀ i, proj (u i) d ≤ Real.exp (c i))
    (hY : Y ∈ wulff u c) (hYj : proj (u j) Y = Real.exp (c j)) (hσ : σ = 1 ∨ σ = -1)
    (hYd : ∀ i, proj (u i) (Y - σ • d) < Real.exp (c i)) : 0 < edgeLen α u (cutC u c d) j := by
  have key : ∀ d', (d' = d ∨ d' = -d) → (∀ i, proj (u i) (Y - d') < Real.exp (c i)) → 0 < edgeLen α u (cutC u c d) j := fun d' hd' hY' => by
    have e : cutC u c d' = cutC u c d := by rcases hd' with rfl | rfl <;> simp [cutC_neg]
    have h' : ∀ i, proj (u i) d' ≤ Real.exp (c i) := fun i => by rcases hd' with rfl | rfl <;> simpa [proj_neg] using h i
    rw [← H.ang, proj_coe_eq] at hYj
    rcases abs_cases (inner ℝ (unitVec (α j)) Y) with ⟨e1, -⟩ | ⟨e1, -⟩
    · rw [← e]; exact H.edgeLen_cutC_pos_aux hl h' hY (by rw [← hYj, e1]) hY'
    · rw [← e, ← cutC_neg]
      refine H.edgeLen_cutC_pos_aux hl (fun i => by rw [proj_neg]; exact h' i) (Y := -Y) (H.isBody.symm _ hY) (by rw [inner_neg_right, ← hYj, e1]) fun i => ?_
      rw [show -Y - -d' = -(Y - d') by abel, proj_neg]; exact hY' i
  refine key (σ • d) ?_ hYd
  rcases hσ with rfl | rfl <;> simp

/-- The widths of the difference quotient at the edges of the slice. -/
lemma IsNet.eventually_wid_dcut (H : IsNet α u c) (h : ∀ i, proj (u i) d < Real.exp (c i)) (w : ι → ℝ) :
    ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∀ j, 0 < edgeLen α u (cutC u c d) j → wid α (dcut α u c w d t) (α j) = Real.exp (c j) * dvel w t j := by
  have h' : ∀ i, proj (u i) d ≤ Real.exp (c i) := fun i => (h i).le
  have ev4 : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i, 0 < edgeLen α u (cutC u c d) i → 0 < edgeLen α u (cutC u (lineC c w t) d) i := by
    refine eventually_all.2 fun i => ?_
    by_cases hi : 0 < edgeLen α u (cutC u c d) i
    · have h1 := eventually_edgeLen_pos H.inj H.ang (fun c' => (H.congr c').bdd) hi
      have h2 := (continuousAt_cutC h').eventually h1
      exact (eventually_line h2 w).mono fun t ht _ => ht
    · exact Eventually.of_forall fun t h' => absurd h' hi
  have ev5 : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i, proj (u i) d < Real.exp (lineC c w t i) := by
    refine eventually_line (p := fun c' => ∀ i, proj (u i) d < Real.exp (c' i)) (eventually_all.2 fun i => ?_) w
    exact ((Real.continuous_exp.comp (continuous_apply i)).continuousAt (x := c)).eventually (eventually_gt_nhds (h i))
  filter_upwards [ev4.filter_mono nhdsWithin_le_nhds, ev5.filter_mono nhdsWithin_le_nhds] with t h4 h5 j hj
  have H1 := H.congr (cutC u c d)
  have H2 := H.congr (cutC u (lineC c w t) d)
  rw [dcut, wid_smul, wid_sub, H1.wid_ang, H2.wid_ang, H1.supp_eq hj, H2.supp_eq (h4 j hj), exp_cutC (h' j), exp_cutC (h5 j).le, dvel]
  simp only [Real.exp_add]; ring

variable [DecidableEq ι]

lemma NetData.len_pos (D : NetData α u c z k) (j : ι) : 0 < edgeLen α u c j := by
  obtain ⟨β₁, β₂, h1, h2⟩ := exists_edge D.poly D.ang j
  rw [edgeLen_eq h1 h2]; linarith

lemma NetData.cut_area_ge (D : NetData α u c z k) (hd : ‖d‖ ≤ k / 4) :
    k ^ 2 / 2 ≤ pol α (edgeLen α u (cutC u c d)) (edgeLen α u (cutC u c d)) := by
  have hk := D.k_pos
  have H1 := D.net.congr (cutC u c d)
  rw [H1.area_eq]
  have sub : Metric.closedBall 0 (k / 2) ⊆ wulff u (cutC u c d) := fun x hx i => by
    rw [mem_closedBall_zero_iff] at hx
    rw [exp_cutC (D.cut_lt hd i).le]
    linarith [proj_le_norm (u i) x, proj_le_norm (u i) d, D.le_exp i]
  have := ENNReal.toReal_mono H1.isBody.volume_ne_top (measure_mono sub)
  rw [volume_closedBall_toReal (by positivity)] at this
  nlinarith [Real.pi_gt_three, sq_nonneg k]

set_option maxHeartbeats 4000000 in
-- a long chain of explicit estimates
/-- **The quadratic form of a slice which sees an edge and its two neighbours.** -/
theorem NetData.eventually_le_cutForm (D : NetData α u c z k) {s : Finset ι} (hs : ∑ j ∈ s, edgeLen α u c j ≤ ε) (hw2 : ∀ j, |w j| ≤ 2)
    (hw : ∀ j ∉ s, |w j| ≤ ε) (hi1 : 1 ≤ |w i|) (hA : A ∉ s) (hB : B ∉ s) {a b S : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 2 / k)
    (hp : |Real.sin (α i - α A)| = b * S) (hq : |Real.sin (α i - α B)| = a * S) (hS : |Real.sin (α A - α B)| = S)
    (h1 : Real.exp (c i) ≤ a * Real.exp (c A) + b * Real.exp (c B))
    (h2 : a * Real.exp (c A) + b * Real.exp (c B) ≤ Real.exp (c i) + (a + b) * ε) (hε : 0 < ε) (hd : ‖d‖ ≤ ε) (hεk : 120 * ε ≤ k ^ 4)
    (li : 0 < edgeLen α u (cutC u c d) i) (lA : 0 < edgeLen α u (cutC u c d) A) (lB : 0 < edgeLen α u (cutC u c d) B) :
    ∀ᶠ t in 𝓝[≠] (0 : ℝ), (volume (wulff u c)).toReal - 3200 * ε / k ^ 4 ≤ cutForm α u c w d t := by
  have hk := D.k_pos
  have hk1 := D.k_le
  have H := D.net
  have k4 : k ^ 4 ≤ k := by
    calc k ^ 4 = k * k ^ 3 := by ring
      _ ≤ k * 1 := by gcongr; exact pow_le_one₀ hk.le hk1
      _ = k := mul_one k
  have ε1 : ε ≤ 1 / 120 := by linarith
  have dk : ‖d‖ ≤ k / 4 := by linarith
  have ev3 : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∀ j, |dvel w t j - w j| ≤ ε := eventually_all.2 fun j => by
    have := ((tendsto_dvel w j).sub_const (w j)).abs
    rw [sub_self, abs_zero] at this
    exact this.eventually (eventually_le_nhds hε)
  filter_upwards [H.eventually_wid_dcut (D.cut_lt dk) w, ev3] with t e1 e2
  set L := edgeLen α u (cutC u c d) with hL
  set x := dcut α u c w d t with hx
  set v := dvel w t with hv
  have H1 := H.congr (cutC u c d)
  have L0 : ∀ j, 0 ≤ L j := fun j => edgeLen_nonneg j
  have Lle : ∀ j, L j ≤ edgeLen α u c j := fun j => edgeLen_cutC_le H.ang H.bdd (fun i => (D.cut_lt dk i).le) j
  have W0 := D.cut_area_ge dk
  rw [← hL] at W0
  have k2 : 0 < k ^ 2 := by positivity
  have Wp : 0 < pol α L L := by linarith
  have Vp : 0 < pol α (edgeLen α u c) (edgeLen α u c) := by rw [H.area_eq]; exact lt_of_lt_of_le (by positivity) D.sum_len_sq.2.2
  have v3 : ∀ j, |v j| ≤ 3 := fun j => by
    have := abs_sub_abs_le_abs_sub (v j) (w j)
    linarith [e2 j, hw2 j]
  have vs : ∀ j ∉ s, |v j| ≤ 2 * ε := fun j hj => by
    have := abs_sub_abs_le_abs_sub (v j) (w j)
    linarith [e2 j, hw j hj]
  have e0 : ∀ j, 0 ≤ Real.exp (c j) := fun j => (Real.exp_pos _).le
  -- sums over the edges
  have sm : ∀ {f : ι → ℝ} {m n : ℝ}, 0 ≤ m → 0 ≤ n → (∀ j, f j ≤ m) → (∀ j ∉ s, f j ≤ n) → ∑ j, L j * f j ≤ m * ε + 4 * n := fun {f m n} hm hn h1 h2 => by
    have g : ∀ j, L j * f j ≤ (if j ∈ s then edgeLen α u c j * m else 0) + edgeLen α u c j * n := fun j => by
      have l0 := edgeLen_nonneg (α := α) (u := u) (c := c) j
      split_ifs with hj
      · calc _ ≤ L j * m := mul_le_mul_of_nonneg_left (h1 j) (L0 j)
          _ ≤ edgeLen α u c j * m := mul_le_mul_of_nonneg_right (Lle j) hm
          _ ≤ _ := le_add_of_nonneg_right (mul_nonneg l0 hn)
      · calc _ ≤ L j * n := mul_le_mul_of_nonneg_left (h2 j hj) (L0 j)
          _ ≤ edgeLen α u c j * n := mul_le_mul_of_nonneg_right (Lle j) hn
          _ = _ := (zero_add _).symm
    refine (Finset.sum_le_sum fun j _ => g j).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_ite_mem, Finset.univ_inter, ← Finset.sum_mul]
    have g1 := mul_le_mul_of_nonneg_right hs hm
    have g2 := mul_le_mul_of_nonneg_right (D.sum_len_le.trans Real.pi_le_four) hn
    linarith
  have pe : pol α x L = ∑ j, L j * (Real.exp (c j) * v j) := by
    rw [pol_symm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases (L0 j).eq_or_lt with h | h
    · rw [← h, zero_mul, zero_mul]
    · rw [e1 j h]
  have pb : |pol α x L| ≤ 11 * ε := by
    rw [pe]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have : ∑ j, |L j * (Real.exp (c j) * v j)| = ∑ j, L j * (Real.exp (c j) * |v j|) :=
      Finset.sum_congr rfl fun j _ => by rw [abs_mul, abs_mul, abs_of_nonneg (L0 j), abs_of_nonneg (e0 j)]
    rw [this]
    have := sm (f := fun j => Real.exp (c j) * |v j|) (m := 3) (n := 2 * ε) (by norm_num) (by linarith)
      (fun j => (mul_le_of_le_one_left (abs_nonneg _) (D.exp_le j)).trans (v3 j)) (fun j hj => (mul_le_of_le_one_left (abs_nonneg _) (D.exp_le j)).trans (vs j hj))
    linarith
  have mb : ∑ j, L j * (Real.exp (c j) * v j ^ 2) ≤ 10 * ε := by
    have := sm (f := fun j => Real.exp (c j) * v j ^ 2) (m := 9) (n := 4 * ε ^ 2) (by norm_num) (by positivity)
      (fun j => (mul_le_of_le_one_left (sq_nonneg _) (D.exp_le j)).trans (by rw [← sq_abs]; nlinarith [v3 j, abs_nonneg (v j)]))
      (fun j hj => (mul_le_of_le_one_left (sq_nonneg _) (D.exp_le j)).trans (by rw [← sq_abs]; nlinarith [vs j hj, abs_nonneg (v j)]))
    nlinarith
  -- the widths of the slice
  have wL : ∀ j, 0 < L j → wid α L (α j) = Real.exp (c j) - proj (u j) d / 2 := fun j hj => by
    rw [hL, H1.wid_ang, H1.supp_eq hj, exp_cutC (D.cut_lt dk j).le]
  have pd : ∀ j, 0 ≤ proj (u j) d ∧ proj (u j) d ≤ ε := fun j => ⟨proj_nonneg _ _, (proj_le_norm _ d).trans hd⟩
  have k1' : 1 ≤ 1 / k := by rw [le_div_iff₀ hk]; linarith
  set r := a * wid α L (α A) + b * wid α L (α B) - wid α L (α i) with hr
  set m := a * wid α x (α A) + b * wid α x (α B) - wid α x (α i) with hm
  have rb : |r| ≤ 4 / k * ε := by
    rw [hr, wL i li, wL A lA, wL B lB]
    have g1 := mul_le_mul_of_nonneg_left (pd A).2 ha
    have g2 := mul_le_mul_of_nonneg_left (pd B).2 hb
    have g3 := mul_nonneg ha (pd A).1
    have g4 := mul_nonneg hb (pd B).1
    have g5 := mul_le_mul_of_nonneg_right hab hε.le
    have g6 := mul_le_mul_of_nonneg_right k1' hε.le
    have g7 : 4 / k * ε = 2 / k * ε + 2 * (1 / k * ε) := by ring
    rw [g7, abs_le]
    constructor <;> linarith [(pd i).1, (pd i).2]
  have hV : a * b * S * pol α (edgeLen α u c) (edgeLen α u c) ≤ (a * Real.exp (c A) + b * Real.exp (c B)) ^ 2 := by
    have := area_mul_sin_le (A := A) (B := B) Vp (by rw [H.wid_ang, ← D.exp_eq]; exact Real.exp_pos _) (by rw [H.wid_ang, ← D.exp_eq]; exact Real.exp_pos _)
    rw [hS, H.wid_ang, H.wid_ang, ← D.exp_eq, ← D.exp_eq] at this
    have := mul_le_mul_of_nonneg_left this (mul_nonneg ha hb)
    nlinarith [sq_nonneg (a * Real.exp (c A) - b * Real.exp (c B))]
  set σ := 120 * ε / k ^ 3 with hσ
  have σk : σ ≤ k := by rw [hσ, div_le_iff₀ (by positivity)]; linarith
  have rW : r ^ 2 / pol α L L ≤ σ ^ 2 := by
    rw [div_le_iff₀ Wp]
    calc r ^ 2 = |r| ^ 2 := (sq_abs r).symm
      _ ≤ (4 / k * ε) ^ 2 := by gcongr
      _ = 32 * ε ^ 2 / k ^ 4 * (k ^ 2 / 2) := by field_simp; ring
      _ ≤ σ ^ 2 * pol α L L := by
        refine mul_le_mul ?_ W0 (by positivity) (sq_nonneg _)
        rw [hσ, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
        have : (k ^ 3) ^ 2 ≤ k ^ 4 := by
          rw [← pow_mul]; exact pow_le_pow_of_le_one hk.le hk1 (by norm_num)
        have := mul_le_mul_of_nonneg_left this (sq_nonneg ε)
        nlinarith [sq_nonneg ε, mul_nonneg (sq_nonneg ε) (pow_nonneg hk.le 4)]
  have mr : |pol α x L * r / pol α L L| ≤ 88 * ε / k ^ 3 := by
    rw [abs_div, abs_mul, abs_of_pos Wp, div_le_iff₀ Wp]
    calc _ ≤ 11 * ε * (4 / k * ε) := mul_le_mul pb rb (abs_nonneg _) (by positivity)
      _ = 88 * ε ^ 2 / k ^ 3 * (k ^ 2 / 2) := by field_simp; ring
      _ ≤ 88 * ε / k ^ 3 * pol α L L := by
        refine mul_le_mul ?_ W0 (by positivity) (by positivity)
        gcongr; nlinarith
  have k3 : 1 / k ≤ 1 / k ^ 3 := one_div_le_one_div_of_le (by positivity) (by
    calc k ^ 3 = k * k ^ 2 := by ring
      _ ≤ k * 1 := by gcongr; exact pow_le_one₀ hk.le hk1
      _ = k := mul_one k)
  have mm : a * Real.exp (c A) + b * Real.exp (c B) - σ ≤ |m - pol α x L * r / pol α L L| := by
    have m1 : Real.exp (c i) - ε - 4 / k * ε ≤ |m| := by
      rw [hm, e1 i li, e1 A lA, e1 B lB]
      have g1 : |a * (Real.exp (c A) * v A)| ≤ a * (2 * ε) := by
        rw [abs_mul, abs_of_nonneg ha, abs_mul, abs_of_nonneg (e0 A)]
        exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (abs_nonneg _) (D.exp_le A)).trans (vs A hA)) ha
      have g2 : |b * (Real.exp (c B) * v B)| ≤ b * (2 * ε) := by
        rw [abs_mul, abs_of_nonneg hb, abs_mul, abs_of_nonneg (e0 B)]
        exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (abs_nonneg _) (D.exp_le B)).trans (vs B hB)) hb
      have g3 : Real.exp (c i) - ε ≤ |Real.exp (c i) * v i| := by
        rw [abs_mul, abs_of_nonneg (e0 i)]
        have : 1 - ε ≤ |v i| := by
          have := abs_sub_abs_le_abs_sub (w i) (v i)
          rw [abs_sub_comm] at this
          linarith [e2 i]
        have := mul_le_mul_of_nonneg_left this (e0 i)
        have := mul_le_of_le_one_left hε.le (D.exp_le i)
        linarith
      have g4 := mul_le_mul_of_nonneg_right hab hε.le
      have g5 := abs_sub_abs_le_abs_sub (Real.exp (c i) * v i) (a * (Real.exp (c A) * v A) + b * (Real.exp (c B) * v B))
      rw [abs_sub_comm] at g5
      have g6 := abs_add_le (a * (Real.exp (c A) * v A)) (b * (Real.exp (c B) * v B))
      have g7 : 4 / k * ε = 2 * (2 / k * ε) := by ring
      rw [g7]; linarith
    have m2 := abs_sub_abs_le_abs_sub m (pol α x L * r / pol α L L)
    have m3 : (a + b) * ε ≤ 2 / k * ε := mul_le_mul_of_nonneg_right hab hε.le
    have m4 : ε + 6 / k * ε + 88 * ε / k ^ 3 ≤ σ := by
      have g1 := mul_le_mul_of_nonneg_right k3 hε.le
      have g2 := mul_le_mul_of_nonneg_right k1' hε.le
      have g3 : σ = 88 * ε / k ^ 3 + 32 * (1 / k ^ 3 * ε) := by rw [hσ]; ring
      have g4 : 6 / k * ε = 6 * (1 / k * ε) := by ring
      rw [g3, g4]; linarith
    have m5 : 6 / k * ε = 4 / k * ε + 2 / k * ε := by ring
    linarith
  have M := neg_pol_ge_of_tst (x := x) Wp hp hq hS Vp (by rw [H.area_eq]; exact D.volume_le) hk ((D.le_exp i).trans h1) hV (by positivity) σk rW mm
  rw [H.area_eq] at M
  rw [cutForm]
  set V := (volume (wulff u c)).toReal with hVd
  have V4 : V ≤ 4 := D.volume_le
  have E1 : V * (6 * σ / k) ≤ 2880 * ε / k ^ 4 := by
    calc _ ≤ 4 * (6 * σ / k) := mul_le_mul_of_nonneg_right V4 (by positivity)
      _ = _ := by rw [hσ]; field_simp; ring
  have E2 : pol α x L ^ 2 / pol α L L ≤ 242 * ε / k ^ 4 := by
    rw [div_le_iff₀ Wp]
    calc pol α x L ^ 2 = |pol α x L| ^ 2 := (sq_abs _).symm
      _ ≤ (11 * ε) ^ 2 := by gcongr
      _ = 242 * ε ^ 2 / k ^ 2 * (k ^ 2 / 2) := by field_simp; ring
      _ ≤ 242 * ε / k ^ 4 * pol α L L := by
        refine mul_le_mul ?_ W0 (by positivity) (by positivity)
        have : ε ^ 2 ≤ ε := by nlinarith
        have : k ^ 4 ≤ k ^ 2 := pow_le_pow_of_le_one hk.le hk1 (by norm_num)
        gcongr
  have E3 : 10 * ε ≤ 10 * ε / k ^ 4 := by
    rw [le_div_iff₀ (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (by linarith)
  have E4 : 3200 * ε / k ^ 4 = 2880 * ε / k ^ 4 + 242 * ε / k ^ 4 + 10 * ε / k ^ 4 + 68 * ε / k ^ 4 := by ring
  have E5 : 0 ≤ 68 * ε / k ^ 4 := by positivity
  rw [E4]
  linarith

end InverseConstants
