/-
Copyright (c) 2026 YK-math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: YK-math
-/
module

public import InverseConstants.LowCell
public import InverseConstants.HighPolygon

@[expose] public section

/-!
# The part of the energy at small distances

The part of the energy cut off at small distances has, with the weights of the areas, a second difference of the order of the
small mean of the cut kernel. The Brunn--Minkowski inequality for the areas of the slices is used here.
-/

open Set Filter Topology MeasureTheory
open scoped ENNReal Pointwise

namespace InverseConstants

variable {ι : Type} {α c y z p q : ι → ℝ} {i j : ι} {u : ι → Dir} {K L A : Set Plane} {s k t κ e θ a b m M : ℝ}

/-- The weighted sum of the two overlaps, for real numbers. -/
lemma tail_real {A A' l l' ρ E D m : ℝ} (hA : 0 < A) (hA' : 0 < A') (hl' : 0 ≤ l') (hρ : 0 < ρ) (hρA : A = ρ ^ 2 * A')
    (hE1 : 1 ≤ E) (h1 : l ≤ E * l') (h2 : l' ≤ E * l) (h3 : A ≤ E * A') (h4 : A' ≤ E * A) (hD : 0 ≤ D) (h5 : l' ≤ D * A')
    (x1 : A / 2 ≤ A - l) (y1 : A' / 2 ≤ A' - l') (hm : 0 ≤ m) (h : (A - l) * (A' - l') ≤ m ^ 2) :
    (A - l) * ρ⁻¹ + (A' - l') * ρ ≤ 2 * m + ((E ^ 2 - 1) * D) ^ 2 * (ρ * A') := by
  have hE : 0 < E := by linarith
  set W := ρ * A' with hW
  have W0 : 0 < W := by positivity
  have eA : A * ρ⁻¹ = W := by rw [hρA, hW]; field_simp
  set P := l' * ρ with hP
  set Q := l * ρ⁻¹ with hQ
  have hl : 0 ≤ l := by by_contra hc; nlinarith
  have P0 : 0 ≤ P := by positivity
  have Q0 : 0 ≤ Q := by positivity
  have r1 : ρ ^ 2 ≤ E := le_of_mul_le_mul_right (by linarith) hA'
  have r2 : 1 ≤ E * ρ ^ 2 := by
    refine le_of_mul_le_mul_right ?_ hA'
    rw [mul_assoc, ← hρA]; linarith
  have q1 : Q ≤ E ^ 2 * P := by
    have e1 : ρ⁻¹ ≤ E * ρ := by
      rw [inv_le_iff_one_le_mul₀ hρ]; linarith [sq ρ, mul_assoc E ρ ρ]
    calc Q ≤ (E * l') * (E * ρ) := mul_le_mul h1 e1 (by positivity) (by positivity)
      _ = _ := by rw [hP]; ring
  have q2 : P ≤ E ^ 2 * Q := by
    have e1 : ρ ≤ E * ρ⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hρ]; linarith [sq ρ]
    calc P ≤ (E * l) * (E * ρ⁻¹) := mul_le_mul h2 e1 hρ.le (by positivity)
      _ = _ := by rw [hQ]; ring
  have E2 : 0 ≤ E ^ 2 - 1 := by nlinarith
  have P1 : P ≤ D * W := by
    calc P ≤ D * A' * ρ := mul_le_mul_of_nonneg_right h5 hρ.le
      _ = _ := by rw [hW]; ring
  have d1 : |P - Q| ≤ (E ^ 2 - 1) * P := by
    rw [abs_le]
    refine ⟨by linarith, ?_⟩
    rcases le_total Q P with hq | hq
    · have := mul_le_mul_of_nonneg_left hq E2
      linarith
    · have : 0 ≤ (E ^ 2 - 1) * P := by positivity
      linarith
  have d2 : (P - Q) ^ 2 ≤ ((E ^ 2 - 1) * D * W) ^ 2 := by
    rw [← sq_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) (d1.trans ?_) 2
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left P1 E2
  set S := (A - l) * ρ⁻¹ + (A' - l') * ρ with hS
  have S1 : W ≤ S := by
    have a1 := mul_le_mul_of_nonneg_right x1 (inv_pos.2 hρ).le
    have a2 := mul_le_mul_of_nonneg_right y1 hρ.le
    have a3 : A / 2 * ρ⁻¹ = W / 2 := by rw [← eA]; ring
    have a4 : A' / 2 * ρ = W / 2 := by rw [hW]; ring
    linarith
  have S2 : S ^ 2 = (P - Q) ^ 2 + 4 * ((A - l) * (A' - l')) := by
    have e1 : (A - l) * ρ⁻¹ = W - Q := by rw [sub_mul, eA]
    have e2 : (A' - l') * ρ = W - P := by rw [hW, hP]; ring
    have e3 : (A - l) * (A' - l') = (W - Q) * (W - P) := by
      rw [← e1, ← e2]; field_simp
    rw [hS, e3, e1, e2]; ring
  by_contra hc
  rw [not_le] at hc
  have g1 : 0 < S - 2 * m := by
    have : 0 ≤ ((E ^ 2 - 1) * D) ^ 2 * W := by positivity
    linarith
  have g2 : (S - 2 * m) * W ≤ ((E ^ 2 - 1) * D * W) ^ 2 := by
    calc (S - 2 * m) * W ≤ (S - 2 * m) * (S + 2 * m) := mul_le_mul_of_nonneg_left (by linarith) g1.le
      _ = S ^ 2 - 4 * m ^ 2 := by ring
      _ ≤ _ := by rw [S2]; linarith
  have g3 : S - 2 * m ≤ ((E ^ 2 - 1) * D) ^ 2 * W := by
    refine le_of_mul_le_mul_right (g2.trans (le_of_eq ?_)) W0
    ring
  linarith

/-- The weight of the areas. -/
noncomputable def areaRho (K L : Set Plane) : ℝ := √((volume K).toReal / (volume L).toReal)

lemma areaRho_pos (hK : IsBody K) (hL : IsBody L) : 0 < areaRho K L :=
  Real.sqrt_pos.2 (div_pos hK.volume_toReal_pos hL.volume_toReal_pos)

/-- The weighted sum of the overlaps of two close bodies. -/
lemma covR_mean_le (hK : IsBody K) (hL : IsBody L) (bK : Metric.closedBall 0 (1 / 4) ⊆ K) (bL : Metric.closedBall 0 (1 / 4) ⊆ L)
    (h1 : K ⊆ Real.exp (2 * t) • L) (h2 : L ⊆ Real.exp (2 * t) • K) (ht0 : 0 ≤ t) (ht : 8 * t ≤ 1)
    (v1 : (volume K).toReal ≤ 64) (v2 : (volume L).toReal ≤ 64) {d : Plane} (hd : 16 * ‖d‖ ≤ 1) (hm : 0 ≤ m)
    (h : covR K d * covR L d ≤ m ^ 2) :
    covR K d * (areaRho K L)⁻¹ + covR L d * areaRho K L ≤ 2 * m + 2 ^ 20 * t ^ 2 * ‖d‖ := by
  have hA := hK.volume_toReal_pos
  have hA' := hL.volume_toReal_pos
  have hρ := areaRho_pos hK hL
  have eρ : (volume K).toReal = areaRho K L ^ 2 * (volume L).toReal := by
    rw [areaRho, Real.sq_sqrt (by positivity)]; field_simp
  have d0 := norm_nonneg d
  have l1 := hK.loss_le_of_subset hL (by linarith) h1 d zero_le_one
  have l2 := hL.loss_le_of_subset hK (by linarith) h2 d zero_le_one
  rw [one_smul, max_self, mul_one] at l1 l2
  have l3 := hL.le_covR (by norm_num : (0 : ℝ) < 1 / 4) bL (d := d) (by linarith)
  have x1 := hK.half_le_covR (by norm_num : (0 : ℝ) < 1 / 4) bK (d := d) (by linarith)
  have y1 := hL.half_le_covR (by norm_num : (0 : ℝ) < 1 / 4) bL (d := d) (by linarith)
  have eK : covR K d = (volume K).toReal - loss K d := by unfold loss; ring
  have eL : covR L d = (volume L).toReal - loss L d := by unfold loss; ring
  rw [eK] at h x1 ⊢
  rw [eL] at h y1 l3 ⊢
  have E1 : 1 ≤ Real.exp (2 * (2 * t)) := Real.one_le_exp (by linarith)
  have R := tail_real (D := 8 * ‖d‖) hA hA' (hL.loss_nonneg d) hρ eρ E1 l1 l2 (hL.volume_le_of_subset h1) (hK.volume_le_of_subset h2)
    (by positivity) (by linarith) x1 y1 hm h
  refine R.trans (add_le_add le_rfl ?_)
  have E2 : Real.exp (2 * (2 * t)) ^ 2 - 1 ≤ 16 * t := by
    rw [← Real.exp_natCast_mul]
    have e : ((2 : ℕ) : ℝ) * (2 * (2 * t)) = 8 * t := by push_cast; ring
    rw [e]
    have := (le_abs_self _).trans (abs_exp_sub_one_le (t := 8 * t) (by rw [abs_of_nonneg (by linarith)]; exact ht))
    rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ 8 * t)] at this
    linarith
  have E3 : 0 ≤ Real.exp (2 * (2 * t)) ^ 2 - 1 := by linarith [one_le_pow₀ (n := 2) E1]
  have W1 : areaRho K L * (volume L).toReal ≤ 64 := by
    refine le_of_sq_le_sq ?_ (by norm_num)
    rw [mul_pow, sq (volume L).toReal, ← mul_assoc, ← eρ, sq (64 : ℝ)]
    exact mul_le_mul v1 v2 hA'.le (by norm_num)
  calc _ ≤ (16 * t * (8 * ‖d‖)) ^ 2 * 64 := by gcongr
    _ = 2 ^ 20 * t ^ 2 * (‖d‖ * ‖d‖) := by ring
    _ ≤ 2 ^ 20 * t ^ 2 * (1 * ‖d‖) := by gcongr; linarith
    _ = _ := by ring

/-- The integral of the overlaps with a kernel supported near the origin. -/
lemma lintegral_cov_mean_le {B : Set Plane} (hK : IsBody K) (hL : IsBody L) (hB : IsBody B) (bK : Metric.closedBall 0 (1 / 4) ⊆ K)
    (bL : Metric.closedBall 0 (1 / 4) ⊆ L)
    (h1 : K ⊆ Real.exp (2 * t) • L) (h2 : L ⊆ Real.exp (2 * t) • K) (ht0 : 0 ≤ t) (ht : 8 * t ≤ 1)
    (v1 : (volume K).toReal ≤ 64) (v2 : (volume L).toReal ≤ 64) {g : Plane → ℝ} (mg : Measurable g) (g0 : ∀ v, 0 ≤ g v)
    (hg : ∀ d, g d ≠ 0 → 16 * ‖d‖ ≤ 1 ∧ covR K d * covR L d ≤ covR B d ^ 2) {T : ℝ} 
    (hT : ∫⁻ v, ENNReal.ofReal (‖v‖ * g v) ≤ ENNReal.ofReal T) :
    ENNReal.ofReal (areaRho K L)⁻¹ * (∫⁻ d, ENNReal.ofReal (g d) * cov K d) + ENNReal.ofReal (areaRho K L) * (∫⁻ d, ENNReal.ofReal (g d) * cov L d) ≤
      2 * (∫⁻ d, ENNReal.ofReal (g d) * cov B d) + ENNReal.ofReal (2 ^ 20 * t ^ 2 * T) := by
  have hρ := areaRho_pos hK hL
  have hρ' := inv_pos.2 hρ
  have m1 : ∀ {X : Set Plane}, IsBody X → Measurable fun d => ENNReal.ofReal (g d) * cov X d := fun hX =>
    mg.ennreal_ofReal.mul (measurable_cov hX.measurableSet)
  have m2 : Measurable fun d => ENNReal.ofReal (areaRho K L)⁻¹ * (ENNReal.ofReal (g d) * cov K d) := (m1 hK).const_mul _
  have m3 : Measurable fun d => 2 * (ENNReal.ofReal (g d) * cov B d) := (m1 hB).const_mul _
  rw [ENNReal.ofReal_mul (by positivity)]
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_right hT _))
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top, ← lintegral_add_left m2, ← lintegral_add_left m3]
  refine lintegral_mono fun d => ?_
  have two : ∀ x : ℝ, 2 * ENNReal.ofReal x = ENNReal.ofReal (2 * x) := fun x => by rw [ENNReal.ofReal_mul (by norm_num)]; simp
  have t2 := sq_nonneg t
  have c1 := covR_nonneg K d
  have c2 := covR_nonneg L d
  have c3 := covR_nonneg B d
  have gd := g0 d
  change ENNReal.ofReal (areaRho K L)⁻¹ * (ENNReal.ofReal (g d) * cov K d) + ENNReal.ofReal (areaRho K L) * (ENNReal.ofReal (g d) * cov L d) ≤
    2 * (ENNReal.ofReal (g d) * cov B d) + ENNReal.ofReal (2 ^ 20 * t ^ 2) * ENNReal.ofReal (‖d‖ * g d)
  rw [← hK.ofReal_covR, ← hL.ofReal_covR, ← hB.ofReal_covR, ← ENNReal.ofReal_mul gd, ← ENNReal.ofReal_mul gd, ← ENNReal.ofReal_mul gd,
    ← ENNReal.ofReal_mul hρ'.le, ← ENNReal.ofReal_mul hρ.le, two, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  by_cases hz : g d = 0
  · rw [hz]; simp
  · obtain ⟨n1, n2⟩ := hg d hz
    have := mul_le_mul_of_nonneg_left (covR_mean_le hK hL bK bL h1 h2 ht0 ht v1 v2 n1 c3 n2) gd
    calc _ = g d * (covR K d * (areaRho K L)⁻¹ + covR L d * areaRho K L) := by ring
      _ ≤ _ := this
      _ = _ := by ring

namespace Near

/-- The cells are bodies. -/
lemma ball_subset (N : Near p q y s) (ht : |t| ≤ 1 / 2) : Metric.closedBall 0 (1 / 4) ⊆ pcell p q fun k => Real.exp (t * y k) := by
  intro x hx k
  rw [mem_closedBall_zero_iff] at hx
  have h1 := N.sum_le k
  have h2 := N.small
  have c : ∀ l : Fin 2, |x l| ≤ 1 / 4 := fun l => by
    rw [← Real.norm_eq_abs]; exact (PiLp.norm_apply_le x l).trans hx
  have h3 : |t * y k| ≤ 1 / 2 := by
    rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) (N.vel_le k)).trans ht
  have h4 := Real.add_one_le_exp (t * y k)
  have h5 := (abs_le.1 h3).1
  calc _ ≤ |p k * x 0| + |q k * x 1| := abs_add_le _ _
    _ ≤ |p k| * (1 / 4) + |q k| * (1 / 4) := by
      rw [abs_mul, abs_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (c 0) (abs_nonneg _)) (mul_le_mul_of_nonneg_left (c 1) (abs_nonneg _))
    _ ≤ _ := by linarith

lemma isBody_cell (N : Near p q y s) (ht : |t| ≤ 1 / 2) : IsBody (pcell p q fun k => Real.exp (t * y k)) where
  convex := by
    have : pcell p q (fun k => Real.exp (t * y k)) =
        ⋂ k, (p k • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) + q k • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) : Plane →L[ℝ] ℝ) ⁻¹'
          Icc (-Real.exp (t * y k)) (Real.exp (t * y k)) := by
      ext x; simp [pcell, abs_le]
    rw [this]
    exact convex_iInter fun k => (convex_Icc _ _).linear_preimage (ContinuousLinearMap.toLinearMap _)
  compact := Metric.isCompact_of_isClosed_isBounded (isClosed_cell _ _ _)
    (Metric.isBounded_closedBall.subset fun x hx => mem_closedBall_zero_iff.2 (norm_le_four N ht x hx))
  symm _ := cell_neg
  interior_nonempty := ⟨0, interior_mono (N.ball_subset ht) (by
    rw [interior_closedBall _ (by norm_num)]; exact Metric.mem_ball_self (by norm_num))⟩

lemma cell_subset_smul (N : Near p q y s) (ht0 : 0 ≤ t) {r : ℝ} (hr : |r| ≤ t) :
    pcell p q (fun k => Real.exp (r * y k)) ⊆ Real.exp (2 * t) • pcell p q fun k => Real.exp (-r * y k) := by
  intro x hx
  have hE := Real.exp_pos (2 * t)
  rw [mem_smul_set_iff_inv_smul_mem₀ hE.ne']
  intro k
  have h1 := hx k
  have e : p k * ((Real.exp (2 * t))⁻¹ • x) 0 + q k * ((Real.exp (2 * t))⁻¹ • x) 1 = (Real.exp (2 * t))⁻¹ * (p k * x 0 + q k * x 1) := by
    simp; ring
  rw [e, abs_mul, abs_of_pos (inv_pos.2 hE), inv_mul_le_iff₀ hE, ← Real.exp_add]
  refine h1.trans (Real.exp_le_exp.2 ?_)
  have h2 : |r * y k| ≤ t := by rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) (N.vel_le k)).trans hr
  have := (abs_le.1 h2).2
  linarith

lemma volume_cell_le (N : Near p q y s) (ht : |t| ≤ 1 / 2) : (volume (pcell p q fun k => Real.exp (t * y k))).toReal ≤ 64 := by
  have h1 : pcell p q (fun k => Real.exp (t * y k)) ⊆ Metric.closedBall 0 4 := fun x hx =>
    mem_closedBall_zero_iff.2 (norm_le_four N ht x hx)
  refine (ENNReal.toReal_mono measure_closedBall_lt_top.ne (measure_mono h1)).trans ?_
  rw [volume_closedBall_toReal (by norm_num)]
  linarith [Real.pi_le_four]

end Near

/-- The overlaps in the coordinates of two edges. -/
lemma cov_formMap (h : Real.sin (α i - α j) ≠ 0) (hA : MeasurableSet A) (d : Plane) :
    cov (formMap α c i j ⁻¹' A) d = ENNReal.ofReal (formJac α c i j) * cov A (formMap α c i j d) := by
  have m1 : Measurable (A.indicator (1 : Plane → ℝ≥0∞)) := measurable_one.indicator hA
  have mK := measurable_formMap (α := α) (c := c) (i := i) (j := j) hA
  have key : ∀ (X : Set Plane) (e : Plane), MeasurableSet X → cov X e = ∫⁻ x in X, X.indicator 1 (x + e) := fun X e hX => by
    rw [cov, ← lintegral_indicator hX]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ X
    · rw [indicator_of_mem hx, indicator_of_mem hx, Pi.one_apply, one_mul]
    · rw [indicator_of_notMem hx, indicator_of_notMem hx, zero_mul]
  have m2 : Measurable fun x : Plane => A.indicator (1 : Plane → ℝ≥0∞) (x + formMap α c i j d) := m1.comp (measurable_id.add_const _)
  rw [key _ _ mK, key _ _ hA, ← setLIntegral_formMap h hA m2]
  refine lintegral_congr fun x => ?_
  rw [← map_add]; rfl

lemma formMap_surjective (h : Real.sin (α i - α j) ≠ 0) : Function.Surjective (formMap α c i j) := by
  have hu : IsUnit (formMap α c i j) := (LinearMap.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 (det_formMap h))
  exact ((Module.End.isUnit_iff _).1 hu).2

/-- The Brunn--Minkowski inequality for the overlaps of the cells. -/
lemma PolygonData.covR_cell_le [Fintype ι] (D : PolygonData u c z k) (hBM : ∀ q ∈ Icc (1 : ℝ) 3, LogBrunnMinkowski q)
    (hα : ∀ k, (α k : Dir) = u k) (h : Real.sin (α i - α j) ≠ 0) (F : Frm (edgeA α c i j) (edgeB α i j) 1 m M) (ht0 : 0 ≤ t) (ht : t ≤ 1 / 8)
    {v : Plane} (hv : M * ‖v‖ ≤ k / 2) :
    covR (pcell (coefP α c i j) (coefQ α c i j) fun k => Real.exp (t * z k)) v *
      covR (pcell (coefP α c i j) (coefQ α c i j) fun k => Real.exp (-t * z k)) v ≤
      covR (pcell (coefP α c i j) (coefQ α c i j) fun _ => 1) v ^ 2 := by
  obtain ⟨d, rfl⟩ := formMap_surjective (c := c) h v
  have hJ := formJac_pos (c := c) h
  have hd : ‖d‖ ≤ k / 2 := by
    rw [norm_eq_nrm (c := c) h d]
    have h1 := F.up (formMap α c i j d)
    have h2 : Real.exp (c j) ≤ 1 := by
      rw [← Real.exp_zero]
      refine Real.exp_le_exp.2 ?_
      have hB := D.poly.isBody
      rw [← D.poly.logSupp_eq j]
      refine Real.log_nonpos (hB.supp_pos _).le (hB.supp_le fun x hx => (proj_le_norm _ _).trans (D.le x hx))
    calc _ ≤ 1 * nrm (edgeA α c i j) (edgeB α i j) 1 (formMap α c i j d) := mul_le_mul_of_nonneg_right h2 (nrm_nonneg _ _ _ _)
      _ ≤ _ := by rw [one_mul]; exact h1.trans hv
  have R := D.covR_mul_le hBM hd ht0 ht
  have e1 := wulff_eq_preimage (c := c) (y := z) hα h t
  have e2 := wulff_eq_preimage (c := c) (y := z) hα h (-t)
  have e0 := wulff_eq_preimage (c := c) (y := z) hα h 0
  simp only [zero_mul, add_zero, Real.exp_zero] at e0
  have e2' : (wulff u fun i => c i - t * z i) = formMap α c i j ⁻¹' pcell (coefP α c i j) (coefQ α c i j) fun k => Real.exp (-t * z k) := by
    rw [← e2]; congr 1; funext l; ring
  have cc : ∀ X : Set Plane, MeasurableSet X → covR (formMap α c i j ⁻¹' X) d = formJac α c i j * covR X (formMap α c i j d) := fun X hX => by
    rw [covR, cov_formMap h hX, ENNReal.toReal_mul, ENNReal.toReal_ofReal hJ.le]; rfl
  rw [e1, e2', e0, cc _ (isClosed_cell _ _ _).measurableSet, cc _ (isClosed_cell _ _ _).measurableSet, cc _ (isClosed_cell _ _ _).measurableSet] at R
  refine le_of_mul_le_mul_left ?_ (pow_pos hJ 2)
  calc _ = _ := by ring
    _ ≤ _ := R
    _ = _ := by ring

end InverseConstants
