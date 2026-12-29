/-
Copyright (c) 2026 YK-math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: YK-math
-/
module

public import InverseConstants.LargeScaleCurv

/-!
# The distance of the slices of two bodies

The intersections of two bodies with their translates by small vectors in a cone around a boundary point of an edge keep
at least one half of the logarithmic distance.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal Pointwise

namespace InverseConstants

variable {K L P : Set Plane} {ι : Type} {u : ι → Dir} {c z : ι → ℝ} {a k r t ε τ s q κ : ℝ}

/-- A point in the relative interior of an edge. -/
lemma IsPolygon.exists_edge_point (h : IsPolygon u c) (i : ι) :
    ∃ y ∈ wulff u c, proj (u i) y = Real.exp (c i) ∧ ∀ j, j ≠ i → proj (u j) y < Real.exp (c j) := by
  obtain ⟨x, hx, hi⟩ := h.edge i
  have hp : 0 < proj (u i) x := (Real.exp_pos _).trans hi
  have h0 : 0 < Real.exp (c i) / proj (u i) x := by positivity
  have h1 : Real.exp (c i) / proj (u i) x < 1 := (div_lt_one hp).2 hi
  have e : proj (u i) ((Real.exp (c i) / proj (u i) x) • x) = Real.exp (c i) := by
    rw [proj_smul, abs_of_pos h0]; field_simp
  have f : ∀ j, j ≠ i → proj (u j) ((Real.exp (c i) / proj (u i) x) • x) < Real.exp (c j) := fun j hj => by
    rw [proj_smul, abs_of_pos h0]
    have := hx j hj
    have := Real.exp_pos (c j)
    nlinarith [proj_nonneg (u j) x]
  refine ⟨_, fun j => ?_, e, f⟩
  by_cases hj : j = i
  · rw [hj]; exact e.le
  · exact (f j hj).le

/-- The edge point moves with the polygon. -/
lemma eventually_edge_point [Finite ι] {i : ι} {y : Plane} (e : proj (u i) y = Real.exp (c i))
    (f : ∀ j, j ≠ i → proj (u j) y < Real.exp (c j)) (z : ι → ℝ) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), Real.exp (ε * z i) • y ∈ wulff u fun j => c j + ε * z j := by
  refine eventually_all.2 fun j => ?_
  by_cases hj : j = i
  · subst hj
    refine Eventually.of_forall fun ε => ?_
    rw [proj_smul, abs_of_pos (Real.exp_pos _), e, ← Real.exp_add, add_comm]
  · have h1 : ContinuousAt (fun ε : ℝ => Real.exp (ε * z i) * proj (u j) y) 0 := by fun_prop
    have h2 : ContinuousAt (fun ε : ℝ => Real.exp (c j + ε * z j)) 0 := by fun_prop
    filter_upwards [h1.eventually_lt h2 (by simpa using f j hj)] with ε hε
    rw [proj_smul, abs_of_pos (Real.exp_pos _)]; exact hε.le

/-- The support number of the slice in the direction of a boundary point. -/
lemma IsBody.le_supp_sliceBody (hK : IsBody K) (hr : 0 < r) (hb : Metric.closedBall 0 r ⊆ K) {d y : Plane} (hd : ‖d‖ ≤ r)
    (hy : y ∈ K) {θ : Dir} (hθ : proj θ y = supp K θ) (h0 : 0 ≤ τ) (h1 : τ ≤ 1) (hdy : ‖τ • y - d‖ ≤ τ * r) :
    supp K θ - proj θ d / 2 ≤ supp (sliceBody K d) θ := by
  have hyd : y - d ∈ K := by
    rcases h0.eq_or_lt with rfl | h0
    · have : d = 0 := by simpa using hdy
      rwa [this, sub_zero]
    · have hb' : τ⁻¹ • (τ • y - d) ∈ K := hb (by
        rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg h0.le, inv_mul_le_iff₀ h0]; exact hdy)
      have := hK.convex hy hb' (sub_nonneg.2 h1) h0.le (by ring)
      convert this using 1
      rw [smul_inv_smul₀ h0.ne']; module
  have hx : y - (1 / 2 : ℝ) • d ∈ sliceBody K d := by
    constructor
    · simpa using hy
    · convert hyd using 1; module
  refine le_trans ?_ ((hK.isBody_sliceBody hr hb hd).proj_le_supp hx θ)
  have h := proj_add_le θ (y - (1 / 2 : ℝ) • d) ((1 / 2 : ℝ) • d)
  rw [sub_add_cancel, proj_smul, abs_of_pos (by norm_num), hθ] at h
  linarith

/-- The slices keep the ratio of the support numbers up to a factor close to one. -/
lemma IsBody.round_sliceBody (hK : IsBody K) (hr : 0 < r) (hb : Metric.closedBall 0 r ⊆ K) {d : Plane} (hd : ‖d‖ ≤ r)
    (hκ : 0 ≤ κ) (h : Round κ K) : Round ((1 - ‖d‖ / r) * κ) (sliceBody K d) := by
  intro θ φ
  have hS := hK.isBody_sliceBody hr hb hd
  have hl : 0 ≤ 1 - ‖d‖ / r := sub_nonneg.2 ((div_le_one hr).2 hd)
  have h1 : supp (sliceBody K d) θ ≤ supp K θ := (hK.supp_sliceBody_le hr hb hd θ).trans (by linarith [proj_nonneg θ d])
  have h2 : (1 - ‖d‖ / r) * supp K φ ≤ supp (sliceBody K d) φ := by
    obtain ⟨y, hy, hyφ⟩ := hK.exists_supp_eq φ
    have mem : ∀ v : Plane, ‖v‖ ≤ ‖d‖ → (1 - ‖d‖ / r) • y + v ∈ K := fun v hv => by
      rcases (norm_nonneg d).eq_or_lt with h0 | h0
      · have : v = 0 := by rw [← norm_le_zero_iff, h0]; exact hv
        rw [this, ← h0]; simpa using hy
      · have hv' : (r / ‖d‖) • v ∈ K := hb (by
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div, div_le_iff₀ h0]
          gcongr)
        have := hK.convex hy hv' hl (show 0 ≤ ‖d‖ / r by positivity) (by ring)
        convert this using 2
        rw [smul_smul]; field_simp; simp
    have hx : (1 - ‖d‖ / r) • y ∈ sliceBody K d := by
      have hn : ‖(1 / 2 : ℝ) • d‖ ≤ ‖d‖ := by rw [norm_smul]; norm_num; linarith [norm_nonneg d]
      refine ⟨mem _ hn, ?_⟩
      rw [sub_eq_add_neg]; exact mem _ (by rwa [norm_neg])
    have := hS.proj_le_supp hx φ
    rwa [proj_smul, abs_of_nonneg hl, hyφ] at this
  calc (1 - ‖d‖ / r) * κ * supp (sliceBody K d) θ ≤ (1 - ‖d‖ / r) * κ * supp K θ := by gcongr
    _ = (1 - ‖d‖ / r) * (κ * supp K θ) := by ring
    _ ≤ (1 - ‖d‖ / r) * supp K φ := mul_le_mul_of_nonneg_left (h θ φ) hl
    _ ≤ _ := h2

lemma subset_exp_smul_of_supp_le (hK : IsBody K) (hL : IsBody L) (h : ∀ θ, supp K θ ≤ Real.exp s * supp L θ) :
    K ⊆ Real.exp s • L := by
  conv_rhs => rw [← hL.wulff_logSupp]
  rw [smul_wulff]
  intro x hx θ
  rw [Real.exp_add, hL.exp_logSupp, mul_comm]
  exact (hK.proj_le_supp hx θ).trans (h θ)

/-- The slices keep at least one half of the distance. -/
lemma le_logDist_sliceBody (hK : IsBody K) (hL : IsBody L) (hr : 0 < r) (hb : Metric.closedBall 0 r ⊆ K)
    (hb' : Metric.closedBall 0 r ⊆ L) (hε : 0 < ε) (hε1 : ε ≤ 1 / 8) (h1 : K ⊆ Real.exp (2 * ε) • L)
    (h2 : L ⊆ Real.exp (2 * ε) • K) (hV : (volume L).toReal ≤ (volume K).toReal) {θ : Dir}
    (hθ : Real.exp (2 * ε) * supp K θ ≤ supp L θ) {d : Plane} (hd : 68 * ‖d‖ ≤ r)
    (hdθ : supp L θ - proj θ d / 2 ≤ supp (sliceBody L d) θ) :
    ε / 2 ≤ logDist (sliceBody K d) (sliceBody L d) := by
  have hd' : ‖d‖ ≤ r := by linarith [norm_nonneg d]
  have sK := hK.isBody_sliceBody hr hb hd'
  have sL := hL.isBody_sliceBody hr hb' hd'
  by_contra! hcon
  have e2 : 1 ≤ Real.exp (2 * ε) := Real.one_le_exp (by linarith)
  have top : 2 * ε ≤ logSupp (sliceBody L d) θ - logSupp (sliceBody K d) θ := by
    have u1 := hK.supp_sliceBody_le hr hb hd' θ
    have pd := proj_nonneg θ d
    have : Real.exp (2 * ε) * supp (sliceBody K d) θ ≤ supp (sliceBody L d) θ := by nlinarith [Real.exp_pos (2 * ε)]
    rw [← sK.exp_logSupp, ← sL.exp_logSupp, ← Real.exp_add, Real.exp_le_exp] at this
    linarith
  have all : ∀ φ, supp (sliceBody K d) φ ≤ Real.exp (-ε) * supp (sliceBody L d) φ := fun φ => by
    have := le_halfOsc_dir (sL.continuous_logSupp.sub sK.continuous_logSupp) θ φ
    simp only [Pi.sub_apply] at this
    change _ ≤ logDist (sliceBody K d) (sliceBody L d) at this
    rw [← sK.exp_logSupp, ← sL.exp_logSupp, ← Real.exp_add, Real.exp_le_exp]
    linarith
  have vol := sL.volume_le_of_subset (subset_exp_smul_of_supp_le sK sL all)
  rw [hK.volume_sliceBody, hL.volume_sliceBody, hK.covR_eq, hL.covR_eq] at vol
  have vK := hK.volume_toReal_pos
  have r1 := hK.relLoss_le_of_subset hL (by linarith) h1 h2 d (ρ := 1) zero_le_one
  rw [one_smul, max_self, mul_one] at r1
  have r2 := hL.relLoss_le hr hb' hd'
  have r0 := hL.relLoss_nonneg d
  have r3 : relLoss L d ≤ 1 / 34 := r2.trans (by rw [div_mul_eq_mul_div, div_le_iff₀ hr]; linarith)
  have E := Real.exp_pos (2 * -ε)
  have v1 : 1 - relLoss K d ≤ Real.exp (2 * -ε) * (1 - relLoss L d) := by
    refine le_of_mul_le_mul_left ?_ vK
    calc _ ≤ _ := vol
      _ ≤ Real.exp (2 * -ε) * ((volume K).toReal * (1 - relLoss L d)) := by gcongr; linarith
      _ = _ := by ring
  have x1 : Real.exp (4 * (2 * ε)) - 1 ≤ 16 * ε := by
    have := Real.abs_exp_sub_one_le (x := 4 * (2 * ε)) (by rw [abs_of_pos (by linarith)]; linarith)
    rw [abs_of_pos (show 0 < 4 * (2 * ε) by linarith)] at this
    linarith [le_abs_self (Real.exp (4 * (2 * ε)) - 1)]
  have x2 : ε ≤ 1 - Real.exp (2 * -ε) := by
    have h3 := Real.add_one_le_exp (2 * ε)
    have h4 : Real.exp (2 * ε) * Real.exp (2 * -ε) = 1 := by rw [← Real.exp_add]; simp
    nlinarith
  have x3 : Real.exp (4 * (2 * ε)) * relLoss L d ≤ relLoss L d + 16 * ε * (1 / 34) := by nlinarith
  nlinarith

end InverseConstants
