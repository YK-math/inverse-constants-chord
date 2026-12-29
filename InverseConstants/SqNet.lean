/-
Copyright (c) 2026 YK-math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: YK-math
-/
module

public import InverseConstants.Flow

/-!
# Polygons close to a square

For a polygon close to the unit square, the sides of the intersections with the translates which are almost vertical and
the sides which are almost horizontal have weights bounded from below.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal Pointwise

namespace InverseConstants

variable {ι : Type} [Fintype ι] {u : ι → Dir} {α c z : ι → ℝ} {σ δ η μ r r₀ ρ h : ℝ}

/-- The normalized absolute value of the first coordinate of a normal. -/
noncomputable def cx (α c : ι → ℝ) (k : ι) : ℝ := |Real.cos (α k)| / (2 * Real.exp (c k))

/-- The normalized absolute value of the second coordinate of a normal. -/
noncomputable def cy (α c : ι → ℝ) (k : ι) : ℝ := |Real.sin (α k)| / (2 * Real.exp (c k))

/-- The polygon is close to the square with the sides of length one, and the velocities are close to `1` on the vertical
sides and to `-1` on the horizontal ones, up to a constant. -/
structure SqNet (α : ι → ℝ) (u : ι → Dir) (c z : ι → ℝ) (σ μ : ℝ) : Prop where
  net : IsNet α u c
  one_le : ∀ k, 1 ≤ cx α c k + cy α c k
  le : ∀ k, cx α c k + cy α c k ≤ 1 + σ
  vert : ∃ i, cx α c i = 1 ∧ Real.sin (α i) = 0
  hor : ∃ i, cy α c i = 1 ∧ Real.cos (α i) = 0
  vel : ∀ k, |z k - μ - (cx α c k - cy α c k)| ≤ 2 * σ

lemma proj_ang (H : IsNet α u c) (k : ι) (x : Plane) : proj (u k) x = |Real.cos (α k) * x 0 + Real.sin (α k) * x 1| := by
  rw [← H.ang k, proj_coe_eq]
  simp [unitVec, PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

lemma cx_nonneg (α c : ι → ℝ) (k : ι) : 0 ≤ cx α c k := by unfold cx; positivity
lemma cy_nonneg (α c : ι → ℝ) (k : ι) : 0 ≤ cy α c k := by unfold cy; positivity

lemma abs_cos_eq (α c : ι → ℝ) (k : ι) : |Real.cos (α k)| = cx α c k * (2 * Real.exp (c k)) := by unfold cx; field_simp
lemma abs_sin_eq (α c : ι → ℝ) (k : ι) : |Real.sin (α k)| = cy α c k * (2 * Real.exp (c k)) := by unfold cy; field_simp

lemma coords_std : Coords (fun x : Plane => (x 0, x 1)) fun p => !₂[p.1, p.2] :=
  ⟨measurePreserving_coords, by fun_prop, fun x => by ext i; fin_cases i <;> simp⟩

lemma coords_swap : Coords (fun x : Plane => (x 1, x 0)) fun p => !₂[p.2, p.1] :=
  ⟨(Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))).comp measurePreserving_coords, by fun_prop, fun x => by ext i; fin_cases i <;> simp⟩

/-- The normals which are almost horizontal. -/
noncomputable def vSides (α c : ι → ℝ) (δ : ℝ) : Finset ι := by classical exact Finset.univ.filter fun k => cy α c k ≤ δ

/-- The normals which are almost vertical. -/
noncomputable def hSides (α c : ι → ℝ) (δ : ℝ) : Finset ι := by classical exact Finset.univ.filter fun k => cx α c k ≤ δ

lemma mem_vSides {k : ι} : k ∈ vSides α c δ ↔ cy α c k ≤ δ := by simp [vSides]
lemma mem_hSides {k : ι} : k ∈ hSides α c δ ↔ cx α c k ≤ δ := by simp [hSides]

namespace SqNet

variable (S : SqNet α u c z σ μ)

include S

lemma proj_le (k : ι) (x : Plane) : proj (u k) x ≤ 2 * Real.exp (c k) * (cx α c k * |x 0| + cy α c k * |x 1|) := by
  rw [proj_ang S.net]
  refine (abs_add_le _ _).trans_eq ?_
  rw [abs_mul, abs_mul, abs_cos_eq α c, abs_sin_eq α c]; ring

lemma proj_shift_le (hh : 0 ≤ h) (k : ι) (r : ℝ) :
    proj (u k) ((2 * h) • rayP r) / 2 ≤ 2 * Real.exp (c k) * (h * (cx α c k * |r| + cy α c k)) := by
  have := S.proj_le k (rayP r)
  rw [proj_smul, abs_of_nonneg (by linarith)]
  simp only [rayP, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, abs_one, mul_one] at this ⊢
  nlinarith

/-- A sufficient condition for a point of the intersection. -/
lemma mem_cut (hh : 0 ≤ h) (k : ι) (x : Plane) (ho : CutOpen u c ((2 * h) • rayP r))
    (H : cx α c k * |x 0| + cy α c k * |x 1| + h * (cx α c k * |r| + cy α c k) ≤ 1 / 2) :
    proj (u k) x ≤ Real.exp (cutC u c ((2 * h) • rayP r) k) := by
  rw [ho.exp_cutC]
  have a1 := S.proj_le k x
  have a2 := S.proj_shift_le hh k r
  have e := Real.exp_pos (c k)
  nlinarith [mul_le_mul_of_nonneg_left H (show 0 ≤ 2 * Real.exp (c k) by positivity)]

lemma cutOpen (hh : 0 ≤ h) (H : ∀ k, h * (cx α c k * |r| + cy α c k) < 1 / 2) : CutOpen u c ((2 * h) • rayP r) := fun k => by
  refine (S.proj_shift_le hh k r).trans_lt ?_
  have e := Real.exp_pos (c k)
  nlinarith [mul_lt_mul_of_pos_left (H k) (show 0 < 2 * Real.exp (c k) by positivity)]

lemma cx_pos (hδ : δ ≤ 1 / 8) {k : ι} (hk : k ∈ vSides α c δ) : 7 / 8 ≤ cx α c k := by
  have := S.one_le k; have := mem_vSides.1 hk; linarith

lemma cy_pos (hδ : δ ≤ 1 / 8) {k : ι} (hk : k ∈ hSides α c δ) : 7 / 8 ≤ cy α c k := by
  have := S.one_le k; have := mem_hSides.1 hk; linarith

lemma cos_ne (hδ : δ ≤ 1 / 8) {k : ι} (hk : k ∈ vSides α c δ) : 0 < |Real.cos (α k)| := by
  have := S.cx_pos hδ hk; rw [abs_cos_eq α c]; positivity

lemma sin_ne (hδ : δ ≤ 1 / 8) {k : ι} (hk : k ∈ hSides α c δ) : 0 < |Real.sin (α k)| := by
  have := S.cy_pos hδ hk; rw [abs_sin_eq α c]; positivity

lemma proj_v (hδ : δ ≤ 1 / 8) {k : ι} (hk : k ∈ vSides α c δ) (x y : ℝ) :
    proj (u k) !₂[x, y] = |Real.cos (α k)| * |x + Real.sin (α k) / Real.cos (α k) * y| := by
  have := abs_pos.1 (S.cos_ne hδ hk)
  rw [proj_ang S.net, ← abs_mul]; congr 1; simp only [PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; field_simp

lemma proj_h (hδ : δ ≤ 1 / 8) {k : ι} (hk : k ∈ hSides α c δ) (x y : ℝ) :
    proj (u k) !₂[y, x] = |Real.sin (α k)| * |x + Real.cos (α k) / Real.sin (α k) * y| := by
  have := abs_pos.1 (S.sin_ne hδ hk)
  rw [proj_ang S.net, ← abs_mul]; congr 1; simp only [PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; field_simp; ring

lemma slope_v (hδ : δ ≤ 1 / 8) {k : ι} (hk : k ∈ vSides α c δ) : |Real.sin (α k) / Real.cos (α k)| ≤ 2 * δ := by
  have h1 := S.cx_pos hδ hk
  have h2 := mem_vSides.1 hk
  have h0 := cy_nonneg α c k
  rw [abs_div, abs_cos_eq α c, abs_sin_eq α c, mul_div_mul_right _ _ (by positivity), div_le_iff₀ (by linarith)]
  nlinarith

lemma slope_h (hδ : δ ≤ 1 / 8) {k : ι} (hk : k ∈ hSides α c δ) : |Real.cos (α k) / Real.sin (α k)| ≤ 2 * δ := by
  have h1 := S.cy_pos hδ hk
  have h2 := mem_hSides.1 hk
  have h0 := cx_nonneg α c k
  rw [abs_div, abs_cos_eq α c, abs_sin_eq α c, mul_div_mul_right _ _ (by positivity), div_le_iff₀ (by linarith)]
  nlinarith

/-- The constraint of a vertical side bounds the first coordinate. -/
lemma le_of_vert (hh : 0 ≤ h) (ho : CutOpen u c ((2 * h) • rayP r)) (hδ : 0 ≤ δ) {τ x y : ℝ}
    (H : ∀ k ∈ vSides α c δ, |x + Real.sin (α k) / Real.cos (α k) * y| ≤ Real.exp (cutC u c ((2 * h) • rayP r) k) / |Real.cos (α k)| + τ) :
    |x| ≤ 1 / 2 - h * |r| + τ := by
  obtain ⟨i, h1, h2⟩ := S.vert
  have hi : i ∈ vSides α c δ := mem_vSides.2 (by simp [cy, h2, hδ])
  have c1 : |Real.cos (α i)| = 1 := by
    have := Real.sin_sq_add_cos_sq (α i); rw [h2] at this
    rw [← Real.sqrt_sq_eq_abs, show Real.cos (α i) ^ 2 = 1 by linarith, Real.sqrt_one]
  have e1 : Real.exp (c i) = 1 / 2 := by
    have := abs_cos_eq α c i; rw [c1, h1] at this; linarith
  have := H i hi
  rw [h2, c1, ho.exp_cutC, e1, proj_ang S.net, h2] at this
  simp only [zero_div, zero_mul, add_zero, div_one, rayP, PiLp.smul_apply, PiLp.toLp_apply, Matrix.cons_val_zero, smul_eq_mul, abs_mul, c1, one_mul,
    abs_of_nonneg hh, abs_two] at this
  linarith

/-- The constraint of a horizontal side bounds the second coordinate. -/
lemma le_of_hor (hh : 0 ≤ h) (ho : CutOpen u c ((2 * h) • rayP r)) (hδ : 0 ≤ δ) {τ x y : ℝ}
    (H : ∀ k ∈ hSides α c δ, |x + Real.cos (α k) / Real.sin (α k) * y| ≤ Real.exp (cutC u c ((2 * h) • rayP r) k) / |Real.sin (α k)| + τ) :
    |x| ≤ 1 / 2 - h + τ := by
  obtain ⟨i, h1, h2⟩ := S.hor
  have hi : i ∈ hSides α c δ := mem_hSides.2 (by simp [cx, h2, hδ])
  have c1 : |Real.sin (α i)| = 1 := by
    have := Real.sin_sq_add_cos_sq (α i); rw [h2] at this
    rw [← Real.sqrt_sq_eq_abs, show Real.sin (α i) ^ 2 = 1 by linarith, Real.sqrt_one]
  have e1 : Real.exp (c i) = 1 / 2 := by
    have := abs_sin_eq α c i; rw [c1, h1] at this; linarith
  have := H i hi
  rw [h2, c1, ho.exp_cutC, e1, proj_ang S.net, h2] at this
  rw [show ((2 * h) • rayP r) 1 = 2 * h by simp [rayP], zero_div, zero_mul, zero_mul, zero_add, add_zero, abs_mul, c1, one_mul, abs_of_nonneg (by linarith : 0 ≤ 2 * h)] at this
  linarith

omit S in
/-- The weight of the vertical sides of an intersection. -/
noncomputable def _root_.InverseConstants.vSum (α : ι → ℝ) (u : ι → Dir) (c : ι → ℝ) (δ : ℝ) (d w : Plane) : ℝ :=
  ∑ k ∈ vSides α c δ, edgeLen α u (cutC u c d) k * proj (u k) w

omit S in
/-- The weight of the horizontal sides of an intersection. -/
noncomputable def _root_.InverseConstants.hSum (α : ι → ℝ) (u : ι → Dir) (c : ι → ℝ) (δ : ℝ) (d w : Plane) : ℝ :=
  ∑ k ∈ hSides α c δ, edgeLen α u (cutC u c d) k * proj (u k) w

lemma v_nonempty (hδ : 0 ≤ δ) : (vSides α c δ).Nonempty := by
  obtain ⟨i, -, h2⟩ := S.vert
  exact ⟨i, mem_vSides.2 (by simp [cy, h2, hδ])⟩

lemma h_nonempty (hδ : 0 ≤ δ) : (hSides α c δ).Nonempty := by
  obtain ⟨i, -, h2⟩ := S.hor
  exact ⟨i, mem_hSides.2 (by simp [cx, h2, hδ])⟩

lemma openI (hh : 0 ≤ h) (hhη : h ≤ 1 / 2 - η) (hη : 0 < η) (hσ : σ ≤ η) (hr : h * |r| ≤ 1 / 8) (hη8 : η ≤ 1 / 8) : CutOpen u c ((2 * h) • rayP r) :=
  S.cutOpen hh fun k => by
    have := S.le k; have := cx_nonneg α c k; have := cy_nonneg α c k
    have a1 : cx α c k * (h * |r|) ≤ cx α c k * (1 / 2 - η) := by gcongr; linarith
    have a2 : cy α c k * h ≤ cy α c k * (1 / 2 - η) := by gcongr
    nlinarith

/-- **The vertical sides for two directions.** -/
lemma v_pair (hh : 0 < h) (hhη : h ≤ 1 / 2 - η) (hη : 0 < η) (hη8 : η ≤ 1 / 8) (hδ : 0 < δ) (hδ8 : δ ≤ 1 / 8) (hσ : σ ≤ η * δ)
    (h1 : |r₀ + ρ| ≤ 1 / 4) (h2 : |r₀ - ρ| ≤ 1 / 4) :
    4 * (1 / 2 - η - h) * ρ ≤ vSum α u c δ ((2 * h) • rayP (r₀ + ρ)) (rayP (r₀ + ρ)) + vSum α u c δ ((2 * h) • rayP (r₀ - ρ)) (rayP (r₀ - ρ)) := by
  have σ1 : σ ≤ η := hσ.trans (mul_le_of_le_one_right hη.le (by linarith))
  have op : ∀ {r}, |r| ≤ 1 / 4 → CutOpen u c ((2 * h) • rayP r) := fun {r} hr =>
    S.openI hh.le hhη hη σ1 (by nlinarith [abs_nonneg r]) hη8
  have hin : ∀ {r}, |r| ≤ 1 / 4 → ∀ y ∈ Icc (-(1 / 2 - η - h)) (1 / 2 - η - h), !₂[(0 : ℝ), y] ∈ wulff u (cutC u c ((2 * h) • rayP r)) := fun {r} hr y hy k => by
    refine S.mem_cut hh.le k _ (op hr) ?_
    have := S.le k; have p1 := cx_nonneg α c k; have p2 := cy_nonneg α c k; have := S.one_le k
    have hy' : |y| ≤ 1 / 2 - η - h := abs_le.2 hy
    simp only [PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, abs_zero, mul_zero, zero_add]
    have a1 := mul_le_mul_of_nonneg_left hy' p2
    have a2 : cx α c k * (h * |r|) ≤ cx α c k * (1 / 8) := by gcongr; nlinarith [abs_nonneg r]
    nlinarith
  have ina : ∀ {r}, |r| ≤ 1 / 4 → Inactive u (fun p : ℝ × ℝ => !₂[p.1, p.2]) (vSides α c δ) (cutC u c ((2 * h) • rayP r)) (fun k => |Real.cos (α k)|)
      (fun k => Real.sin (α k) / Real.cos (α k)) (1 / 2 - η - h) := fun {r} hr => by
    refine ⟨η * δ / 4, by positivity, fun y hy x H k hk => S.mem_cut hh.le k _ (op hr) ?_⟩
    have hx := S.le_of_vert hh.le (op hr) hδ.le H
    have := S.le k; have p1 := cx_nonneg α c k; have p2 := cy_nonneg α c k
    have p3 : δ < cy α c k := by rwa [mem_vSides, not_le] at hk
    have hy' : |y| ≤ 1 / 2 - η - h := abs_le.2 hy
    simp only [PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    have a1 := mul_le_mul_of_nonneg_left hy' p2
    have a2 := mul_le_mul_of_nonneg_left hx p1
    have a3 : cx α c k * (η * δ / 4) ≤ 2 * (η * δ / 4) := by gcongr; nlinarith
    have a4 : δ * η ≤ cy α c k * η := by gcongr
    nlinarith
  have lev : ∀ {r}, |r| ≤ 1 / 4 → ∀ k ∈ vSides α c δ, Real.exp (cutC u c ((2 * h) • rayP r) k) / |Real.cos (α k)| =
      Real.exp (c k) / |Real.cos (α k)| - h * |r + Real.sin (α k) / Real.cos (α k)| := fun {r} hr k hk => by
    have := S.cos_ne hδ8 hk
    rw [(op hr).exp_cutC, proj_smul, abs_of_pos (by linarith), rayP, S.proj_v hδ8 hk, mul_one]; field_simp
  have F := flow_pair (A := fun k => |Real.cos (α k)|) (m := fun k => Real.sin (α k) / Real.cos (α k)) (h := h) (r₀ := r₀) (ρ := ρ) (b := 1 / 2 - η - h)
    (g := fun k => Real.exp (c k) / |Real.cos (α k)|) coords_std
    (S.net.congr (cutC u c ((2 * h) • rayP (r₀ + ρ)))) (S.net.congr (cutC u c ((2 * h) • rayP (r₀ - ρ)))) (S.v_nonempty hδ.le)
    (fun k hk => S.cos_ne hδ8 hk) (fun k hk p => S.proj_v hδ8 hk _ _) (by linarith) (hin h1) (hin h2) (ina h1) (ina h2) hh (lev h1) (lev h2)
  refine F.trans_eq ?_
  unfold vSum
  congr 1 <;> refine Finset.sum_congr rfl fun k hk => ?_ <;> rw [rayP, S.proj_v hδ8 hk, mul_one]

/-- The vertical sides for one direction. -/
lemma v_single (hh : 0 < h) (hh8 : h ≤ 1 / 16) (hδ : 0 < δ) (hδ8 : δ ≤ 1 / 8) (hσ : σ ≤ δ / 16) (hr : |r| ≤ 2) {l : ℝ} (hl : 0 ≤ l) (hlr : l + 2 * δ ≤ |r|) :
    l / 2 ≤ vSum α u c δ ((2 * h) • rayP r) (rayP r) := by
  have hr8 : h * |r| ≤ 1 / 8 := by nlinarith [abs_nonneg r]
  have op : CutOpen u c ((2 * h) • rayP r) := S.openI (η := 1 / 8) hh.le (by linarith) (by norm_num) (by linarith) hr8 le_rfl
  have F := flow_single (A := fun k => |Real.cos (α k)|) (m := fun k => Real.sin (α k) / Real.cos (α k)) (b := 1 / 4) (l := l)
    (v := fun k => |r + Real.sin (α k) / Real.cos (α k)|) coords_std (S.net.congr (cutC u c ((2 * h) • rayP r))) (S.v_nonempty hδ.le)
    (fun k hk => S.cos_ne hδ8 hk) (fun k hk p => S.proj_v hδ8 hk _ _) (by norm_num) (fun y hy k => ?_) ⟨δ / 32, by positivity, fun y hy x H k hk => ?_⟩ hl fun k hk => ?_
  · refine le_trans (by linarith) (F.trans_eq ?_)
    unfold vSum
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [rayP, S.proj_v hδ8 hk, mul_one]
  · refine S.mem_cut hh.le k _ op ?_
    have := S.le k; have p1 := cx_nonneg α c k; have p2 := cy_nonneg α c k
    have hy' : |y| ≤ 1 / 4 := abs_le.2 hy
    simp only [PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, abs_zero, mul_zero, zero_add]
    have a1 := mul_le_mul_of_nonneg_left hy' p2
    have a2 := mul_le_mul_of_nonneg_left hr8 p1
    have a3 := mul_le_mul_of_nonneg_left hh8 p2
    nlinarith
  · refine S.mem_cut hh.le k _ op ?_
    have hx := S.le_of_vert hh.le op hδ.le H
    have := S.le k; have p1 := cx_nonneg α c k; have p2 := cy_nonneg α c k
    have p3 : δ < cy α c k := by rwa [mem_vSides, not_le] at hk
    have hy' : |y| ≤ 1 / 4 := abs_le.2 hy
    simp only [PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    have a1 := mul_le_mul_of_nonneg_left hy' p2
    have a2 := mul_le_mul_of_nonneg_left hx p1
    have a3 := mul_le_mul_of_nonneg_left hh8 p2
    have a4 : cx α c k * (δ / 32) ≤ 2 * (δ / 32) := by gcongr; linarith
    nlinarith
  · have := abs_sub_abs_le_abs_sub r (-(Real.sin (α k) / Real.cos (α k)))
    rw [abs_neg, sub_neg_eq_add] at this
    linarith [S.slope_v hδ8 hk]

/-- The horizontal sides for one direction. -/
lemma h_single (hh : 0 < h) (hhη : h ≤ 1 / 2 - η) (hη : 0 < η) (hη8 : η ≤ 1 / 8) (hδ : 0 < δ) (hδ8 : δ ≤ 1 / 8) (hσ : σ ≤ δ / 16) (hση : σ ≤ η)
    (hr : |r| ≤ 2) (hr8 : h * |r| ≤ 1 / 8) : 1 / 4 ≤ hSum α u c δ ((2 * h) • rayP r) (rayP r) := by
  have op : CutOpen u c ((2 * h) • rayP r) := S.openI (η := η) hh.le hhη hη hση hr8 hη8
  have F := flow_single (A := fun k => |Real.sin (α k)|) (m := fun k => Real.cos (α k) / Real.sin (α k)) (b := 1 / 4) (l := 1 / 2)
    (v := fun k => |1 + Real.cos (α k) / Real.sin (α k) * r|) coords_swap (S.net.congr (cutC u c ((2 * h) • rayP r))) (S.h_nonempty hδ.le)
    (fun k hk => S.sin_ne hδ8 hk) (fun k hk p => S.proj_h hδ8 hk _ _) (by norm_num) (fun y hy k => ?_) ⟨δ / 32, by positivity, fun y hy x H k hk => ?_⟩ (by norm_num) fun k hk => ?_
  · refine le_trans (by norm_num) (F.trans_eq ?_)
    unfold hSum
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [rayP, S.proj_h hδ8 hk]
  · refine S.mem_cut hh.le k _ op ?_
    have := S.le k; have p1 := cx_nonneg α c k; have p2 := cy_nonneg α c k; have := S.one_le k
    have hy' : |y| ≤ 1 / 4 := abs_le.2 hy
    simp only [PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, abs_zero, mul_zero, add_zero]
    have a1 := mul_le_mul_of_nonneg_left hy' p1
    have a2 := mul_le_mul_of_nonneg_left hr8 p1
    have a3 := mul_le_mul_of_nonneg_left hhη p2
    nlinarith
  · refine S.mem_cut hh.le k _ op ?_
    have hx := S.le_of_hor hh.le op hδ.le H
    have := S.le k; have p1 := cx_nonneg α c k; have p2 := cy_nonneg α c k
    have p3 : δ < cx α c k := by rwa [mem_hSides, not_le] at hk
    have hy' : |y| ≤ 1 / 4 := abs_le.2 hy
    simp only [PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    have a1 := mul_le_mul_of_nonneg_left hy' p1
    have a2 := mul_le_mul_of_nonneg_left hx p2
    have a3 := mul_le_mul_of_nonneg_left hr8 p1
    have a4 : cy α c k * (δ / 32) ≤ 2 * (δ / 32) := by gcongr; linarith
    nlinarith
  · have a1 := S.slope_h hδ8 hk
    have a2 : |Real.cos (α k) / Real.sin (α k) * r| ≤ 1 / 2 := by
      rw [abs_mul]; nlinarith [abs_nonneg r, abs_nonneg (Real.cos (α k) / Real.sin (α k))]
    have := (abs_le.1 a2).1
    exact le_trans (by linarith) (le_abs_self _)

end SqNet

end InverseConstants
