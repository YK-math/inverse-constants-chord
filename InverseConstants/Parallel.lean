/-
Copyright (c) 2026 YK-math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: YK-math
-/
module

public import InverseConstants.VarianceLower

@[expose] public section

/-!
# A small second variation of the area forces a parallelogram

If the second variation of the area in the direction `z` is small, then the polygon is close to the parallelogram of
the two edges that carry the largest and the smallest velocity, and the velocity is close to the velocity of the
one-parameter group of linear maps that preserves the directions of the sides. Both statements hold for each edge.
-/

open Set Filter Topology MeasureTheory Matrix

namespace InverseConstants

variable {ι : Type} [Fintype ι] [DecidableEq ι] {u : ι → Dir} {α : ι → ℝ} {c : ι → ℝ}

/-- The linear form that is `1` on the edge `k`. -/
noncomputable def nform (α c : ι → ℝ) (k : ι) (x : Plane) : ℝ :=
  (x 0 * Real.cos (α k) + x 1 * Real.sin (α k)) / Real.exp (c k)

/-- The first coordinate of the form `k` with respect to the forms `i` and `j`. -/
noncomputable def coefP (α c : ι → ℝ) (i j k : ι) : ℝ :=
  Real.sin (α k - α j) * Real.exp (c i) / (Real.sin (α i - α j) * Real.exp (c k))

/-- The second coordinate of the form `k` with respect to the forms `i` and `j`. -/
noncomputable def coefQ (α c : ι → ℝ) (i j k : ι) : ℝ :=
  Real.sin (α i - α k) * Real.exp (c j) / (Real.sin (α i - α j) * Real.exp (c k))

omit [Fintype ι] [DecidableEq ι] in
lemma nform_eq {i j : ι} (h : Real.sin (α i - α j) ≠ 0) (k : ι) (x : Plane) :
    nform α c k x = coefP α c i j k * nform α c i x + coefQ α c i j k * nform α c j x := by
  have hi := Real.exp_ne_zero (c i)
  have hj := Real.exp_ne_zero (c j)
  have hk := Real.exp_ne_zero (c k)
  have h1 : Real.cos (α k) * Real.sin (α i - α j) =
      Real.sin (α k - α j) * Real.cos (α i) + Real.sin (α i - α k) * Real.cos (α j) := by
    simp only [Real.sin_sub]; ring
  have h2 : Real.sin (α k) * Real.sin (α i - α j) =
      Real.sin (α k - α j) * Real.sin (α i) + Real.sin (α i - α k) * Real.sin (α j) := by
    simp only [Real.sin_sub]; ring
  rw [nform, nform, nform, coefP, coefQ]
  field_simp
  linear_combination x 0 * h1 + x 1 * h2

omit [Fintype ι] [DecidableEq ι] in
lemma abs_nform (hα : ∀ k, (α k : Dir) = u k) (k : ι) (x : Plane) :
    |nform α c k x| = proj (u k) x / Real.exp (c k) := by
  rw [nform, abs_div, abs_of_pos (Real.exp_pos _), ← hα, proj_coe]

omit [Fintype ι] [DecidableEq ι] in
lemma mem_wulff_nform (hα : ∀ k, (α k : Dir) = u k) {x : Plane} : x ∈ wulff u c ↔ ∀ k, |nform α c k x| ≤ 1 := by
  rw [mem_wulff]
  refine forall_congr' fun k => ?_
  rw [abs_nform hα, div_le_one (Real.exp_pos _)]

omit [Fintype ι] [DecidableEq ι] in
/-- The area kernel of the edge `k` is almost the combination of the area kernels of the edges `i` and `j`. -/
lemma areaKer_combination {i j : ι} (h : Real.sin (α i - α j) ≠ 0) (hE : 0 ≤ chordInt 1 (wulff u c)) (k l : ι) :
    areaKer α u c l k ≤ |coefP α c i j k| * areaKer α u c l i + |coefQ α c i j k| * areaKer α u c l j ∧
    |coefP α c i j k| * areaKer α u c l i + |coefQ α c i j k| * areaKer α u c l j ≤ areaKer α u c l k +
      2 * (|coefP α c i j k| + |coefQ α c i j k|) * min (areaKer α u c l i) (areaKer α u c l j) := by
  have hi := Real.exp_pos (c i)
  have hj := Real.exp_pos (c j)
  have hk := Real.exp_pos (c k)
  have hl := Real.exp_pos (c l)
  have hp := Real.pi_pos
  set E := chordInt 1 (wulff u c) with hEd
  set f : ι → ℝ := fun m => Real.sin (α l - α m) * E / (2 * Real.pi * Real.exp (c l) * Real.exp (c m)) with hf
  have e : ∀ m, areaKer α u c l m = |f m| := fun m => by
    have : 0 < Real.exp (c m) := Real.exp_pos _
    rw [hf, areaKer]
    simp only
    rw [abs_div, abs_mul, abs_of_nonneg hE, abs_of_pos (by positivity : 0 < 2 * Real.pi * Real.exp (c l) * Real.exp (c m))]
  have hs : Real.sin (α l - α k) * Real.sin (α i - α j) =
      Real.sin (α k - α j) * Real.sin (α l - α i) + Real.sin (α i - α k) * Real.sin (α l - α j) := by
    simp only [Real.sin_sub]; ring
  have hc : f k = coefP α c i j k * f i + coefQ α c i j k * f j := by
    rw [hf, coefP, coefQ]
    field_simp
    linear_combination E * hs
  rw [e, e, e, hc, ← abs_mul, ← abs_mul]
  set A := coefP α c i j k * f i with hA
  set B := coefQ α c i j k * f j with hB
  refine ⟨abs_add_le _ _, ?_⟩
  have h1 : |A| + |B| ≤ |A + B| + 2 * min |A| |B| := by
    rcases min_cases |A| |B| with ⟨m, -⟩ | ⟨m, -⟩ <;> rw [m]
    · have := abs_sub_abs_le_abs_sub (A + B) A
      have h3 := abs_add_le (A + B) (-A)
      rw [abs_neg, show A + B + -A = B by ring] at h3; linarith
    · have h3 := abs_add_le (A + B) (-B)
      rw [abs_neg, show A + B + -B = A by ring] at h3; linarith
  have h2 : min |A| |B| ≤ (|coefP α c i j k| + |coefQ α c i j k|) * min |f i| |f j| := by
    have p0 := abs_nonneg (coefP α c i j k)
    have q0 := abs_nonneg (coefQ α c i j k)
    rcases min_cases |f i| |f j| with ⟨m, -⟩ | ⟨m, -⟩ <;> rw [m]
    · refine (min_le_left _ _).trans ?_
      rw [hA, abs_mul]; nlinarith [abs_nonneg (f i)]
    · refine (min_le_right _ _).trans ?_
      rw [hB, abs_mul]; nlinarith [abs_nonneg (f j)]
  linarith

/-- The image of the gradient under the area kernel is controlled by the second variation. -/
lemma abs_areaKer_hess_le (hBM : ∀ q ∈ Icc (1 : ℝ) 3, LogBrunnMinkowski q) (hP : IsPolygon u c)
    (hα : ∀ k, (α k : Dir) = u k) (z : ι → ℝ) (k : ι) :
    |∑ i, areaKer α u c i k * (hess areaFun u c *ᵥ z) i| ≤ √(2 * curv areaFun u c z) := by
  have H := logFunctional_logChord (ExpLaw.single expOne) hBM
  have w0 := H.weight_nonneg hP
  set a : ι → ℝ := fun i => areaKer α u c i k with ha
  have ha2 : a ⬝ᵥ hess areaFun u c *ᵥ a ≤ 2 := by
    have h := areaKer_balance hBM hP hα a k
    have h1 : ∑ j, weight areaFun u c j * a j = 1 := by
      rw [← sum_areaKer hP hα k]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    have h2 : 0 ≤ ∑ i, areaKer α u c i k * weight areaFun u c i * a i := Finset.sum_nonneg fun i _ => by
      have := mul_nonneg (w0 i) (mul_self_nonneg (a i))
      rw [ha] at this ⊢; simp only at this ⊢; linarith
    rw [h1, show a k = 0 from areaKer_self k] at h
    change ∑ i, a i * _ ≤ 2
    linarith
  have hcs := sq_dotProduct_mulVec_le (H.hess_posSemidef hP) a z
  rw [← H.curv_eq hP z] at hcs
  refine Real.abs_le_sqrt (hcs.trans ?_)
  exact mul_le_mul_of_nonneg_right ha2 (H.curv_nonneg hP z)

/-- **Stability of the parallelograms, edge by edge.** -/
theorem exists_parallel (hBM : ∀ q ∈ Icc (1 : ℝ) 3, LogBrunnMinkowski q) (hP : IsPolygon u c)
    (hα : ∀ k, (α k : Dir) = u k) {z : ι → ℝ} (hz : halfOsc z = 1) {s : ℝ} (hs : √(2 * curv areaFun u c z) ≤ s)
    (hs1 : 8 * s ≤ 1) :
    ∃ i j, Real.sin (α i - α j) ≠ 0 ∧ z i - z j = 2 ∧ (∀ k, z k ≤ z i) ∧ (∀ k, z j ≤ z k) ∧
      ∀ k, 1 ≤ |coefP α c i j k| + |coefQ α c i j k| ∧ |coefP α c i j k| + |coefQ α c i j k| ≤ 1 + 8 * s ∧
        |z k - (z i + z j) / 2 - (|coefP α c i j k| - |coefQ α c i j k|)| ≤ 14 * s := by
  have H := logFunctional_logChord (ExpLaw.single expOne) hBM
  have hne : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp [halfOsc] at hz
  obtain ⟨i, j, hi, hj, hij⟩ := exists_halfOsc_eq z
  have h2 : z i - z j = 2 := by linarith
  have hne : i ≠ j := by rintro rfl; norm_num at h2
  have hsin : Real.sin (α i - α j) ≠ 0 := fun h0 => hne (hP.injective (by
    obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 h0
    rw [← hα, ← hα, ← sub_eq_zero, ← QuotientAddGroup.mk_sub, ← hn]
    exact (QuotientAddGroup.eq_zero_iff _).2 ⟨n, by simp⟩))
  refine ⟨i, j, hsin, h2, hi, hj, fun k => ?_⟩
  have hE := (chordInt_one_pos hP).le
  set w := weight areaFun u c with hw
  have w0 : ∀ l, 0 ≤ w l := H.weight_nonneg hP
  set y : ι → ℝ := fun l => z l - (z i + z j) / 2 with hy
  have y1 : ∀ l, |y l| ≤ 1 := fun l => by
    have := hi l; have := hj l
    rw [abs_le]; constructor <;> simp only [hy] <;> linarith
  have yi : y i = 1 := by simp only [hy]; linarith
  have yj : y j = -1 := by simp only [hy]; linarith
  have hyz : hess areaFun u c *ᵥ y = hess areaFun u c *ᵥ z := by
    have : y = z - ((z i + z j) / 2) • fun _ => (1 : ℝ) := by funext l; simp [hy]
    rw [this, mulVec_sub, mulVec_smul, H.hess_one hP, smul_zero, sub_zero]
  set M := 2 * ∑ l, w l * y l with hM
  set e : ι → ℝ := fun m => ∑ l, areaKer α u c l m * (hess areaFun u c *ᵥ z) l with he
  set T : ι → ℝ := fun m => ∑ l, areaKer α u c l m * w l * y l with hT
  have he1 : ∀ m, |e m| ≤ s := fun m => (abs_areaKer_hess_le hBM hP hα z m).trans hs
  have hb : ∀ m, y m = M - e m - T m := fun m => by
    have := areaKer_balance hBM hP hα y m
    rwa [hyz] at this
  have A0 : ∀ l m, 0 ≤ areaKer α u c l m := fun l m => by unfold areaKer; positivity
  have hA1 : ∀ m, ∑ l, areaKer α u c l m * w l = 1 := fun m => sum_areaKer hP hα m
  have hT1 : ∀ m, |T m| ≤ 1 := fun m => by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [← hA1 m]
    refine Finset.sum_le_sum fun l _ => ?_
    have h0 := mul_nonneg (A0 l m) (w0 l)
    rw [abs_mul, abs_of_nonneg h0]
    exact mul_le_of_le_one_right h0 (y1 l)
  have bi := hb i; have bj := hb j
  rw [yi] at bi; rw [yj] at bj
  have ei := abs_le.1 (he1 i); have ej := abs_le.1 (he1 j); have ek := abs_le.1 (he1 k)
  have ti := abs_le.1 (hT1 i); have tj := abs_le.1 (hT1 j)
  have m1 : -s ≤ M := by linarith
  have m2 : M ≤ s := by linarith
  have ti2 : T i ≤ -1 + 2 * s := by linarith
  have tj2 : 1 - 2 * s ≤ T j := by linarith
  have hmin : ∑ l, w l * min (areaKer α u c l i) (areaKer α u c l j) ≤ 2 * s := by
    have : ∑ l, 2 * (w l * min (areaKer α u c l i) (areaKer α u c l j)) ≤
        ∑ l, (areaKer α u c l i * w l + areaKer α u c l i * w l * y l + (areaKer α u c l j * w l - areaKer α u c l j * w l * y l)) :=
      Finset.sum_le_sum fun l _ => by
        have hyl := abs_le.1 (y1 l)
        have h3 := mul_le_mul_of_nonneg_right (min_le_left (areaKer α u c l i) (areaKer α u c l j))
          (by linarith : 0 ≤ 1 + y l)
        have h4 := mul_le_mul_of_nonneg_right (min_le_right (areaKer α u c l i) (areaKer α u c l j))
          (by linarith : 0 ≤ 1 - y l)
        have h5 := mul_le_mul_of_nonneg_left (add_le_add h3 h4) (w0 l)
        linarith
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib, hA1, hA1] at this
    change _ ≤ 1 + T i + (1 - T j) at this
    linarith
  set P := |coefP α c i j k| with hPd
  set Q := |coefQ α c i j k| with hQd
  have P0 : 0 ≤ P := abs_nonneg _
  have Q0 : 0 ≤ Q := abs_nonneg _
  have hc := areaKer_combination (u := u) (c := c) hsin hE k
  set r : ι → ℝ := fun l => P * areaKer α u c l i + Q * areaKer α u c l j - areaKer α u c l k with hr
  have r0 : ∀ l, 0 ≤ r l := fun l => by have := (hc l).1; simp only [hr]; linarith
  have rs : ∑ l, r l * w l = P + Q - 1 := by
    have e1 : ∀ l, r l * w l = P * (areaKer α u c l i * w l) + Q * (areaKer α u c l j * w l) - areaKer α u c l k * w l :=
      fun l => by simp only [hr]; ring
    rw [Finset.sum_congr rfl fun l _ => e1 l, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, hA1, hA1, hA1]; ring
  have rT : ∑ l, r l * w l * y l = P * T i + Q * T j - T k := by
    have e1 : ∀ l, r l * w l * y l = P * (areaKer α u c l i * w l * y l) + Q * (areaKer α u c l j * w l * y l) -
      areaKer α u c l k * w l * y l := fun l => by simp only [hr]; ring
    rw [Finset.sum_congr rfl fun l _ => e1 l, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum]
  have r1 : 0 ≤ P + Q - 1 := by rw [← rs]; exact Finset.sum_nonneg fun l _ => mul_nonneg (r0 l) (w0 l)
  have r2 : P + Q - 1 ≤ 2 * (P + Q) * (2 * s) := by
    rw [← rs]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hmin (by positivity))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ => ?_
    have h3 : r l ≤ 2 * (P + Q) * min (areaKer α u c l i) (areaKer α u c l j) := by
      have := (hc l).2; simp only [hr]; linarith
    have := mul_le_mul_of_nonneg_right h3 (w0 l)
    linarith
  have r3 : |∑ l, r l * w l * y l| ≤ P + Q - 1 := by
    rw [← rs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
    have h0 := mul_nonneg (r0 l) (w0 l)
    rw [abs_mul, abs_of_nonneg h0]
    exact mul_le_of_le_one_right h0 (y1 l)
  have s0 : 0 ≤ s := (Real.sqrt_nonneg _).trans hs
  have pq2 : P + Q ≤ 2 := by nlinarith
  have pq3 : P + Q ≤ 1 + 8 * s := by nlinarith
  refine ⟨by linarith, pq3, ?_⟩
  rw [rT] at r3
  have r4 := abs_le.1 r3
  have bk := hb k
  have k1 : P * T i ≤ P * (-1 + 2 * s) := mul_le_mul_of_nonneg_left ti2 P0
  have k2 : P * (-1) ≤ P * T i := mul_le_mul_of_nonneg_left ti.1 P0
  have k3 : Q * (1 - 2 * s) ≤ Q * T j := mul_le_mul_of_nonneg_left tj2 Q0
  have k4 : Q * T j ≤ Q * 1 := mul_le_mul_of_nonneg_left tj.2 Q0
  have k5 : (P + Q) * s ≤ 2 * s := mul_le_mul_of_nonneg_right pq2 s0
  have k6 : 0 ≤ P * s := by positivity
  have k7 : 0 ≤ Q * s := by positivity
  change |y k - _| ≤ _
  rw [abs_le]
  constructor <;> linarith

end InverseConstants
