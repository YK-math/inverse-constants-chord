/-
Copyright (c) 2026 YK-math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: YK-math
-/
module


public import InverseConstants.Parallel

/-!
# Polygons with small second variation of the area

A polygon with a small second variation of the area contains almost all of the parallelogram cut out by two of its normals. The error is
linear in the second variation, and the velocities of the two normals are almost extremal.
-/

@[expose] public section

open Set Filter Topology MeasureTheory Matrix

namespace InverseConstants

variable {ι : Type} [Fintype ι] [DecidableEq ι] {u : ι → Dir} {α : ι → ℝ} {c : ι → ℝ} {κ R μ : ℝ}

/-- The area kernel is bounded on polygons of bounded ratio. -/
lemma areaKer_le (hP : IsPolygon u c) (hκ : 0 < κ) (hr : Round κ (wulff u c)) (i j : ι) :
    areaKer α u c i j ≤ Real.pi / (2 * κ ^ 2) := by
  have hB := hP.isBody
  obtain ⟨θ₁, -, hmax, -, -⟩ := exists_extreme hB.continuous_supp
  set R := supp (wulff u c) θ₁ with hR
  have hR0 : 0 < R := hB.supp_pos _
  have hlow : ∀ φ, κ * R ≤ supp (wulff u c) φ := fun φ => hr θ₁ φ
  have hs : ∀ k, supp (wulff u c) (u k) = Real.exp (c k) := fun k => by rw [← hB.exp_logSupp, hP.logSupp_eq]
  have hlo : ∀ k, κ * R ≤ Real.exp (c k) := fun k => by rw [← hs]; exact hlow _
  set E := chordInt 1 (wulff u c) with hE
  have hE0 : 0 < E := chordInt_one_pos hP
  have hEle : E ≤ Real.pi ^ 2 * R ^ 2 := by
    rw [hE, hB.chordInt_one]
    have h1 : (volume (wulff u c)).toReal ≤ Real.pi * R ^ 2 := by
      refine (ENNReal.toReal_mono measure_closedBall_lt_top.ne (measure_mono (subset_closedBall hB hmax))).trans (le_of_eq ?_)
      rw [EuclideanSpace.volume_closedBall_fin_two]
      simp [ENNReal.toReal_ofReal hR0.le, Real.pi_pos.le, mul_comm]
    nlinarith [Real.pi_pos]
  have hp := Real.pi_pos
  have hi := hlo i; have hj := hlo j
  have hκR : 0 < κ * R := by positivity
  have h4 : (κ * R) * (κ * R) ≤ Real.exp (c i) * Real.exp (c j) := mul_le_mul hi hj hκR.le (Real.exp_pos _).le
  rw [areaKer, div_le_div_iff₀ (by positivity) (by positivity)]
  calc |Real.sin (α i - α j)| * E * (2 * κ ^ 2) ≤ 1 * (Real.pi ^ 2 * R ^ 2) * (2 * κ ^ 2) := by
        gcongr; exact Real.abs_sin_le_one _
    _ = Real.pi * (2 * Real.pi * ((κ * R) * (κ * R))) := by ring
    _ ≤ Real.pi * (2 * Real.pi * (Real.exp (c i) * Real.exp (c j))) := by gcongr
    _ = _ := by ring

omit [Fintype ι] [DecidableEq ι] in
/-- If the other forms are almost combinations of two forms, the polygon has a point almost as far as the diagonal of a rectangle. -/
lemma diagonal_le (hB : IsBody (wulff u c)) (hα : ∀ k, (α k : Dir) = u k) {i j : ι} (hs : Real.sin (α i - α j) ≠ 0) {m : ℝ} (hm : 0 < m)
    (h : ∀ k, |coefP α c i j k| + |coefQ α c i j k| ≤ m) (hR : ∀ φ, supp (wulff u c) φ ≤ R) :
    Real.exp (c i) ^ 2 + Real.exp (c j) ^ 2 ≤ (m * R) ^ 2 := by
  have h0 := hB.supp_pos (0 : Dir)
  have hR0 : 0 < R := h0.trans_le (hR _)
  set σ := Real.sin (α i - α j) with hσ
  set x : Plane := (Real.exp (c i) / σ) • !₂[-Real.sin (α j), Real.cos (α j)] with hx
  set y : Plane := (Real.exp (c j) / σ) • !₂[Real.sin (α i), -Real.cos (α i)] with hy
  have ei := Real.exp_pos (c i); have ej := Real.exp_pos (c j)
  have nxi : nform α c i x = 1 := by
    simp only [nform, hx, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [div_eq_one_iff_eq ei.ne']
    field_simp; rw [hσ, Real.sin_sub]; ring
  have nxj : nform α c j x = 0 := by
    simp only [nform, hx, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [div_eq_zero_iff]; left; ring
  have nyi : nform α c i y = 0 := by
    simp only [nform, hy, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [div_eq_zero_iff]; left; ring
  have nyj : nform α c j y = 1 := by
    simp only [nform, hy, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [div_eq_one_iff_eq ej.ne']
    field_simp; rw [hσ, Real.sin_sub]; ring
  have σ1 : σ ^ 2 ≤ 1 := by rw [hσ]; nlinarith [Real.sin_sq_add_cos_sq (α i - α j), sq_nonneg (Real.cos (α i - α j))]
  have σ0 : 0 < σ ^ 2 := by positivity
  have x1 : Real.exp (c i) ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [hx, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
    have : (Real.exp (c i) / σ * -Real.sin (α j)) ^ 2 + (Real.exp (c i) / σ * Real.cos (α j)) ^ 2 = Real.exp (c i) ^ 2 / σ ^ 2 := by
      field_simp; linarith [Real.sin_sq_add_cos_sq (α j)]
    rw [this]; exact le_div_self (by positivity) σ0 σ1
  have y1 : Real.exp (c j) ^ 2 ≤ ‖y‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [hy, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
    have : (Real.exp (c j) / σ * Real.sin (α i)) ^ 2 + (Real.exp (c j) / σ * -Real.cos (α i)) ^ 2 = Real.exp (c j) ^ 2 / σ ^ 2 := by
      field_simp; linarith [Real.sin_sq_add_cos_sq (α i)]
    rw [this]; exact le_div_self (by positivity) σ0 σ1
  have hball := subset_closedBall hB hR
  have key : ∀ v : Plane, |nform α c i v| = 1 → |nform α c j v| = 1 → ‖v‖ ≤ m * R := fun v h1 h2 => by
    have hv : m⁻¹ • v ∈ wulff u c := by
      rw [mem_wulff_nform hα]
      intro k
      have e : nform α c k (m⁻¹ • v) = m⁻¹ * nform α c k v := by
        simp only [nform, PiLp.smul_apply, smul_eq_mul]; ring
      rw [e, abs_mul, abs_of_pos (inv_pos.2 hm), inv_mul_le_one₀ hm, nform_eq hs k v]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, h1, h2, mul_one, mul_one]; exact h k
    have := hball hv
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_pos.2 hm).le, inv_mul_le_iff₀ hm] at this
    exact this
  have add : ∀ k (v w : Plane), nform α c k (v + w) = nform α c k v + nform α c k w := fun k v w => by
    simp only [nform, PiLp.add_apply]; ring
  have sub : ∀ k (v w : Plane), nform α c k (v - w) = nform α c k v - nform α c k w := fun k v w => by
    simp only [nform, PiLp.sub_apply]; ring
  have k1 := key (x + y) (by rw [add, nxi, nyi]; norm_num) (by rw [add, nxj, nyj]; norm_num)
  have k2 := key (x - y) (by rw [sub, nxi, nyi]; norm_num) (by rw [sub, nxj, nyj]; norm_num)
  have pl := parallelogram_law_with_norm ℝ x y
  have k3 := pow_le_pow_left₀ (norm_nonneg _) k1 2
  have k4 := pow_le_pow_left₀ (norm_nonneg _) k2 2
  nlinarith

/-- **Linear stability of the parallelograms.** -/
theorem exists_parallel_lin (hBM : ∀ q ∈ Icc (1 : ℝ) 3, LogBrunnMinkowski q) (hP : IsPolygon u c) (hκ : 0 < κ) (hr : Round κ (wulff u c))
    {z : ι → ℝ} (hz : halfOsc z = 1) {s A : ℝ} (hA : curv areaFun u c z ≤ A) (hs : √(2 * curv areaFun u c z) ≤ s)
    (hA1 : Real.pi / (2 * κ ^ 2) * A ≤ 1 / 64) (hs1 : s ≤ 1 / 48) (hR : ∀ φ, supp (wulff u c) φ ≤ R) :
    ∃ i j, (∀ k, z k ≤ z i + 1 / 4) ∧ (∀ k, z j - 1 / 4 ≤ z k) ∧
      Real.exp (c i) ^ 2 + Real.exp (c j) ^ 2 ≤ ((1 + 2 * (Real.pi / (2 * κ ^ 2) * A)) * R) ^ 2 := by
  have H := logFunctional_logChord (ExpLaw.single expOne) hBM
  choose α hα using fun i => QuotientAddGroup.mk_surjective (u i)
  replace hα : ∀ k, (α k : Dir) = u k := hα
  have hne : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp [halfOsc] at hz
  obtain ⟨a, b, ha, hb, hab⟩ := exists_halfOsc_eq z
  have h2 : z a - z b = 2 := by linarith
  have hnt : Nontrivial ι := ⟨a, b, by rintro rfl; norm_num at h2⟩
  obtain ⟨i, j, hij, hmin⟩ := exists_two_edges hBM hP hα hz
  have hsin : Real.sin (α i - α j) ≠ 0 := fun h0 => hij (hP.injective (by
    obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 h0
    rw [← hα, ← hα, ← sub_eq_zero, ← QuotientAddGroup.mk_sub, ← hn]
    exact (QuotientAddGroup.eq_zero_iff _).2 ⟨n, by simp⟩))
  have hp := Real.pi_pos
  set G := Real.pi / (2 * κ ^ 2) with hG
  have G0 : 0 < G := by positivity
  have C0 := H.curv_nonneg hP z
  have A0 : 0 ≤ A := le_trans C0 hA
  set m := G * A with hm
  have m0 : 0 ≤ m := by positivity
  have hE := (chordInt_one_pos hP).le
  set w := weight areaFun u c with hw
  have w0 : ∀ l, 0 ≤ w l := H.weight_nonneg hP
  have K0 : ∀ l m, 0 ≤ areaKer α u c l m := fun l m => by unfold areaKer; positivity
  have hmin' : 2 * ∑ l, w l * min (areaKer α u c l i) (areaKer α u c l j) ≤ m :=
    hmin.trans (mul_le_mul (areaKer_le hP hκ hr i j) hA C0 G0.le)
  set y : ι → ℝ := fun l => z l - (z a + z b) / 2 with hy
  have y1 : ∀ l, |y l| ≤ 1 := fun l => by
    have := ha l; have := hb l
    rw [abs_le]; constructor <;> simp only [hy] <;> linarith
  have ya : y a = 1 := by simp only [hy]; linarith
  have yb : y b = -1 := by simp only [hy]; linarith
  have hyz : hess areaFun u c *ᵥ y = hess areaFun u c *ᵥ z := by
    have : y = z - ((z a + z b) / 2) • fun _ => (1 : ℝ) := by funext l; simp [hy]
    rw [this, mulVec_sub, mulVec_smul, H.hess_one hP, smul_zero, sub_zero]
  set M := 2 * ∑ l, w l * y l with hM
  set e : ι → ℝ := fun m => ∑ l, areaKer α u c l m * (hess areaFun u c *ᵥ z) l with he
  set T : ι → ℝ := fun m => ∑ l, areaKer α u c l m * w l * y l with hT
  have he1 : ∀ m, |e m| ≤ s := fun m => (abs_areaKer_hess_le hBM hP hα z m).trans hs
  have hbal : ∀ m, y m = M - e m - T m := fun m => by
    have := areaKer_balance hBM hP hα y m
    rwa [hyz] at this
  have hA1' : ∀ m, ∑ l, areaKer α u c l m * w l = 1 := fun m => sum_areaKer hP hα m
  have hT1 : ∀ m, |T m| ≤ 1 := fun m => by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [← hA1' m]
    refine Finset.sum_le_sum fun l _ => ?_
    have h0 := mul_nonneg (K0 l m) (w0 l)
    rw [abs_mul, abs_of_nonneg h0]
    exact mul_le_of_le_one_right h0 (y1 l)
  have M3 : |M| ≤ 3 := by
    have h1 := hbal a; have h3 := abs_le.1 (he1 a); have h4 := abs_le.1 (hT1 a)
    rw [ya] at h1; rw [abs_le]; constructor <;> linarith
  have s0 : 0 ≤ s := (Real.sqrt_nonneg _).trans hs
  -- every form is almost a combination of the two
  have main : ∀ k, |coefP α c i j k| + |coefQ α c i j k| ≤ 1 + 2 * m ∧ 1 ≤ |coefP α c i j k| + |coefQ α c i j k| ∧
      |y k - (|coefP α c i j k| * y i + |coefQ α c i j k| * y j)| ≤ 8 * m + 4 * s := fun k => by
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
        ← Finset.mul_sum, hA1', hA1', hA1']; ring
    have rT : ∑ l, r l * w l * y l = P * T i + Q * T j - T k := by
      have e1 : ∀ l, r l * w l * y l = P * (areaKer α u c l i * w l * y l) + Q * (areaKer α u c l j * w l * y l) -
        areaKer α u c l k * w l * y l := fun l => by simp only [hr]; ring
      rw [Finset.sum_congr rfl fun l _ => e1 l, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum]
    have r1 : 0 ≤ P + Q - 1 := by rw [← rs]; exact Finset.sum_nonneg fun l _ => mul_nonneg (r0 l) (w0 l)
    have r2 : P + Q - 1 ≤ (P + Q) * m := by
      rw [← rs]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hmin' (by positivity))
      rw [Finset.mul_sum, Finset.mul_sum]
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
    have pq2 : P + Q ≤ 2 := by nlinarith
    have pq3 : P + Q ≤ 1 + 2 * m := by nlinarith
    refine ⟨pq3, by linarith, ?_⟩
    rw [rT] at r3
    have hk := hbal k; have hi := hbal i; have hj := hbal j
    have e0 : y k - (P * y i + Q * y j) = -((P + Q - 1) * M) - e k + P * e i + Q * e j + (P * T i + Q * T j - T k) := by
      rw [hk, hi, hj]; ring
    have b1 : |(P + Q - 1) * M| ≤ (P + Q - 1) * 3 := by rw [abs_mul, abs_of_nonneg r1]; gcongr
    have b2 : |P * e i| ≤ P * s := by rw [abs_mul, abs_of_nonneg P0]; exact mul_le_mul_of_nonneg_left (he1 i) P0
    have b3 : |Q * e j| ≤ Q * s := by rw [abs_mul, abs_of_nonneg Q0]; exact mul_le_mul_of_nonneg_left (he1 j) Q0
    have b4 : (P + Q) * s ≤ 2 * s := mul_le_mul_of_nonneg_right pq2 s0
    have c1 := abs_le.1 b1; have c2 := abs_le.1 b2; have c3 := abs_le.1 b3; have c4 := abs_le.1 (he1 k); have c5 := abs_le.1 r3
    rw [e0, abs_le]
    constructor <;> linarith
  -- the two velocities are almost extremal
  obtain ⟨pa, qa, da⟩ := main a
  obtain ⟨pb, qb, db⟩ := main b
  rw [ya] at da; rw [yb] at db
  have da' := abs_le.1 da; have db' := abs_le.1 db
  have yi := abs_le.1 (y1 i); have yj := abs_le.1 (y1 j)
  have E1 : 8 * m + 4 * s ≤ 5 / 24 := by linarith
  have hz' : ∀ k l, y k - y l = z k - z l := fun k l => by simp only [hy]; ring
  have up : ∀ {P Q p q : ℝ}, 0 ≤ P → 0 ≤ Q → P + Q ≤ 1 + 2 * m → 1 - (P * p + Q * q) ≤ 8 * m + 4 * s →
      3 / 4 ≤ max p q := fun {P Q p q} hP hQ h3 h4 => by
    by_contra h
    push Not at h
    have h5 := (le_max_left p q).trans h.le; have h6 := (le_max_right p q).trans h.le
    have h7 := mul_le_mul_of_nonneg_left h5 hP; have h8 := mul_le_mul_of_nonneg_left h6 hQ
    linarith
  have u1 := up (abs_nonneg _) (abs_nonneg _) pa da'.2
  have u2 := up (p := -y i) (q := -y j) (abs_nonneg _) (abs_nonneg _) pb (by linarith [db'.1])
  have dg := diagonal_le hP.isBody hα hsin (m := 1 + 2 * m) (by linarith) (fun k => (main k).1) hR
  have yk := fun k => abs_le.1 (y1 k)
  rcases le_max_iff.1 u1 with h1 | h1
  · have h3 : 3 / 4 ≤ -y j := (le_max_iff.1 u2).resolve_left (by linarith)
    exact ⟨i, j, fun k => by linarith [hz' k i, (yk k).2], fun k => by linarith [hz' k j, (yk k).1], dg⟩
  · have h3 : 3 / 4 ≤ -y i := (le_max_iff.1 u2).resolve_right (by linarith)
    exact ⟨j, i, fun k => by linarith [hz' k j, (yk k).2], fun k => by linarith [hz' k i, (yk k).1], by linarith⟩

end InverseConstants
