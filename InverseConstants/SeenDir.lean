/-
Copyright (c) 2026 YK-math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: YK-math
-/
module


public import InverseConstants.SeenEdge
public import InverseConstants.RayTrunc

/-!
# The directions in which an edge is seen from its opposite side
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal Pointwise

namespace InverseConstants

variable {ι : Type} [Fintype ι] {u : ι → Dir} {α c w : ι → ℝ} {k η ε ϱ s₀ : ℝ} {K : Set Plane} {X : Plane}

/-- The integral of the weight over a set of directions, in the inverse coordinate. -/
lemma integral_inv_sq {S : Set ℝ} (hS : MeasurableSet S) (h0 : (0 : ℝ) ∉ S) : ∫ r in Inv.inv ⁻¹' S, (r ^ 2)⁻¹ = (volume S).toReal := by
  have h0' : ∀ r ∈ Inv.inv ⁻¹' S, r ≠ (0 : ℝ) := fun r hr h => h0 (by rw [h] at hr; simpa using hr)
  have im : Inv.inv '' (Inv.inv ⁻¹' S) = S := image_preimage_eq S inv_surjective
  have := integral_image_eq_integral_abs_deriv_smul (s := Inv.inv ⁻¹' S) (f := Inv.inv) (f' := fun r : ℝ => -(r ^ 2)⁻¹) (measurable_inv hS)
    (fun r hr => (hasDerivAt_inv (h0' r hr)).hasDerivWithinAt) inv_injective.injOn (fun _ => (1 : ℝ))
  rw [im, setIntegral_const, smul_eq_mul, mul_one, measureReal_def] at this
  rw [this]
  refine setIntegral_congr_fun (measurable_inv hS) fun r _ => ?_
  simp only [smul_eq_mul, mul_one, abs_neg]
  rw [abs_of_nonneg (by positivity)]

lemma exists_seen_aux (hK : IsBody K) (hk : 0 < k) (hk1 : k ≤ 1) (ball : Metric.closedBall 0 k ⊆ K) (le : ∀ x ∈ K, ‖x‖ ≤ 1) (hX : X ∈ K)
    (hkX : k ≤ ‖X‖) (h0 : 0 ≤ X 0) (hϱ0 : 0 ≤ ϱ) (hϱ1 : ϱ ≤ 1) (hϱ : (!₂[0, ϱ * X 0] : Plane) ∈ K) (hη : 0 < η) (hη2 : η ≤ 1 / 2) :
    ∃ S : Set ℝ, MeasurableSet S ∧ (∀ v ∈ S, η ≤ |v| ∧ |v| ≤ 8 / k) ∧ 2 * ϱ - 4 * η ≤ (volume S).toReal ∧
      ∀ v ∈ S, ∃ σ x₀ : ℝ, (σ = 1 ∨ σ = -1) ∧ η * k / 4 ≤ x₀ ∧ Metric.closedBall (X - (σ * x₀) • rayP v⁻¹) (η * k) ⊆ K := by
  have nX := le X hX
  have sX : ‖X‖ ^ 2 = X 0 ^ 2 + X 1 ^ 2 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sq_sqrt (by positivity), Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  have q1 : ‖X‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg X) nX
  have a1 : |X 1| ≤ 1 := by rw [← sq_le_one_iff_abs_le_one]; nlinarith [sq_nonneg (X 0)]
  have a0 : X 0 ≤ 1 := by nlinarith [sq_nonneg (X 1)]
  have sgn : ∀ a : ℝ, ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ σ * |a| = a := fun a => by
    rcases abs_cases a with ⟨h, -⟩ | ⟨h, -⟩
    · exact ⟨1, Or.inl rfl, by rw [h, one_mul]⟩
    · exact ⟨-1, Or.inr rfl, by rw [h]; ring⟩
  rcases le_or_gt (k / 4) (X 0) with h | h
  · have X0 : 0 < X 0 := by linarith
    set m := X 1 / X 0 with hm
    set l := (1 - η) * ϱ with hl
    have l0 : 0 ≤ l := mul_nonneg (by linarith) hϱ0
    have l1 : l ≤ 1 := by rw [hl]; nlinarith
    have m1 : |m| ≤ 4 / k := by
      rw [hm, abs_div, abs_of_pos X0, div_le_div_iff₀ X0 hk]; nlinarith [abs_nonneg (X 1)]
    refine ⟨Icc (m - l) (m + l) \ Ioo (-η) η, measurableSet_Icc.diff measurableSet_Ioo, fun v hv => ⟨?_, ?_⟩, ?_, fun v hv => ?_⟩
    · by_contra hn; push Not at hn; exact hv.2 (abs_lt.1 hn)
    · have : |v - m| ≤ l := abs_le.2 ⟨by linarith [hv.1.1], by linarith [hv.1.2]⟩
      have h2 : |v| ≤ |v - m| + |m| := by simpa using abs_add_le (v - m) m
      have h3 : 4 / k + 1 ≤ 8 / k := by
        have : 1 ≤ 4 / k := by rw [le_div_iff₀ hk]; linarith
        have : 8 / k = 4 / k + 4 / k := by ring
        linarith
      linarith
    · have := le_measure_sdiff (μ := volume) (s₁ := Icc (m - l) (m + l)) (s₂ := Ioo (-η) η)
      rw [Real.volume_Icc, Real.volume_Ioo, ← ENNReal.ofReal_sub _ (by linarith)] at this
      have fin : volume (Icc (m - l) (m + l) \ Ioo (-η) η) ≠ ⊤ := ((measure_mono sdiff_subset).trans_lt (by simp)).ne
      have := (ENNReal.ofReal_le_iff_le_toReal fin).1 this
      refine le_trans ?_ this
      rw [hl]; nlinarith
    · obtain ⟨σ, hσ, e⟩ := sgn v
      have v0 : η ≤ |v| := by by_contra hn; push Not at hn; exact hv.2 (abs_lt.1 hn)
      have vne : v ≠ 0 := by rintro rfl; rw [abs_zero] at v0; linarith
      refine ⟨σ, X 0 * |v|, hσ, by nlinarith, fun q hq => ?_⟩
      have es : σ * (X 0 * |v|) = X 0 * v := by rw [mul_left_comm, e]
      rw [es, mem_closedBall_iff_norm] at hq
      set t := X 1 - X 0 * v with ht
      have t1 : |t| ≤ (1 - η) * (ϱ * X 0) := by
        have : |v - m| ≤ l := abs_le.2 ⟨by linarith [hv.1.1], by linarith [hv.1.2]⟩
        have e2 : t = -(X 0 * (v - m)) := by rw [ht, hm]; field_simp; ring
        rw [e2, abs_neg, abs_mul, abs_of_pos X0]
        calc _ ≤ X 0 * l := by gcongr
          _ = _ := by rw [hl]; ring
      have eT : X - (X 0 * v) • rayP v⁻¹ = !₂[0, t] := by
        ext i; fin_cases i
        · simp [rayP]; field_simp; ring
        · simp [rayP, ht]
      rw [eT] at hq
      have η1 : 0 < 1 - η := by linarith
      have p1 : (!₂[0, t / (1 - η)] : Plane) ∈ K := by
        have g1 : |t / (1 - η)| ≤ ϱ * X 0 := by rw [abs_div, abs_of_pos η1, div_le_iff₀ η1]; linarith
        rcases (mul_nonneg hϱ0 h0).eq_or_lt with h' | h'
        · rw [← h', abs_nonpos_iff] at g1
          rw [g1, show (!₂[0, 0] : Plane) = 0 by ext i; fin_cases i <;> simp]
          exact ball (by simp [hk.le])
        · have g2 := abs_le.1 g1
          have := hK.convex hϱ (hK.symm _ hϱ) (a := (1 + t / (1 - η) / (ϱ * X 0)) / 2) (b := (1 - t / (1 - η) / (ϱ * X 0)) / 2)
            (by have : -1 ≤ t / (1 - η) / (ϱ * X 0) := by rw [le_div_iff₀ h']; linarith
                linarith)
            (by have : t / (1 - η) / (ϱ * X 0) ≤ 1 := by rw [div_le_iff₀ h']; linarith
                linarith) (by ring)
          have ϱne : ϱ ≠ 0 := fun h => by rw [h, zero_mul] at h'; exact lt_irrefl _ h'
          convert this using 1
          ext i; fin_cases i
          · simp
          · simp; field_simp; ring
      have p2 : (η⁻¹ • (q - !₂[0, t]) : Plane) ∈ K := ball (by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hη), inv_mul_le_iff₀ hη]; exact hq)
      have := hK.convex p1 p2 η1.le hη.le (by ring)
      convert this using 1
      rw [smul_smul, mul_inv_cancel₀ hη.ne', one_smul]
      have : (1 - η) • (!₂[0, t / (1 - η)] : Plane) = !₂[0, t] := by
        ext i; fin_cases i
        · simp
        · simp; field_simp
      rw [this]; abel
  · have b1 : k / 2 ≤ |X 1| := by
      by_contra hn; push Not at hn
      have q2 := pow_lt_pow_left₀ hn (abs_nonneg _) two_ne_zero
      rw [sq_abs] at q2
      have q3 := pow_le_pow_left₀ hk.le hkX 2
      have q4 := pow_le_pow_left₀ h0 h.le 2
      nlinarith
    have k8 : 4 / k ≤ 8 / k := by gcongr; norm_num
    have k4 : 0 < 4 / k := by positivity
    refine ⟨Icc (4 / k) (8 / k), measurableSet_Icc, fun v hv => ?_, ?_, fun v hv => ?_⟩
    · rw [abs_of_pos (k4.trans_le hv.1)]
      refine ⟨?_, hv.2⟩
      have : 1 ≤ 4 / k := by rw [le_div_iff₀ hk]; linarith
      linarith [hv.1]
    · rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
      have : 4 ≤ 8 / k - 4 / k := by rw [← sub_div, le_div_iff₀ hk]; linarith
      linarith
    · obtain ⟨σ, hσ, e⟩ := sgn (X 1)
      have v0 := k4.trans_le hv.1
      refine ⟨σ, |X 1|, hσ, by nlinarith, fun q hq => ?_⟩
      rw [e, mem_closedBall_iff_norm] at hq
      have v1 : v⁻¹ ≤ k / 4 := by
        rw [inv_le_comm₀ v0 (by positivity)]
        exact le_trans (le_of_eq (by field_simp)) hv.1
      have eT : X - X 1 • rayP v⁻¹ = !₂[X 0 - X 1 * v⁻¹, 0] := by
        ext i; fin_cases i <;> simp [rayP]
      have nT : ‖X - X 1 • rayP v⁻¹‖ ≤ k / 2 := by
        rw [eT, EuclideanSpace.norm_eq, Fin.sum_univ_two]
        refine Real.sqrt_le_iff.2 ⟨by linarith, ?_⟩
        have : |X 0 - X 1 * v⁻¹| ≤ k / 2 := by
          refine (abs_sub _ _).trans ?_
          rw [abs_mul, abs_of_nonneg h0, abs_of_pos (inv_pos.2 v0)]
          have : |X 1| * v⁻¹ ≤ 1 * (k / 4) := mul_le_mul a1 v1 (by positivity) zero_le_one
          linarith
        simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [← sq_abs (X 0 - X 1 * v⁻¹)]
        have := pow_le_pow_left₀ (abs_nonneg _) this 2
        simpa using this
      refine ball (mem_closedBall_zero_iff.2 ?_)
      have := norm_add_le (q - (X - X 1 • rayP v⁻¹)) (X - X 1 • rayP v⁻¹)
      rw [sub_add_cancel] at this
      nlinarith

lemma neg_smul_symm (hK : IsBody K) {x : Plane} {a r : ℝ} {p : Plane} (h : Metric.closedBall (-x - a • p) r ⊆ K) :
    Metric.closedBall (x - (-a) • p) r ⊆ K := fun q hq => by
  have := h (show -q ∈ _ by
    rw [mem_closedBall_iff_norm] at hq ⊢
    rw [← norm_neg]; convert hq using 2; rw [neg_smul]; abel)
  simpa using hK.symm _ this

/-- **The directions in which a point of the boundary is seen from the inside.** -/
lemma exists_seen (hK : IsBody K) (hk : 0 < k) (hk1 : k ≤ 1) (ball : Metric.closedBall 0 k ⊆ K) (le : ∀ x ∈ K, ‖x‖ ≤ 1) (hX : X ∈ K)
    (hkX : k ≤ ‖X‖) (hϱ0 : 0 ≤ ϱ) (hϱ1 : ϱ ≤ 1) (hϱ : ∀ x ∈ K, (!₂[0, ϱ * x 0] : Plane) ∈ K) (hη : 0 < η) (hη2 : η ≤ 1 / 2) :
    ∃ S : Set ℝ, MeasurableSet S ∧ (∀ v ∈ S, η ≤ |v| ∧ |v| ≤ 8 / k) ∧ 2 * ϱ - 4 * η ≤ (volume S).toReal ∧
      ∀ v ∈ S, ∃ σ x₀ : ℝ, (σ = 1 ∨ σ = -1) ∧ η * k / 4 ≤ x₀ ∧ Metric.closedBall (X - (σ * x₀) • rayP v⁻¹) (η * k) ⊆ K := by
  rcases le_total 0 (X 0) with h | h
  · exact exists_seen_aux hK hk hk1 ball le hX hkX h hϱ0 hϱ1 (hϱ X hX) hη hη2
  · obtain ⟨S, h1, h2, h3, h4⟩ := exists_seen_aux hK hk hk1 ball le (hK.symm _ hX) (by rwa [norm_neg]) (by simpa using h) hϱ0 hϱ1 (hϱ _ (hK.symm _ hX)) hη hη2
    refine ⟨S, h1, h2, h3, fun v hv => ?_⟩
    obtain ⟨σ, x₀, hσ, hx, hb⟩ := h4 v hv
    refine ⟨-σ, x₀, ?_, hx, ?_⟩
    · rcases hσ with rfl | rfl <;> simp
    · rw [neg_mul]; exact neg_smul_symm hK hb

variable [DecidableEq ι]

/-- The translated point lies in the interior. -/
lemma NetData.proj_lt_of_ball (D : NetData α u c w k) {Y p : Plane} {x x₀ δ : ℝ} (hY : Y ∈ wulff u c) (hδ : 0 < δ) (hb : Metric.closedBall (Y - x₀ • p) δ ⊆ wulff u c)
    (hx : 0 < x) (hxx : x ≤ x₀) (i : ι) : proj (u i) (Y - x • p) < Real.exp (c i) := by
  have x0 : 0 < x₀ := hx.trans_le hxx
  have b1 : proj (u i) (Y - x₀ • p) + δ ≤ Real.exp (c i) := by
    rw [← D.ang, proj_coe_eq]
    obtain ⟨τ, hτ, e⟩ : ∃ τ : ℝ, (τ = 1 ∨ τ = -1) ∧ τ * inner ℝ (unitVec (α i)) (Y - x₀ • p) = |inner ℝ (unitVec (α i)) (Y - x₀ • p)| := by
      rcases abs_cases (inner ℝ (unitVec (α i)) (Y - x₀ • p)) with ⟨h, -⟩ | ⟨h, -⟩
      · exact ⟨1, Or.inl rfl, by rw [h, one_mul]⟩
      · exact ⟨-1, Or.inr rfl, by rw [h]; ring⟩
    have τ1 : |τ| = 1 := by rcases hτ with rfl | rfl <;> simp
    have ττ : τ * τ = 1 := by rcases hτ with rfl | rfl <;> norm_num
    have m := hb (show Y - x₀ • p + (δ * τ) • unitVec (α i) ∈ _ by
      rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul, norm_unitVec, mul_one, Real.norm_eq_abs, abs_mul, τ1, mul_one, abs_of_pos hδ]) i
    rw [← D.ang, proj_coe_eq, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, norm_unitVec] at m
    have := le_abs_self (τ * (inner ℝ (unitVec (α i)) (Y - x₀ • p) + δ * τ * 1 ^ 2))
    rw [abs_mul, τ1, one_mul] at this
    rw [← e]
    calc _ = τ * inner ℝ (unitVec (α i)) (Y - x₀ • p) + δ * (τ * τ) := by rw [ττ, mul_one]
      _ = τ * (inner ℝ (unitVec (α i)) (Y - x₀ • p) + δ * τ * 1 ^ 2) := by ring
      _ ≤ _ := this.trans m
  have e : Y - x • p = (1 - x / x₀) • Y + (x / x₀) • (Y - x₀ • p) := by
    rw [smul_sub, smul_smul, div_mul_cancel₀ _ x0.ne', sub_smul, one_smul]; abel
  have l1 : x / x₀ ≤ 1 := (div_le_one x0).2 hxx
  have l0 : 0 < x / x₀ := by positivity
  rw [e]
  refine (proj_add_le _ _ _).trans_lt ?_
  rw [proj_smul, proj_smul, abs_of_pos l0, abs_of_nonneg (by linarith)]
  nlinarith [hY i, mul_le_mul_of_nonneg_left (hY i) (by linarith : 0 ≤ 1 - x / x₀)]

/-- **The gain when the velocities are concentrated outside a set of short edges.** -/
theorem NetData.exists_gain_seen {z : ι → ℝ} (D : NetData α u c z k) {s : Finset ι} {i : ι} (hs : ∑ j ∈ s, edgeLen α u c j ≤ ε) (hw2 : ∀ j, |w j| ≤ 2)
    (hw : ∀ j ∉ s, |w j| ≤ ε) (hi1 : 1 ≤ |w i|) (hϱ0 : 0 ≤ ϱ) (hϱ1 : ϱ ≤ 1) (hϱ : ∀ x ∈ wulff u c, (!₂[0, ϱ * x 0] : Plane) ∈ wulff u c)
    (hη : 0 < η) (hη2 : η ≤ 1 / 2) (hε : 0 < ε) (hεη : 2 * ε ≤ η * k) (hεk : 120 * ε ≤ k ^ 4) (hs0 : 4 * s₀ ≤ η * ε) :
    ∃ I : Set ℝ, MeasurableSet I ∧ (∀ r ∈ I, k / 8 ≤ |r| ∧ |r| ≤ 1 / η) ∧ 2 * ϱ - 4 * η ≤ ∫ r in I, (r ^ 2)⁻¹ ∧
      ∀ r ∈ I, ∀ x, 0 < x → x ≤ s₀ → ∀ᶠ t in 𝓝[≠] (0 : ℝ),
        2 * ((volume (wulff u c)).toReal - 3200 * ε / k ^ 4) ≤ covDefect u c w (x • rayP r) t := by
  have hk := D.k_pos
  have hk1 := D.k_le
  have H := D.net
  have k4 : k ^ 4 ≤ k := by
    calc k ^ 4 = k * k ^ 3 := by ring
      _ ≤ k * 1 := by gcongr; exact pow_le_one₀ hk.le hk1
      _ = k := mul_one k
  have his : i ∈ s := by
    by_contra h; have := hw i h; linarith
  obtain ⟨X, hX, hXi, A, hA, B, hB, YA, mA, YB, mB, eA, eB, dA, dB, a, b, S', ha, hb, hab, hp, hq, hS', h1, h2⟩ :=
    D.exists_neighbours s his hs (by nlinarith)
  have pX : proj (u i) X = Real.exp (c i) := by rw [← H.ang, proj_coe_eq, hXi, abs_of_pos (Real.exp_pos _)]
  have nX : k ≤ ‖X‖ := by
    have := real_inner_le_norm (unitVec (α i)) X
    rw [norm_unitVec, one_mul, hXi] at this
    exact (D.le_exp i).trans this
  obtain ⟨S, mS, hS1, hS2, hS3⟩ := exists_seen H.isBody hk hk1 D.ball D.le hX nX hϱ0 hϱ1 hϱ hη hη2
  have S0 : (0 : ℝ) ∉ S := fun h => by have := (hS1 0 h).1; rw [abs_zero] at this; linarith
  refine ⟨Inv.inv ⁻¹' S, measurable_inv mS, fun r hr => ?_, ?_, fun r hr x hx hxs => ?_⟩
  · obtain ⟨g1, g2⟩ := hS1 _ hr
    have r0 : r ≠ 0 := by rintro rfl; exact S0 (by simpa using hr)
    have r1 : 0 < |r| := abs_pos.2 r0
    rw [abs_inv] at g1 g2
    constructor
    · rw [inv_le_comm₀ r1 (by positivity)] at g2
      exact le_trans (le_of_eq (by field_simp)) g2
    · rw [le_inv_comm₀ hη r1] at g1; rwa [one_div]
  · rw [integral_inv_sq mS S0]; exact hS2
  · obtain ⟨g1, g2⟩ := hS1 _ hr
    have r0 : r ≠ 0 := by rintro rfl; exact S0 (by simpa using hr)
    have r1 : 0 < |r| := abs_pos.2 r0
    have r2 : |r| ≤ 1 / η := by
      rw [abs_inv, le_inv_comm₀ hη r1] at g1; rwa [one_div]
    obtain ⟨σ, x₀, hσ, hx₀, hb'⟩ := hS3 _ hr
    rw [inv_inv] at hb'
    have hε1 : ε ≤ 1 / 120 := by linarith
    have xx : x ≤ x₀ := by
      refine le_trans ?_ hx₀
      nlinarith
    have nr : ‖rayP r‖ ≤ 2 / η := by
      rw [norm_rayP]
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      have h3 : r ^ 2 ≤ (1 / η) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) r2 2
      have h4 : 1 ≤ (1 / η) ^ 2 := one_le_pow₀ (by rw [le_div_iff₀ hη]; linarith)
      calc _ ≤ (1 / η) ^ 2 + (1 / η) ^ 2 := by linarith
        _ ≤ _ := by rw [show (2 / η) ^ 2 = 4 * (1 / η) ^ 2 by ring]; linarith
    set d := x • rayP r with hd
    have nd : ‖d‖ ≤ ε := by
      rw [hd, norm_smul, Real.norm_eq_abs, abs_of_pos hx]
      have s00 : 0 ≤ s₀ := hx.le.trans hxs
      calc x * ‖rayP r‖ ≤ s₀ * (2 / η) := by gcongr
        _ ≤ η * ε / 4 * (2 / η) := by gcongr; linarith
        _ = ε / 2 := by field_simp; ring
        _ ≤ ε := by linarith
    have hd4 : ‖d‖ ≤ k / 4 := by linarith
    have hle : ∀ i, proj (u i) d ≤ Real.exp (c i) := fun i => (D.cut_lt hd4 i).le
    have pos : ∀ (j : ι) (Y : Plane), Y ∈ wulff u c → proj (u j) Y = Real.exp (c j) → ‖Y - X‖ ≤ ε → 0 < edgeLen α u (cutC u c d) j := fun j Y mY eY dY => by
      refine H.edgeLen_cutC_pos (D.len_pos j) hle mY eY hσ fun i => ?_
      have := D.proj_lt_of_ball (p := σ • rayP r) (x := x) (x₀ := x₀) (δ := η * k / 2) mY (by positivity) (fun q hq => hb' ?_) hx xx i
      · rwa [smul_comm] at this
      · rw [mem_closedBall_iff_norm] at hq ⊢
        have : q - (X - (σ * x₀) • rayP r) = (q - (Y - x₀ • σ • rayP r)) + (Y - X) := by rw [smul_smul, mul_comm x₀]; abel
        rw [this]; exact (norm_add_le _ _).trans (by linarith)
    have ev := D.eventually_le_cutForm hs hw2 hw hi1 hA hB ha hb hab hp hq hS' h1 h2 hε nd hεk (pos i X hX pX (by simpa using hε.le)) (pos A YA mA eA dA)
      (pos B YB mB eB dB)
    have neg : Tendsto (fun t : ℝ => -t) (𝓝[≠] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Continuous fun t : ℝ => -t := continuous_neg
        have := this.tendsto 0
        rw [neg_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
        exact neg_ne_zero.2 ht
    filter_upwards [ev, neg.eventually ev, eventually_small, self_mem_nhdsWithin] with t t1 t2 t3 (t4 : t ≠ 0)
    linarith [D.cutForm_le_covDefect hw2 hd4 t3 t4]

end InverseConstants
