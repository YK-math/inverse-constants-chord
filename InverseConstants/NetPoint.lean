/-
Copyright (c) 2026 YK-math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: YK-math
-/
module

public import InverseConstants.NetDefect

/-!
# The mean of the second differences over finitely many directions

For translations of a fixed small length in finitely many equally spaced directions, the mean of the second differences of the
areas of the slices is almost bounded below by a multiple of the second variation of the logarithm of the area.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal Pointwise

namespace InverseConstants

variable {ι : Type} [Fintype ι] {u : ι → Dir} {α : ι → ℝ} {c z x y : ι → ℝ} {t s k η : ℝ} {d : Plane} {M : ℕ}

/-! ### Equally spaced directions -/

/-- The reflections used in place of rotations. -/
noncomputable def turn (M : ℕ) (j : ℕ) : Plane ≃ₗᵢ[ℝ] Plane := (ℝ ∙ unitVec (j * Real.pi / M / 2)).reflection

lemma turn_smul_unitVec (j : ℕ) (r φ : ℝ) : turn M j (r • unitVec φ) = r • unitVec (j * Real.pi / M - φ) := by
  set ψ := j * Real.pi / M / 2 with hψ
  obtain ⟨β, rfl⟩ : ∃ β, φ = ψ - β := ⟨ψ - φ, by ring⟩
  have e : j * Real.pi / M - (ψ - β) = ψ + β := by rw [hψ]; ring
  rw [map_smul, turn, Submodule.reflection_singleton_apply, inner_unitVec, norm_unitVec, e, ← hψ, sub_sub_cancel]
  congr 1
  ext i; fin_cases i
  · simp [unitVec, Real.cos_add, Real.cos_sub]; ring
  · simp [unitVec, Real.sin_add, Real.sin_sub]; ring

lemma exists_unitVec_near (hM : 0 < M) (a φ : ℝ) :
    ∃ j : Fin M, ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ‖unitVec a - σ • unitVec ((j : ℕ) * Real.pi / M - φ)‖ ≤ Real.pi / M := by
  have hp := Real.pi_pos
  have M0 : (0 : ℝ) < M := by exact_mod_cast hM
  set n := ⌊(a + φ) * M / Real.pi⌋ with hn
  have n1 := Int.floor_le ((a + φ) * M / Real.pi)
  have n2 := Int.lt_floor_add_one ((a + φ) * M / Real.pi)
  rw [← hn, le_div_iff₀ hp] at n1
  rw [← hn, div_lt_iff₀ hp] at n2
  have hMz : (0 : ℤ) < M := by exact_mod_cast hM
  have m0 := Int.emod_nonneg n hMz.ne'
  have m1 := Int.emod_lt_of_pos n hMz
  have m2 : (((n % M).toNat : ℕ) : ℤ) = n % M := Int.toNat_of_nonneg m0
  have hlt : (n % M).toNat < M := by omega
  have key : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      unitVec (((n % M).toNat : ℕ) * Real.pi / M - φ + (n / M : ℤ) * Real.pi) = σ • unitVec (((n % M).toNat : ℕ) * Real.pi / M - φ) := by
    refine ⟨(-1) ^ (n / M : ℤ), ?_, ?_⟩
    · rcases Int.even_or_odd (n / M : ℤ) with h | h
      · exact Or.inl h.neg_one_zpow
      · exact Or.inr h.neg_one_zpow
    · ext i; fin_cases i <;> simp [unitVec, Real.cos_add_int_mul_pi, Real.sin_add_int_mul_pi]
  obtain ⟨σ, hσ, e⟩ := key
  refine ⟨⟨(n % M).toNat, hlt⟩, σ, hσ, ?_⟩
  have e3 : (((n % M).toNat : ℕ) : ℝ) + M * ((n / M : ℤ) : ℝ) = n := by
    have h : (((n % M).toNat : ℕ) : ℤ) + M * (n / M) = n := by rw [m2]; exact Int.emod_add_mul_ediv n M
    exact_mod_cast h
  rw [← e]
  refine (norm_unitVec_sub_le _ _).trans ?_
  have e4 : a - (((n % M).toNat : ℕ) * Real.pi / M - φ + (n / M : ℤ) * Real.pi) = ((a + φ) * M - n * Real.pi) / M := by
    rw [← e3]; field_simp; ring
  rw [e4, abs_div, abs_of_pos M0]
  gcongr
  rw [abs_le]; constructor <;> linarith

omit [Fintype ι] in
lemma ball_half {c' : ι → ℝ} (h : Metric.closedBall 0 k ⊆ wulff u c) (hc : ∀ i, c i ≤ c' i + 1 / 2) :
    Metric.closedBall 0 (k / 2) ⊆ wulff u c' := by
  intro x hx
  rw [mem_closedBall_zero_iff] at hx
  have h1 : (2 : ℝ) • x ∈ wulff u c := h (by rw [mem_closedBall_zero_iff, norm_smul]; norm_num; linarith)
  intro i
  have h2 := h1 i
  rw [proj_smul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h2
  have h3 := Real.exp_le_exp.2 (hc i)
  rw [Real.exp_add] at h3
  have h4 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have := Real.add_one_le_exp (-(1 / 2) : ℝ)
    have e : Real.exp (1 / 2 : ℝ) * Real.exp (-(1 / 2)) = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  nlinarith [Real.exp_pos (c' i)]

/-- The translate of a point of the boundary by a short vector of almost the same direction stays in the body. -/
lemma sub_smul_mem {K : Set Plane} (hK : Convex ℝ K) {e x : Plane} {ρ r : ℝ} (hρ : 0 < ρ) (hr : 0 ≤ r) (hrρ : r ≤ ρ) (hx : x ∈ K)
    (h : x - ρ • e ∈ K) : x - r • e ∈ K := by
  have h1 : 0 ≤ r / ρ := by positivity
  have h2 : r / ρ ≤ 1 := (div_le_one hρ).2 hrρ
  have := hK hx h (sub_nonneg.2 h2) h1 (by ring)
  convert this using 1
  rw [smul_sub, smul_smul, div_mul_cancel₀ _ hρ.ne']
  module

/-- A polygon between two disks and velocities whose mean for the cone measure vanishes. -/
structure NetData [DecidableEq ι] (α : ι → ℝ) (u : ι → Dir) (c z : ι → ℝ) (k : ℝ) : Prop where
  poly : IsPolygon u c
  ang : ∀ i, (α i : Dir) = u i
  k_pos : 0 < k
  k_le : k ≤ 1
  ball : Metric.closedBall 0 k ⊆ wulff u c
  le : ∀ x ∈ wulff u c, ‖x‖ ≤ 1
  vel : ∀ i, |z i| ≤ 2
  mean : ∑ i, weight areaFun u c i * z i = 0

/-- The constant of the energy estimates. -/
noncomputable def netConst (k : ℝ) : ℝ := (2 + 2 / k ^ 2) / k ^ 2

namespace NetData

variable [DecidableEq ι] (D : NetData α u c z k)

include D

lemma net : IsNet α u c := IsNet.of_polygon D.poly D.ang

lemma supp_le (θ : Dir) : supp (wulff u c) θ ≤ 1 := D.poly.isBody.supp_le fun x hx => (proj_le_norm θ x).trans (D.le x hx)

lemma le_supp (θ : Dir) : k ≤ supp (wulff u c) θ := D.poly.isBody.le_supp D.k_pos.le D.ball θ

lemma exp_eq (i : ι) : Real.exp (c i) = supp (wulff u c) (u i) := by rw [← D.poly.isBody.exp_logSupp, D.poly.logSupp_eq]

lemma exp_le (i : ι) : Real.exp (c i) ≤ 1 := by rw [D.exp_eq]; exact D.supp_le _

lemma le_exp (i : ι) : k ≤ Real.exp (c i) := by rw [D.exp_eq]; exact D.le_supp _

lemma cut_lt (hd : ‖d‖ ≤ k / 4) (i : ι) : proj (u i) d < Real.exp (c i) :=
  ((proj_le_norm _ d).trans hd).trans_lt (by linarith [D.le_exp i, D.k_pos])

lemma cut_line (hd : ‖d‖ ≤ k / 4) (ht : 16 * |t| ≤ 1) (i : ι) : proj (u i) d ≤ Real.exp (lineC c z t i) := by
  have hk := D.k_pos
  refine ((proj_le_norm _ d).trans hd).trans ?_
  have h1 : |t * z i| ≤ |t| * 2 := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (D.vel i) (abs_nonneg _)
  have h2 : -(1 / 8) ≤ t * z i := by linarith [neg_abs_le (t * z i)]
  have h3 : 1 / 2 ≤ Real.exp (t * z i) := by linarith [Real.add_one_le_exp (t * z i)]
  rw [lineC, Real.exp_add]
  have := mul_le_mul (D.le_exp i) h3 (by norm_num) (Real.exp_pos _).le
  linarith

lemma neg_le_cutForm (hd : ‖d‖ ≤ k / 4) (ht : 16 * |t| ≤ 1) : -5000 ≤ cutForm α u c z d t :=
  D.net.neg_le_cutForm (fun i => (D.cut_lt hd i).le) (D.cut_line hd ht) D.vel ht D.le D.exp_le

lemma volume_le : (volume (wulff u c)).toReal ≤ 4 := by
  have h : (volume (wulff u c)).toReal ≤ (volume (Metric.closedBall (0 : Plane) 1)).toReal :=
    ENNReal.toReal_mono measure_closedBall_lt_top.ne (measure_mono fun x hx => by
      rw [mem_closedBall_zero_iff]; exact D.le x hx)
  rw [volume_closedBall_toReal zero_le_one] at h
  linarith [Real.pi_le_four]

lemma sum_len_sq : k ^ 2 * ((∑ i, edgeLen α u c i) ^ 2 / Real.pi) ≤ pol α (edgeLen α u c) (edgeLen α u c) ∧
    k ^ 2 ≤ (∑ i, edgeLen α u c i) ^ 2 / Real.pi ∧ k ^ 2 ≤ (volume (wulff u c)).toReal := by
  have hp := Real.pi_pos
  have hk := D.k_pos
  have h3 := Real.pi_gt_three
  have V : Real.pi * k ^ 2 ≤ (volume (wulff u c)).toReal := by
    rw [← volume_closedBall_toReal hk.le]
    exact ENNReal.toReal_mono D.poly.isBody.volume_ne_top (measure_mono D.ball)
  have k2 : k ^ 2 ≤ Real.pi * k ^ 2 := le_mul_of_one_le_left (by positivity) (by linarith)
  have l1 : ∑ i, edgeLen α u c i ≤ Real.pi := by
    rw [← integral_wid (α := α)]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := Real.pi) (f := wid α (edgeLen α u c)) (C := 1)
      fun θ _ => by rw [D.net.wid_eq, Real.norm_of_nonneg (D.poly.isBody.supp_pos _).le]; exact D.supp_le _
    rw [sub_zero, abs_of_pos hp, one_mul] at this
    exact (le_abs_self _).trans this
  have l0 : 0 ≤ ∑ i, edgeLen α u c i := Finset.sum_nonneg fun i _ => edgeLen_nonneg i
  have e := energy_le (α := α) (x := edgeLen α u c)
  have e0 : 0 ≤ ∫ θ in (0 : ℝ)..Real.pi, wid1 α (edgeLen α u c) θ ^ 2 := intervalIntegral.integral_nonneg hp.le fun θ _ => sq_nonneg _
  rw [D.net.area_eq] at e ⊢
  refine ⟨?_, by linarith, k2.trans V⟩
  have : (∑ i, edgeLen α u c i) ^ 2 / Real.pi ≤ Real.pi := by
    rw [div_le_iff₀ hp, ← sq]; exact pow_le_pow_left₀ l0 l1 2
  calc _ ≤ k ^ 2 * Real.pi := by gcongr
    _ ≤ _ := by linarith

lemma netConst_pos : 0 < netConst k := by have := D.k_pos; unfold netConst; positivity

lemma area_ge (hBM : ∀ q ∈ Icc (1 : ℝ) 3, LogBrunnMinkowski q) (x : ι → ℝ) : -(netConst k * pol α (edgeLen α u c) x ^ 2) ≤
    -pol α x x - ∑ i, edgeLen α u c i * wid α x (α i) ^ 2 / Real.exp (c i) := by
  have hk := D.k_pos
  refine le_trans (neg_le_neg (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))) (D.poly.neg_pol_ge hBM D.ang x)
  rw [netConst]
  have := D.sum_len_sq.2.2
  have h2 : 0 ≤ 2 / k ^ 2 := by positivity
  gcongr
  linarith

lemma energy_ge (x : ι → ℝ) : 3 / 8 * k ^ 2 * (∫ θ in (0 : ℝ)..Real.pi, wid1 α x θ ^ 2) - netConst k * pol α (edgeLen α u c) x ^ 2 ≤
    -pol α x x := by
  have hk := D.k_pos
  obtain ⟨h1, h2, -⟩ := D.sum_len_sq
  refine le_trans ?_ (le_neg_pol (v := k ^ 2) (by positivity) h1 (lt_of_lt_of_le (by positivity) h2))
  refine sub_le_sub_left (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) _
  rw [netConst]
  have h3 : 0 ≤ 2 / k ^ 2 := by positivity
  gcongr
  linarith

/-- In almost every direction one of the cuts does not change the derivative. -/
lemma eventually_cover (hM : 0 < M) (hMk : 4 * Real.pi ≤ k * M) (hd0 : d ≠ 0) (hd : ‖d‖ ≤ k / 4) :
    ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∀ᵐ θ : ℝ, ∃ j : Fin M, wid1 α (dlen α u c z t - dcut α u c z (turn M j d) t) θ = 0 := by
  have hk := D.k_pos
  have H := D.net
  have hB := D.poly.isBody
  have M0 : (0 : ℝ) < M := by exact_mod_cast hM
  obtain ⟨r, φ, rfl⟩ : ∃ r φ : ℝ, d = r • unitVec φ := exists_smul_unitVec d
  have hr : |r| = ‖r • unitVec φ‖ := by rw [norm_smul, norm_unitVec, mul_one, Real.norm_eq_abs]
  rw [← hr] at hd
  have r0 : r ≠ 0 := by rintro rfl; simp at hd0
  have hπ : Real.pi / M ≤ k / 4 := by rw [div_le_iff₀ M0]; linarith
  have ev1 : ∀ᶠ t in 𝓝 (0 : ℝ), ∑ i, |edgeLen α u c i - edgeLen α u (lineC c z t) i| < k / 4 := by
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
  filter_upwards [ev1.filter_mono nhdsWithin_le_nhds, ev2.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t h1 h2 (h3 : t ≠ 0)
  have hsin : ∀ᵐ θ : ℝ, ∀ i, Real.sin (α i - θ) ≠ 0 := ae_all_iff.2 fun i => ae_sin_ne (α i)
  filter_upwards [hsin] with θ hθ
  have H' := H.congr (lineC c z t)
  set X := ctc α (edgeLen α u c) θ with hX
  set X' := ctc α (edgeLen α u (lineC c z t)) θ with hX'
  have mX : X ∈ wulff u c := H.ctc_mem θ
  have mX' : X' ∈ wulff u (lineC c z t) := H'.ctc_mem θ
  have iX : inner ℝ (unitVec θ) X = supp (wulff u c) θ := by rw [inner_ctc_self, H.wid_eq]
  have iX' : inner ℝ (unitVec θ) X' = supp (wulff u (lineC c z t)) θ := by rw [inner_ctc_self, H'.wid_eq]
  have nX : k ≤ ‖X‖ := by
    refine (D.le_supp θ).trans ?_
    rw [← iX]
    have := real_inner_le_norm (unitVec θ) X
    rwa [norm_unitVec, one_mul] at this
  have nX1 := D.le X mX
  have dX : ‖X' - X‖ ≤ k / 4 := by
    rw [norm_sub_rev]; exact (norm_ctc_sub θ).trans h1.le
  obtain ⟨ρ, a, e⟩ := exists_smul_unitVec X
  have hρ : |ρ| = ‖X‖ := by rw [e, norm_smul, norm_unitVec, mul_one, Real.norm_eq_abs]
  -- choose the signs of the two radii positive
  obtain ⟨j, σ, hσ, hj⟩ := exists_unitVec_near hM a φ
  set e' := unitVec ((j : ℕ) * Real.pi / M - φ) with he'
  obtain ⟨σ', hσ', es⟩ : ∃ σ' : ℝ, (σ' = 1 ∨ σ' = -1) ∧ σ' * r * |ρ| = ρ * σ * |r| := by
    rcases hσ with rfl | rfl <;> rcases abs_cases r with ⟨a1, -⟩ | ⟨a1, -⟩ <;> rcases abs_cases ρ with ⟨a2, -⟩ | ⟨a2, -⟩ <;> rw [a1, a2]
    · exact ⟨1, Or.inl rfl, by ring⟩
    · exact ⟨-1, Or.inr rfl, by ring⟩
    · exact ⟨-1, Or.inr rfl, by ring⟩
    · exact ⟨1, Or.inl rfl, by ring⟩
    · exact ⟨-1, Or.inr rfl, by ring⟩
    · exact ⟨1, Or.inl rfl, by ring⟩
    · exact ⟨1, Or.inl rfl, by ring⟩
    · exact ⟨-1, Or.inr rfl, by ring⟩
  have hρ0 : 0 < |ρ| := by rw [hρ]; linarith
  have et : σ' • turn M j (r • unitVec φ) = |r| • ((ρ * σ / |ρ|) • e') := by
    rw [turn_smul_unitVec, smul_smul, smul_smul, ← he']
    congr 1
    field_simp
    linarith
  have b1 : ‖X - |ρ| • ((ρ * σ / |ρ|) • e')‖ ≤ k / 4 := by
    rw [smul_smul, mul_div_cancel₀ _ hρ0.ne', e, mul_smul, ← smul_sub, norm_smul, Real.norm_eq_abs, hρ]
    calc _ ≤ 1 * (k / 4) := mul_le_mul nX1 (hj.trans hπ) (norm_nonneg _) zero_le_one
      _ = _ := one_mul _
  have b2 : ‖X' - |ρ| • ((ρ * σ / |ρ|) • e')‖ ≤ k / 2 := by
    have : X' - |ρ| • ((ρ * σ / |ρ|) • e') = (X' - X) + (X - |ρ| • ((ρ * σ / |ρ|) • e')) := by abel
    rw [this]; exact (norm_add_le _ _).trans (by linarith)
  have bk := D.ball
  have bk' : Metric.closedBall 0 (k / 2) ⊆ wulff u (lineC c z t) := ball_half D.ball fun i => by
    have h1 : |t * z i| ≤ |t| * 2 := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (D.vel i) (abs_nonneg _)
    have := neg_abs_le (t * z i)
    show c i ≤ c i + t * z i + 1 / 2
    linarith
  have c1 : X - σ' • turn M j (r • unitVec φ) ∈ wulff u c := by
    rw [et]
    exact sub_smul_mem hB.convex hρ0 (abs_nonneg _) (by rw [hρ]; linarith) mX (bk (mem_closedBall_zero_iff.2 (b1.trans (by linarith))))
  have c2 : X' - σ' • turn M j (r • unitVec φ) ∈ wulff u (lineC c z t) := by
    rw [et]
    exact sub_smul_mem H'.isBody.convex hρ0 (abs_nonneg _) (by rw [hρ]; linarith) mX' (bk' (mem_closedBall_zero_iff.2 b2))
  have hdj : ‖turn M j (r • unitVec φ)‖ ≤ k / 4 := by rw [LinearIsometryEquiv.norm_map, ← hr]; exact hd
  have W := (H.wid_error (fun i => (D.cut_lt hdj i).le) (D.cut_line hdj h2) hθ hσ' mX mX' iX iX' c1 c2).2
  refine ⟨j, ?_⟩
  rw [dlen, dcut, ← smul_sub, wid1_smul, W, mul_zero]

/-- The cuts by finitely many translations satisfy the assumptions of the averaging estimate. -/
lemma eventually_cutFamily_of (hBM : ∀ q ∈ Icc (1 : ℝ) 3, LogBrunnMinkowski q) (hM : 0 < M) {dd : Fin M → Plane} {δ₀ : ℝ} (hdd : ∀ j, ‖dd j‖ ≤ δ₀)
    (hδ₀ : δ₀ ≤ k / 4) (cov : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∀ᵐ θ : ℝ, ∃ j : Fin M, wid1 α (dlen α u c z t - dcut α u c z (dd j) t) θ = 0) : ∀ᶠ t in 𝓝[≠] (0 : ℝ), CutFamily α (edgeLen α u c) (fun i => Real.exp (c i)) (dvel z t) (dlen α u c z t)
      (fun j : Fin M => edgeLen α u (cutC u c (dd j))) (fun j => dcut α u c z (dd j) t) (2 * δ₀ / k) 32 (netConst k)
      (3 / 8 * k ^ 2) k := by
  have hk := D.k_pos
  have hk1 := D.k_le
  have H := D.net
  have hdj : ∀ j : Fin M, ‖dd j‖ ≤ k / 4 := fun j => (hdd j).trans hδ₀
  have δ0 : 0 ≤ δ₀ := (norm_nonneg _).trans (hdd ⟨0, hM⟩)
  have ev2 : ∀ᶠ t in 𝓝 (0 : ℝ), 16 * |t| ≤ 1 := by
    have : Continuous fun t : ℝ => 16 * |t| := by fun_prop
    exact this.continuousAt.eventually (eventually_le_nhds (by simp))
  have ev3 : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ (j : Fin M) i, edgeLen α u (cutC u (lineC c z t) (dd j)) i - edgeLen α u (cutC u c (dd j)) i = 0 ∨
      wid α ((edgeLen α u (lineC c z t) - edgeLen α u c) - (edgeLen α u (cutC u (lineC c z t) (dd j)) -
        edgeLen α u (cutC u c (dd j)))) (α i) = 0 :=
    eventually_all.2 fun j => eventually_line (H.eventually_pol_eq_zero (D.cut_lt (hdj j)) D.poly) z
  have ev4 : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ (j : Fin M) i, 0 < edgeLen α u (cutC u c (dd j)) i →
      0 < edgeLen α u (cutC u (lineC c z t) (dd j)) i := by
    refine eventually_all.2 fun j => eventually_all.2 fun i => ?_
    by_cases h : 0 < edgeLen α u (cutC u c (dd j)) i
    · have h1 := eventually_edgeLen_pos H.inj H.ang (fun c' => (H.congr c').bdd) h
      have h2 := (continuousAt_cutC fun i => (D.cut_lt (hdj j) i).le).eventually h1
      exact (eventually_line h2 z).mono fun t ht _ => ht
    · exact Eventually.of_forall fun t h' => absurd h' h
  filter_upwards [cov, ev2.filter_mono nhdsWithin_le_nhds, ev3.filter_mono nhdsWithin_le_nhds,
    ev4.filter_mono nhdsWithin_le_nhds, (D.poly.eventually_wid_dlen D.ang z).filter_mono nhdsWithin_le_nhds,
    (eventually_line D.poly.eventually z).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t h1 h2 h3 h4 h5 h6 (h7 : t ≠ 0)
  have sm : ∀ j : Fin M, dlen α u c z t - dcut α u c z (dd j) t = t⁻¹ • ((edgeLen α u (lineC c z t) - edgeLen α u c) -
      (edgeLen α u (cutC u (lineC c z t) (dd j)) - edgeLen α u (cutC u c (dd j)))) := fun j => by
    rw [dlen, dcut, ← smul_sub]
  have hle : ∀ (j : Fin M) i, proj (u i) (dd j) ≤ Real.exp (c i) := fun j i => (D.cut_lt (hdj j) i).le
  have hle' : ∀ (j : Fin M) i, proj (u i) (dd j) ≤ Real.exp (lineC c z t i) := fun j => D.cut_line (hdj j) h2
  exact {
    M_pos := hM
    k_pos := hk
    c_pos := by positivity
    C_nonneg := D.netConst_pos.le
    R_nonneg := by norm_num
    δ_nonneg := by positivity
    le_h := D.le_exp
    len_nonneg := fun j i => edgeLen_nonneg i
    len_le := fun j i => edgeLen_cutC_le H.ang H.bdd (hle j) i
    sum_len := fun j => by
      have := H.sum_sub_edgeLen_le hk D.ball ((hdj j).trans (by linarith)) D.le (hle j)
      refine this.trans ?_
      have := hdd j
      gcongr
    wid_m := h5
    orth := fun j i => by
      rcases h3 j i with h | h
      · left
        show (t⁻¹ • (_ - _) : ι → ℝ) i = 0
        rw [Pi.smul_apply, Pi.sub_apply, h, smul_zero]
      · right; rw [sm, wid_smul, h, mul_zero]
    active := fun j i hi => by
      have H1 := H.congr (cutC u c (dd j))
      have H2 := H.congr (cutC u (lineC c z t) (dd j))
      have H3 := H.congr (lineC c z t)
      rw [sm, wid_smul, wid_sub, wid_sub, wid_sub, H.wid_ang, H1.wid_ang, H2.wid_ang, H3.wid_ang, H1.supp_eq hi, H2.supp_eq (h4 j i hi),
        ← D.exp_eq, ← h6.isBody.exp_logSupp, h6.logSupp_eq, exp_cutC (hle j i), exp_cutC (hle' j i)]
      ring
    bound := fun j i => by
      have := H.abs_wid_le (θ := α i) (hle j) (hle' j) (η := 2 * |t|) (by positivity) (by linarith) (fun i => by
        rw [lineC, add_sub_cancel_left, abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (D.vel i) (abs_nonneg _)) (D.supp_le _)
      rw [dcut, wid_smul, abs_mul, abs_inv, inv_mul_le_iff₀ (abs_pos.2 h7)]
      linarith
    bound' := fun i => by
      rw [h5 i, abs_mul, abs_of_pos (Real.exp_pos _)]
      have := abs_dvel_le (z := z) (t := t) (D.vel i) (by linarith [abs_nonneg t])
      calc _ ≤ 1 * (4 : ℝ) := mul_le_mul (D.exp_le i) this (abs_nonneg _) zero_le_one
        _ ≤ _ := by norm_num
    cover := h1
    area := D.area_ge hBM
    energy := D.energy_ge }

/-- The cuts in finitely many directions satisfy the assumptions of the averaging estimate. -/
lemma eventually_cutFamily (hBM : ∀ q ∈ Icc (1 : ℝ) 3, LogBrunnMinkowski q) (hM : 0 < M) (hMk : 4 * Real.pi ≤ k * M) (hd0 : d ≠ 0)
    (hd : ‖d‖ ≤ k / 4) : ∀ᶠ t in 𝓝[≠] (0 : ℝ), CutFamily α (edgeLen α u c) (fun i => Real.exp (c i)) (dvel z t) (dlen α u c z t)
      (fun j : Fin M => edgeLen α u (cutC u c (turn M j d))) (fun j => dcut α u c z (turn M j d) t) (2 * ‖d‖ / k) 32 (netConst k)
      (3 / 8 * k ^ 2) k :=
  D.eventually_cutFamily_of hBM hM (fun j => (LinearIsometryEquiv.norm_map _ _).le) hd (D.eventually_cover hM hMk hd0 hd)

/-- The constants of the mean estimate. -/
noncomputable def _root_.InverseConstants.gainConst (k : ℝ) (M : ℕ) : ℝ := 3 / 8 * k ^ 2 / (3 / 8 * k ^ 2 + 2 * (1 + M))

noncomputable def _root_.InverseConstants.lossConst (k : ℝ) : ℝ := (6144 * netConst k + 4096 / k) * (2 / k)

/-- **The mean over finitely many translations of the quadratic forms of the slices.** -/
lemma eventually_mean_cutForm_of (hBM : ∀ q ∈ Icc (1 : ℝ) 3, LogBrunnMinkowski q) (hM : 0 < M) {dd : Fin M → Plane} {δ₀ : ℝ} (hdd : ∀ j, ‖dd j‖ ≤ δ₀)
    (hd : δ₀ ≤ k / 4) (cov : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∀ᵐ θ : ℝ, ∃ j : Fin M, wid1 α (dlen α u c z t - dcut α u c z (dd j) t) θ = 0)
    (hη : 0 < η) : ∀ᶠ t in 𝓝[≠] (0 : ℝ), gainConst k M * ((volume (wulff u c)).toReal * curv areaFun u c z) -
      lossConst k * δ₀ - η ≤ (M : ℝ)⁻¹ * ∑ j : Fin M, cutForm α u c z (dd j) t := by
  have hk := D.k_pos
  have N0 := D.netConst_pos
  have δ00 : 0 ≤ δ₀ := (norm_nonneg _).trans (hdd ⟨0, hM⟩)
  have M0 : (0 : ℝ) < M := by exact_mod_cast hM
  set K := 3 / 8 * k ^ 2 + 2 * (1 + (M : ℝ)) with hK
  have K0 : 0 < K := by positivity
  set VQ := (volume (wulff u c)).toReal * curv areaFun u c z with hVQ
  have T := D.poly.tendsto_lenForm D.ang z
  rw [D.mean, zero_pow two_ne_zero, mul_zero, sub_zero, ← hVQ] at T
  have B := D.poly.tendsto_pol_dlen D.ang z (edgeLen α u c)
  have e0 : ∑ i, edgeLen α u c i * (Real.exp (c i) * z i) = 0 := by
    calc _ = ∑ i, (volume (wulff u c)).toReal * (weight areaFun u c i * z i) :=
          Finset.sum_congr rfl fun i _ => by rw [← mul_assoc, ← mul_assoc, D.poly.edgeLen_mul_exp D.ang i]
      _ = 0 := by rw [← Finset.mul_sum, D.mean, mul_zero]
  rw [e0] at B
  have L := (T.const_mul (gainConst k M)).sub ((B.pow 2).const_mul (2 * netConst k))
  rw [zero_pow two_ne_zero, mul_zero, sub_zero] at L
  filter_upwards [D.eventually_cutFamily_of hBM hM hdd hd cov, L.eventually (eventually_gt_nhds (sub_lt_self _ hη))] with t F h1
  have S := F.sum_ge
  change 3 / 8 * k ^ 2 * (M * lenForm α u c z t) - _ ≤ K * ∑ j : Fin M, cutForm α u c z (dd j) t at S
  set δ := 2 * δ₀ / k with hδ
  have δ0 : 0 ≤ δ := by positivity
  have δ1 : δ ≤ 1 / 2 := by rw [hδ, div_le_iff₀ hk]; linarith
  have δ2 : δ ^ 2 ≤ δ / 2 := by nlinarith
  set b := pol α (edgeLen α u c) (dlen α u c z t) ^ 2 with hb
  have b0 : 0 ≤ b := sq_nonneg _
  set E := netConst k * (2 * b + 12 * 32 ^ 2 * δ ^ 2) + 4 * 32 ^ 2 * δ / k with hE
  have E0 : 0 ≤ E := by positivity
  have E1 : E ≤ 2 * netConst k * b + lossConst k * δ₀ := by
    have : lossConst k * δ₀ = netConst k * (6144 * δ) + 4096 * δ / k := by rw [lossConst, hδ]; ring
    rw [this, hE]
    have := mul_le_mul_of_nonneg_left δ2 N0.le
    have e : 4 * 32 ^ 2 * δ / k = 4096 * δ / k := by norm_num
    rw [e]; nlinarith
  have g1 : gainConst k M * lenForm α u c z t - E ≤ (M : ℝ)⁻¹ * ∑ j : Fin M, cutForm α u c z (dd j) t := by
    have e1 : gainConst k M * lenForm α u c z t - E = (M * K)⁻¹ * (3 / 8 * k ^ 2 * (M * lenForm α u c z t) - M * K * E) := by
      rw [gainConst, ← hK]; field_simp
    have e2 : (M : ℝ)⁻¹ * ∑ j : Fin M, cutForm α u c z (dd j) t = (M * K)⁻¹ * (K * ∑ j : Fin M, cutForm α u c z (dd j) t) := by
      field_simp
    rw [e1, e2]
    refine mul_le_mul_of_nonneg_left (le_trans (sub_le_sub_left ?_ _) S) (by positivity)
    have : 2 * (1 + (M : ℝ)) ≤ K := by rw [hK]; linarith [sq_nonneg k]
    calc _ ≤ K * M * E := by gcongr
      _ = _ := by ring
  linarith

/-- **The mean over finitely many directions of the quadratic forms of the slices.** -/
lemma eventually_mean_cutForm (hBM : ∀ q ∈ Icc (1 : ℝ) 3, LogBrunnMinkowski q) (hM : 0 < M) (hMk : 4 * Real.pi ≤ k * M) (hd0 : d ≠ 0)
    (hd : ‖d‖ ≤ k / 4) (hη : 0 < η) : ∀ᶠ t in 𝓝[≠] (0 : ℝ), gainConst k M * ((volume (wulff u c)).toReal * curv areaFun u c z) -
      lossConst k * ‖d‖ - η ≤ (M : ℝ)⁻¹ * ∑ j : Fin M, cutForm α u c z (turn M j d) t :=
  D.eventually_mean_cutForm_of hBM hM (fun j => (LinearIsometryEquiv.norm_map _ _).le) hd (D.eventually_cover hM hMk hd0 hd) hη

/-- The mean over finitely many directions of the second differences of the areas of the slices. -/
lemma eventually_mean_covR (hBM : ∀ q ∈ Icc (1 : ℝ) 3, LogBrunnMinkowski q) (hM : 0 < M) (hMk : 4 * Real.pi ≤ k * M) (hd0 : d ≠ 0)
    (hd : ‖d‖ ≤ k / 4) (hη : 0 < η) : ∀ᶠ t in 𝓝[≠] (0 : ℝ), 2 * (gainConst k M * ((volume (wulff u c)).toReal * curv areaFun u c z) -
      lossConst k * ‖d‖) - η ≤ (M : ℝ)⁻¹ * ∑ j : Fin M, (2 * covR (wulff u c) (turn M j d) - covR (wulff u (lineC c z t)) (turn M j d) -
        covR (wulff u (lineC c z (-t))) (turn M j d)) / t ^ 2 := by
  have h1 := D.eventually_mean_cutForm hBM hM hMk hd0 hd (half_pos hη)
  have hneg : Tendsto (fun t : ℝ => -t) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : ContinuousAt (fun t : ℝ => -t) 0 := by fun_prop
      simpa using this.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      simpa using ht
  have ev2 : ∀ᶠ t in 𝓝 (0 : ℝ), 16 * |t| ≤ 1 := by
    have : Continuous fun t : ℝ => 16 * |t| := by fun_prop
    exact this.continuousAt.eventually (eventually_le_nhds (by simp))
  filter_upwards [h1, hneg.eventually h1, ev2.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t a1 a2 a3 (a4 : t ≠ 0)
  have hdj : ∀ j : Fin M, ‖turn M j d‖ ≤ k / 4 := fun j => by rw [LinearIsometryEquiv.norm_map]; exact hd
  have M0 : (0 : ℝ) < M := by exact_mod_cast hM
  refine le_trans (show _ ≤ (M : ℝ)⁻¹ * ∑ j : Fin M, (cutForm α u c z (turn M j d) t + cutForm α u c z (turn M j d) (-t)) from ?_) ?_
  · rw [Finset.sum_add_distrib, mul_add]; linarith
  · refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (by positivity)
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact D.net.cutForm_le (fun i => (D.cut_lt (hdj j) i).le) (D.cut_line (hdj j) a3) (D.cut_line (hdj j) (by rwa [abs_neg])) a4

/-- The uniform lower bound of the second differences of the areas of the slices. -/
lemma neg_le_covR (hd : ‖d‖ ≤ k / 4) (ht : 16 * |t| ≤ 1) (ht0 : t ≠ 0) : -10000 ≤ (2 * covR (wulff u c) d - covR (wulff u (lineC c z t)) d -
    covR (wulff u (lineC c z (-t))) d) / t ^ 2 := by
  rw [le_div_iff₀ (by positivity)]
  have h := D.net.cutForm_le (fun i => (D.cut_lt hd i).le) (D.cut_line hd ht) (D.cut_line hd (t := -t) (by rwa [abs_neg])) ht0
  have h1 := D.neg_le_cutForm hd ht
  have h2 := D.neg_le_cutForm hd (t := -t) (by rwa [abs_neg])
  have : 0 < t ^ 2 := by positivity
  nlinarith

end NetData

end InverseConstants
