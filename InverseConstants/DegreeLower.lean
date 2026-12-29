/-
Copyright (c) 2026 YK-math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: YK-math
-/
module

public import InverseConstants.NearOneCurv
public import InverseConstants.NearDiskLaw
public import InverseConstants.OneExponentBound

/-!
# The lower half of the degree formula

For every `κ₀ > 0` there is `c > 0` with `c (max (κ - 1 / √2) 0 + ∫ (q - 1) (3 - q) dν) ≤ bestConst ν κ` for all laws and all
`κ ∈ [κ₀, 1)`. The four-dimensional log-Brunn-Minkowski inequality enters as an explicit hypothesis.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal Pointwise

namespace InverseConstants

variable {ι : Type} [Fintype ι] {u : ι → Dir} {c z : ι → ℝ} {k κ γ : ℝ}

omit [Fintype ι] in
lemma nonempty_of_halfOsc (h : halfOsc z = 1) : Nonempty ι := by
  by_contra hn
  rw [not_nonempty_iff] at hn
  simp [halfOsc] at h

/-- The second variation does not change if a constant is subtracted from the velocity. -/
lemma LogFunctional.curv_sub_const {Φ : Set Plane → ℝ} {η : Set Plane → Measure Dir} (H : LogFunctional Φ η)
    (hP : IsPolygon u c) (z : ι → ℝ) (a : ℝ) : curv Φ u c (fun i => z i - a) = curv Φ u c z := by
  refine tendsto_nhds_unique (H.tendsto_curv hP fun i => z i - a) ((H.tendsto_curv hP z).congr fun t => ?_)
  have e : ∀ t : ℝ, Φ (wulff u fun i => c i + t * (z i - a)) = Φ (wulff u fun i => c i + t * z i) + -(t * a) := fun t => by
    rw [← H.dilate (isBody_all hP.bounded _), smul_wulff]
    congr 2; funext i; ring
  rw [e, e]; ring

omit [Fintype ι] in
lemma PolygonData.neg [Fintype ι] (H : PolygonData u c z k) : PolygonData u c (fun i => -z i) k where
  poly := H.poly
  k_pos := H.k_pos
  k_le := H.k_le
  ball := H.ball
  le := H.le
  osc := by
    have := nonempty_of_halfOsc H.osc
    obtain ⟨i, j, hi, hj, e⟩ := exists_halfOsc_eq z
    rw [halfOsc_eq_of (i := j) (j := i) (fun k => neg_le_neg (hj k)) (fun k => neg_le_neg (hi k)), ← H.osc, e]
    ring
  vel_le i := by rw [abs_neg]; exact H.vel_le i

/-- **The lower bound `c (κ - 1 / √2)` for exponents close to one.** -/
theorem PolygonData.curv_ge_near (hBM : ∀ q ∈ Icc (1 : ℝ) 3, LogBrunnMinkowski q) (h4 : VolumeLogBrunnMinkowski 4)
    (H : PolygonData u c z k) (hr : StrictRound κ (wulff u c)) (hκ : √2 * κ = 1 + √2 * γ) (hγ : 0 < γ) (hκ1 : κ < 1)
    (q : Icc (1 : ℝ) 3) (hq : 1 < (q : ℝ)) (hqγ : (q : ℝ) - 1 ≤ γ * k ^ 6 / 2 ^ 42) :
    k ^ 4 * γ / 2 ^ 23 ≤ curv (logChord (ExpLaw.single q).law) u c z := by
  have hk := H.k_pos
  have hne := nonempty_of_halfOsc H.osc
  have hκ0 : 0 ≤ κ := by
    have h1 : 0 < √2 * κ := by rw [hκ]; positivity
    exact (pos_of_mul_pos_right h1 (Real.sqrt_nonneg 2)).le
  obtain ⟨i, j, hi, hj, e⟩ := exists_halfOsc_eq z
  rw [H.osc] at e
  have hi1 : z i = 1 := by
    linarith [(abs_le.1 (H.vel_le i)).2, (abs_le.1 (H.vel_le j)).1]
  have hj1 : -z j = 1 := by linarith
  obtain ⟨x, hx, ex, fx⟩ := H.poly.exists_edge_point i
  obtain ⟨y, hy, ey, fy⟩ := H.poly.exists_edge_point j
  have LF := logFunctional_logChord (ExpLaw.single q) hBM
  refine LF.le_curv H.poly z ?_
  have ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioc 0 (k / 16) := Ioc_mem_nhdsGT (by positivity)
  filter_upwards [ev, eventually_round H.poly hκ0 hr z, eventually_round H.poly hκ0 hr fun i => -z i,
    (eventually_edge_point ex fx z).filter_mono nhdsWithin_le_nhds,
    (eventually_edge_point ey fy fun i => -z i).filter_mono nhdsWithin_le_nhds] with ε hε h1 h2 m1 m2
  have q0 : 0 < (q : ℝ) + 1 := by linarith
  have q3 := q.2.2
  have s1 : (fun i => c i + ε * -z i) = fun i => c i - ε * z i := by funext i; ring
  have s2 : (fun i => c i - ε * -z i) = fun i => c i + ε * z i := by funext i; ring
  rw [s1] at h2 m2
  rw [hi1, mul_one] at m1
  rw [hj1, mul_one] at m2
  have key : k ^ 4 * γ / 2 ^ 21 * ε ^ 2 ≤ 2 * Real.log (chordInt q (wulff u c)) -
      Real.log (chordInt q (wulff u fun i => c i - ε * z i)) - Real.log (chordInt q (wulff u fun i => c i + ε * z i)) := by
    rcases le_total (volume (wulff u fun i => c i + ε * z i)).toReal (volume (wulff u fun i => c i - ε * z i)).toReal
      with hv | hv
    · have G : GainData u c z k κ γ ε i x := ⟨H, hγ, hκ, hκ1, hε.1, by linarith [hε.2], h2.2, h1.2, hi1, ex, H.le x hx, m1, hv⟩
      exact G.deficit_ge hBM h4 hq hqγ
    · have G : GainData u c (fun i => -z i) k κ γ ε j y := ⟨H.neg, hγ, hκ, hκ1, hε.1, by linarith [hε.2],
        by rw [s2]; exact h1.2, by rw [s1]; exact h2.2, hj1, ey, H.le y hy, by rw [s1]; exact m2, by rw [s1, s2]; exact hv⟩
      have := G.deficit_ge hBM h4 hq hqγ
      rw [s1, s2] at this
      linarith
  simp only [logChord_single]
  rw [show 2 * (Real.log (chordInt q (wulff u c)) / ((q : ℝ) + 1)) -
      Real.log (chordInt q (wulff u fun i => c i - ε * z i)) / ((q : ℝ) + 1) -
      Real.log (chordInt q (wulff u fun i => c i + ε * z i)) / ((q : ℝ) + 1) =
      (2 * Real.log (chordInt q (wulff u c)) - Real.log (chordInt q (wulff u fun i => c i - ε * z i)) -
      Real.log (chordInt q (wulff u fun i => c i + ε * z i))) / ((q : ℝ) + 1) by ring, le_div_iff₀ q0]
  refine le_trans ?_ key
  calc _ ≤ k ^ 4 * γ / 2 ^ 23 * ε ^ 2 * 4 := by gcongr; linarith
    _ = _ := by ring

/-- At the exponent three the second variation is that of the area. -/
lemma curv_three (hP : IsPolygon u c) (z : ι → ℝ) {q : Icc (1 : ℝ) 3} (hq : (q : ℝ) = 3) :
    curv (logChord (ExpLaw.single q).law) u c z = curv areaFun u c z := by
  have e : (fun t : ℝ => logChord (ExpLaw.single q).law (wulff u fun i => c i + t * z i)) =
      fun t => (Real.log 3 / 4 - Real.log Real.pi / 2) + areaFun (wulff u fun i => c i + t * z i) := by
    funext t
    have hB := isBody_all hP.bounded fun i => c i + t * z i
    have V := hB.volume_toReal_pos
    rw [areaFun_eq hB, logChord_single, hq, hB.chordInt_three, Real.log_mul (by norm_num) (by positivity),
      Real.log_mul Real.pi_pos.ne' V.ne', Real.log_pow]
    push_cast; ring
  rw [curv, curv, e, iteratedDeriv_const_add two_pos]

/-- **The lower bound for normalized polygons and all exponents.** -/
theorem curv_ge_degree (hBM : ∀ q ∈ Icc (1 : ℝ) 3, LogBrunnMinkowski q) (h4 : VolumeLogBrunnMinkowski 4) (hk : 0 < k) :
    ∃ m > 0, ∀ {ι : Type} [Fintype ι] {u : ι → Dir} {c z : ι → ℝ} {κ : ℝ}, k ≤ κ → κ < 1 → StrictRound κ (wulff u c) →
      PolygonData u c z k → ∀ q : Icc (1 : ℝ) 3,
        m * (max (κ - 1 / √2) 0 + ((q : ℝ) - 1) * (3 - q)) ≤ curv (logChord (ExpLaw.single q).law) u c z := by
  obtain ⟨m, hm, h⟩ := curv_ge_endpoint hBM h4 hk
  set m1 := min 1 m * k ^ 6 / 2 ^ 42 with hm1
  have m10 : 0 < m1 := by positivity
  refine ⟨min m m1 / 2, by positivity, fun {ι _ u c z κ} hkκ hκ1 hr H q => ?_⟩
  classical
  have q1 : 0 ≤ (q : ℝ) - 1 := by linarith [q.2.1]
  have q3 : 0 ≤ 3 - (q : ℝ) := by linarith [q.2.2]
  have l0 : 0 ≤ ((q : ℝ) - 1) * (3 - q) := mul_nonneg q1 q3
  have a1 := h H q
  have LF := logFunctional_logChord (ExpLaw.single q) hBM
  suffices a2 : m1 * max (κ - 1 / √2) 0 ≤ curv (logChord (ExpLaw.single q).law) u c z by
    have b1 := mul_le_mul_of_nonneg_right (min_le_left m m1) l0
    have b2 := mul_le_mul_of_nonneg_right (min_le_right m m1) (le_max_right (κ - 1 / √2) 0)
    linarith
  rcases le_or_gt (κ - 1 / √2) 0 with hγ | hγ
  · rw [max_eq_right hγ, mul_zero]; exact LF.curv_nonneg H.poly z
  rw [max_eq_left hγ.le]
  set γ := κ - 1 / √2 with hγd
  have s0 : 0 < √2 := by positivity
  have hκγ : √2 * κ = 1 + √2 * γ := by rw [hγd]; field_simp; ring
  have hk1 := H.k_le
  have k6 : k ^ 6 ≤ k ^ 4 := pow_le_pow_of_le_one hk.le hk1 (by norm_num)
  have k62 : k ^ 6 ≤ k ^ 2 := pow_le_pow_of_le_one hk.le hk1 (by norm_num)
  have m11 : m1 ≤ k ^ 6 / 2 ^ 42 := by
    rw [hm1]
    have := mul_le_mul_of_nonneg_right (min_le_left 1 m) (pow_pos hk 6).le
    rw [one_mul] at this
    gcongr
  have m1m : m1 ≤ m * (k ^ 6 / 2 ^ 42) := by
    rw [hm1, mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (min_le_right 1 m) (by positivity)
  have κ0 : 0 < κ := hk.trans_le hkκ
  have hQ : k ^ 2 / 2 * γ ≤ curv areaFun u c z := by
    have h1 := curv_area_ge hBM H.poly κ0 (fun θ φ => (hr θ φ).le) H.osc
    rw [hκγ, add_sub_cancel_left, div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at h1
    have h2 : k ^ 2 ≤ κ ^ 2 := pow_le_pow_left₀ hk.le hkκ 2
    have h3 : (1 : ℝ) ≤ √2 := Real.one_le_sqrt.2 (by norm_num)
    have Q0 : 0 ≤ curv areaFun u c z := (logFunctional_logChord (ExpLaw.single expOne) hBM).curv_nonneg H.poly z
    have h4 : Real.pi * curv areaFun u c z ≤ 4 * curv areaFun u c z := mul_le_mul_of_nonneg_right Real.pi_le_four Q0
    have h5 : 1 * γ * (2 * k ^ 2) ≤ √2 * γ * (2 * κ ^ 2) := by gcongr
    linarith
  rcases eq_or_lt_of_le q.2.1 with h1 | h1
  · have e : q = expOne := Subtype.ext h1.symm
    rw [e]
    refine le_trans (mul_le_mul_of_nonneg_right (m11.trans ?_) hγ.le) hQ
    linarith [pow_pos hk 6]
  rcases le_or_gt ((q : ℝ) - 1) (γ * k ^ 6 / 2 ^ 42) with h2 | h2
  · refine le_trans ?_ (H.curv_ge_near hBM h4 hr hκγ hγ hκ1 q h1 h2)
    rw [mul_div_right_comm]
    refine mul_le_mul_of_nonneg_right (m11.trans ?_) hγ.le
    linarith [pow_pos hk 6]
  rcases le_or_gt (q : ℝ) 2 with h3 | h3
  · refine le_trans ?_ a1
    calc m1 * γ ≤ m * (k ^ 6 / 2 ^ 42) * γ := by gcongr
      _ = m * (γ * k ^ 6 / 2 ^ 42 * 1) := by ring
      _ ≤ _ := by gcongr; linarith
  rcases eq_or_lt_of_le q.2.2 with h5 | h5
  · rw [curv_three H.poly z h5]
    refine le_trans (mul_le_mul_of_nonneg_right (m11.trans ?_) hγ.le) hQ
    linarith [pow_pos hk 6]
  · refine le_trans ?_ (H.curv_ge_area hBM h4 q h5)
    calc m1 * γ ≤ k ^ 6 / 2 ^ 42 * γ := by gcongr
      _ ≤ k ^ 6 / 2 ^ 9 * γ := by gcongr <;> norm_num
      _ = k ^ 4 / 256 * 1 * (k ^ 2 / 2 * γ) := by ring
      _ ≤ _ := by gcongr; linarith

/-- Every polygon can be normalized without changing the second variation. -/
lemma exists_normalized_all (hk : 0 < k) (hkκ : k ≤ κ)
    (hκ1 : κ < 1) (hP : IsPolygon u c) (hr : StrictRound κ (wulff u c)) (hz : halfOsc z = 1) :
    ∃ (s a : ℝ), PolygonData u (fun i => c i + s) (fun i => z i - a) k ∧ StrictRound κ (wulff u fun i => c i + s) ∧
      ∀ {Φ : Set Plane → ℝ} {η : Set Plane → Measure Dir}, LogFunctional Φ η →
        curv Φ u (fun i => c i + s) (fun i => z i - a) = curv Φ u c z := by
  have hne := nonempty_of_halfOsc hz
  have hK := hP.isBody
  obtain ⟨θ, -, hθ, -, -⟩ := exists_extreme hK.continuous_supp
  set s := -logSupp (wulff u c) θ with hs
  have hP' : IsPolygon u fun i => c i + s := by
    refine ⟨(isBody_all hP.bounded _).compact.isBounded, fun i => ?_⟩
    obtain ⟨x, h1, h2⟩ := hP.edge i
    refine ⟨Real.exp s • x, fun j hj => ?_, ?_⟩ <;>
      rw [proj_smul, abs_of_pos (Real.exp_pos _), Real.exp_add, mul_comm (Real.exp (c _))]
    · exact mul_le_mul_of_nonneg_left (h1 j hj) (Real.exp_pos _).le
    · exact mul_lt_mul_of_pos_left h2 (Real.exp_pos _)
  have hK' := hP'.isBody
  have es : Real.exp s = (supp (wulff u c) θ)⁻¹ := by rw [hs, Real.exp_neg, hK.exp_logSupp]
  have hsupp : ∀ φ, supp (wulff u fun i => c i + s) φ = Real.exp s * supp (wulff u c) φ := fun φ => by
    rw [← smul_wulff]
    refine le_antisymm (supp_le_of_subset (hK.exp_smul s) hK subset_rfl φ) ?_
    have := supp_le_of_subset hK (hK.exp_smul s) (s := -s)
      (by rw [smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]) φ
    rw [Real.exp_neg, le_inv_mul_iff₀ (Real.exp_pos s)] at this
    exact this
  have hr' : StrictRound κ (wulff u fun i => c i + s) := fun φ ψ => by
    rw [hsupp, hsupp]
    have := mul_lt_mul_of_pos_left (hr φ ψ) (Real.exp_pos s)
    linarith
  have h1 : supp (wulff u fun i => c i + s) θ = 1 := by rw [hsupp, es, inv_mul_cancel₀ (hK.supp_pos θ).ne']
  obtain ⟨i, j, hi, hj, e⟩ := exists_halfOsc_eq z
  rw [hz] at e
  refine ⟨s, (z i + z j) / 2, ⟨hP', hk, hkκ.trans hκ1.le, ?_, ?_, ?_, ?_⟩, hr', ?_⟩
  · refine closedBall_subset hK' fun φ => ?_
    have := (hr' θ φ).le
    rw [h1, mul_one] at this
    exact hkκ.trans this
  · intro x hx
    refine mem_closedBall_zero_iff.1 (subset_closedBall hK' (r := 1) (fun φ => ?_) hx)
    rw [hsupp, es, inv_mul_le_iff₀ (hK.supp_pos θ), mul_one]
    exact hθ φ
  · rw [halfOsc_sub_const, hz]
  · intro l
    rw [abs_le]; constructor <;> linarith [hi l, hj l]
  · intro Φ η HΦ
    rw [HΦ.curv_add hP, HΦ.curv_sub_const hP]

lemma exists_normalized {Φ : Set Plane → ℝ} {η : Set Plane → Measure Dir} (HΦ : LogFunctional Φ η) (hk : 0 < k) (hkκ : k ≤ κ)
    (hκ1 : κ < 1) (hP : IsPolygon u c) (hr : StrictRound κ (wulff u c)) (hz : halfOsc z = 1) :
    ∃ (s a : ℝ), PolygonData u (fun i => c i + s) (fun i => z i - a) k ∧ StrictRound κ (wulff u fun i => c i + s) ∧
      curv Φ u (fun i => c i + s) (fun i => z i - a) = curv Φ u c z := by
  obtain ⟨s, a, H, h, e⟩ := exists_normalized_all hk hkκ hκ1 hP hr hz
  exact ⟨s, a, H, h, e HΦ⟩

/-- **The lower half of the degree formula for a single exponent.** -/
theorem exists_le_bestConst_single (hBM : ∀ q ∈ Icc (1 : ℝ) 3, LogBrunnMinkowski q) (h4 : VolumeLogBrunnMinkowski 4)
    (hk : 0 < k) : ∃ m > 0, ∀ (q : Icc (1 : ℝ) 3) (κ : ℝ), k ≤ κ → κ < 1 →
      m * (max (κ - 1 / √2) 0 + ((q : ℝ) - 1) * (3 - q)) ≤ bestConst (ExpLaw.single q) κ := by
  obtain ⟨m, hm, h⟩ := curv_ge_degree hBM h4 hk
  refine ⟨m, hm, fun q κ hkκ hκ1 => ?_⟩
  have hκ := (hk.trans_le hkκ).le
  rw [(threeInfima _ hBM hκ hκ1).2.2]
  refine le_csInf (nonempty_polygonValues hκ hκ1) ?_
  rintro _ ⟨ι, _, u, c, z, hP, hr, hz, rfl⟩
  obtain ⟨s, a, H, hr', e⟩ := exists_normalized (logFunctional_logChord (ExpLaw.single q) hBM) hk hkκ hκ1 hP hr hz
  rw [← e]
  exact h hkκ hκ1 hr' H q

/-- **The lower half of the degree formula.** For every lower bound of the ratio, the best constant is at least a multiple of
the distance of the ratio from the critical value plus the mean of `(q - 1) (3 - q)`, uniformly in the law. -/
theorem exists_le_bestConst (hBM : ∀ q ∈ Icc (1 : ℝ) 3, LogBrunnMinkowski q) (h4 : VolumeLogBrunnMinkowski 4)
    (hk : 0 < k) : ∃ m > 0, ∀ (P : ExpLaw) (κ : ℝ), k ≤ κ → κ < 1 →
      m * (max (κ - 1 / √2) 0 + endDefect P) ≤ bestConst P κ := by
  obtain ⟨m, hm, h⟩ := exists_le_bestConst_single hBM h4 hk
  refine ⟨m, hm, fun P κ hkκ hκ1 => ?_⟩
  have hκ := (hk.trans_le hkκ).le
  have hp := P.prob
  refine le_trans ?_ (integral_bestConst_le hBM P hκ hκ1)
  have hi := integrable_endDefect P
  calc _ = ∫ q, m * (max (κ - 1 / √2) 0 + (q - 1) * (3 - q)) ∂P.law := by
        rw [integral_const_mul, integral_add (integrable_const _) hi]; simp [endDefect]
    _ ≤ _ := by
        refine integral_mono_ae (((integrable_const _).add hi).const_mul m) (integrable_bestConst hBM P hκ hκ1) ?_
        filter_upwards [P.mem] with q hq
        have := h (expProj q) κ hkκ hκ1
        rwa [expProj_eq hq] at this

/-- **The degree formula, both halves.** -/
theorem bestConst_degree (hBM : ∀ q ∈ Icc (1 : ℝ) 3, LogBrunnMinkowski q) (h4 : VolumeLogBrunnMinkowski 4)
    (hk : 0 < k) : ∃ m C, 0 < m ∧ 0 < C ∧ ∀ (P : ExpLaw) (κ : ℝ), k ≤ κ → κ < 1 →
      m * (max (κ - 1 / √2) 0 + endDefect P) ≤ bestConst P κ ∧
      bestConst P κ ≤ C * (max (κ - 1 / √2) 0 + endDefect P) := by
  obtain ⟨m, hm, h1⟩ := exists_le_bestConst hBM h4 hk
  obtain ⟨C, hC, h2⟩ := exists_bestConst_le hBM
  exact ⟨m, C, hm, hC, fun P κ hkκ hκ1 => ⟨h1 P κ hkκ hκ1, h2 P κ (hk.le.trans hkκ) hκ1⟩⟩

end InverseConstants
