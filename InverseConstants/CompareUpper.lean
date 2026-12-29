/-
Copyright (c) 2026 YK-math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: YK-math
-/
module

public import InverseConstants.Dominate
public import InverseConstants.RestTotal

@[expose] public section

/-!
# The comparison of the midpoint deficits, upper half

For two bodies of the class, the midpoint deficit of the logarithmic chord integral of exponent `q` is at most a multiple of
the deficit of the area plus `(q - 1) (3 - q)` times the square of the distance. The constant depends only on a lower bound
for the ratios.
-/

open Set Filter Topology MeasureTheory
open scoped Pointwise

namespace InverseConstants

variable {k : ℝ}

lemma log_mid_le {a b m j P : ℝ} (hj : 0 < j) (hj1 : j ≤ 1) (ha : j ≤ a) (hb : j ≤ b) (hm : j ≤ m) (hP : 0 ≤ P)
    (h : 2 * m - a - b ≤ P) :
    2 * Real.log m - Real.log a - Real.log b ≤ (P + (a - m) ^ 2 + (b - m) ^ 2) / j ^ 2 := by
  have m0 := hj.trans_le hm
  have key : ∀ {x : ℝ}, j ≤ x → Real.log m - Real.log x ≤ (m - x) / m + (x - m) ^ 2 / j ^ 2 := fun {x} hx => by
    have x0 := hj.trans_le hx
    refine (log_sub_le_div x0 m0).trans ?_
    have e : (m - x) / x = (m - x) / m + (x - m) ^ 2 / (m * x) := by field_simp; ring
    rw [e]
    gcongr
    rw [sq]; exact mul_le_mul hm hx hj.le m0.le
  have h1 : (2 * m - a - b) / m ≤ P / j ^ 2 := by
    refine (div_le_div_of_nonneg_right h m0.le).trans (div_le_div_of_nonneg_left hP (by positivity) ?_)
    nlinarith
  have h2 := key ha
  have h3 := key hb
  have e : (2 * m - a - b) / m = (m - a) / m + (m - b) / m := by ring
  rw [add_div, add_div]
  linarith

/-- The numerical estimates for the factors. -/
lemma factor_bounds {D δ e : ℝ} (hD : 0 ≤ D) (hδ : 0 ≤ δ) (hDe : Real.exp D ≤ e) (hδe : Real.exp δ ≤ e) :
    2 * (Real.exp D * Real.cosh δ) ^ 2 + (Real.exp δ - (Real.exp δ)⁻¹) ^ 2 - 2 ≤ 8 * e ^ 4 * (D + δ ^ 2) ∧
      Real.exp δ ^ 2 - 1 ≤ 2 * δ * e ^ 2 := by
  have e1 : 1 ≤ e := (Real.one_le_exp hD).trans hDe
  have gen : ∀ {x : ℝ}, 0 ≤ x → Real.exp x ≤ e → Real.exp x ^ 2 - 1 ≤ 2 * x * e ^ 2 := fun {x} hx h => by
    have h1 := Real.add_one_le_exp (-(2 * x))
    have h2 : Real.exp (-(2 * x)) * Real.exp x ^ 2 = 1 := by rw [sq, ← Real.exp_add, ← Real.exp_add]; simp; ring
    have h3 : Real.exp x ^ 2 ≤ e ^ 2 := pow_le_pow_left₀ (Real.exp_pos x).le h 2
    have h4 := mul_le_mul_of_nonneg_right h1 (sq_nonneg (Real.exp x))
    nlinarith
  have hs0 : 0 ≤ Real.sinh δ := Real.sinh_nonneg_iff.2 hδ
  have hs : Real.sinh δ ≤ δ * e := by
    rw [Real.sinh_eq]
    have h1 := Real.add_one_le_exp (-(2 * δ))
    have h2 : Real.exp (-(2 * δ)) * Real.exp δ = Real.exp (-δ) := by rw [← Real.exp_add]; congr 1; ring
    have h4 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos δ).le
    nlinarith [mul_le_mul_of_nonneg_left hδe hδ]
  have hc : Real.cosh δ ≤ e := by
    rw [Real.cosh_eq]
    have : Real.exp (-δ) ≤ Real.exp δ := Real.exp_le_exp.2 (by linarith)
    linarith
  have hc0 := Real.cosh_pos δ
  have cs := Real.cosh_sq δ
  have e2 : Real.exp δ - (Real.exp δ)⁻¹ = 2 * Real.sinh δ := by rw [Real.sinh_eq, Real.exp_neg]; ring
  have s2 : Real.sinh δ ^ 2 ≤ δ ^ 2 * e ^ 2 := by rw [← mul_pow]; exact pow_le_pow_left₀ hs0 hs 2
  have c2 : Real.cosh δ ^ 2 ≤ e ^ 2 := pow_le_pow_left₀ hc0.le hc 2
  have g := gen hD hDe
  have e4 : e ^ 2 ≤ e ^ 4 := pow_le_pow_right₀ e1 (by norm_num)
  refine ⟨?_, gen hδ hδe⟩
  rw [e2]
  have h5 : (Real.exp D ^ 2 - 1) * Real.cosh δ ^ 2 ≤ 2 * D * e ^ 2 * e ^ 2 :=
    mul_le_mul g c2 (sq_nonneg _) (by positivity)
  have h6 : δ ^ 2 * e ^ 2 ≤ δ ^ 2 * e ^ 4 := mul_le_mul_of_nonneg_left e4 (sq_nonneg _)
  have h7 : 0 ≤ D * e ^ 4 := by positivity
  nlinarith

lemma deficit_arith {q x y z X Y Z a b s D T G : ℝ} (hq : 1 ≤ q) (hT : 0 ≤ D + T) (T0 : 0 ≤ T) (hG : 0 ≤ G)
    (h : (a + b) / 2 - s = D) (h1 : X / (q + 1) = x + a) (h2 : Y / (q + 1) = y + b) (h3 : Z / (q + 1) = z + s)
    (key : 2 * Z - X - Y ≤ G * (D + T)) : z - (x + y) / 2 ≤ (1 + G) * (D + T) := by
  have hq0 : 0 < q + 1 := by linarith
  have e : z - (x + y) / 2 = D + (2 * Z - X - Y) / (2 * (q + 1)) := by
    have : (2 * Z - X - Y) / (2 * (q + 1)) = Z / (q + 1) - (X / (q + 1) + Y / (q + 1)) / 2 := by field_simp; ring
    rw [this, h1, h2, h3, ← h]; ring
  have Z0 := mul_nonneg hG hT
  have : (2 * Z - X - Y) / (2 * (q + 1)) ≤ G * (D + T) := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  rw [e]; linarith

set_option maxHeartbeats 2000000 in
-- many explicit estimates in one place
/-- **The comparison proposition, upper half.** -/
theorem exists_deficit_le (hBM : ∀ q ∈ Icc (1 : ℝ) 3, LogBrunnMinkowski q) (hk : 0 < k) :
    ∃ C > 0, ∀ {K L : Set Plane}, IsBody K → IsBody L → Round k K → Round k L → ∀ q : Icc (1 : ℝ) 3,
      deficit (logChord (ExpLaw.single q).law) K L ≤
        C * (deficit areaFun K L + ((q : ℝ) - 1) * (3 - q) * logDist K L ^ 2) := by
  set j : ℝ := (k ^ 4 / 2) ^ 4 with hj
  have j0 : 0 < j := by positivity
  refine ⟨1 + 29 * k⁻¹ ^ 4 / j ^ 2, by positivity, fun {K L} hK hL rK rL q => ?_⟩
  have HA := logFunctional_logChord (ExpLaw.single expOne) hBM
  have hk1 : k ≤ 1 := by
    have := rK ((0 : ℝ) : Dir) ((0 : ℝ) : Dir)
    have h0 := hK.supp_pos ((0 : ℝ) : Dir)
    by_contra h; push Not at h; nlinarith
  have hf := hK.continuous_logSupp
  have hg := hL.continuous_logSupp
  have hm := continuous_interp hf hg (1 / 2)
  set m := interp (logSupp K) (logSupp L) (1 / 2) with hmdef
  have em : ∀ θ, m θ = (logSupp K θ + logSupp L θ) / 2 := fun θ => by rw [hmdef]; unfold interp; ring
  set M := wulff id m with hMdef
  have hM : IsBody M := isBody_wulff_id hm
  obtain ⟨i, i', hi, hi', hosc⟩ := exists_extreme (hg.sub hf)
  simp only [Pi.sub_apply] at hi hi' hosc
  have hδ : logDist K L = ((logSupp L i - logSupp K i) - (logSupp L i' - logSupp K i')) / 2 := hosc
  set δ := logDist K L with hδdef
  have lk : ∀ {X : Set Plane}, IsBody X → Round k X → ∀ θ φ, Real.log k + logSupp X θ ≤ logSupp X φ := fun {X} hX rX θ φ => by
    rw [logSupp, ← Real.log_mul hk.ne' (hX.supp_pos θ).ne']
    exact Real.log_le_log (mul_pos hk (hX.supp_pos θ)) (rX θ φ)
  have δ0 : 0 ≤ δ := by rw [hδ]; linarith [hi i']
  have δk : δ ≤ -Real.log k := by rw [hδ]; linarith [lk hK rK i' i, lk hL rL i i']
  -- the areas
  have dil : ∀ {X : Set Plane}, IsBody X → ∀ s, areaFun (Real.exp s • X) = areaFun X + s := fun hX s => HA.dilate hX s
  have cmp : ∀ {X : Set Plane}, IsBody X → ∀ {a b : ℝ}, (∀ θ, logSupp X θ ≤ m θ + b) → (∀ θ, m θ + a ≤ logSupp X θ) →
      areaFun X ≤ areaFun M + b ∧ areaFun M + a ≤ areaFun X := fun {X} hX a b h1 h2 => by
    constructor
    · rw [← dil hM]
      refine HA.mono hX (hM.exp_smul b) ?_
      rw [hMdef, smul_wulff]; conv_lhs => rw [← hX.wulff_logSupp]
      exact wulff_mono h1
    · rw [← dil hM]
      refine HA.mono (hM.exp_smul a) hX ?_
      rw [hMdef, smul_wulff]; conv_rhs => rw [← hX.wulff_logSupp]
      exact wulff_mono h2
  obtain ⟨k1, k2⟩ := cmp hK (a := -(logSupp L i - logSupp K i) / 2) (b := -(logSupp L i' - logSupp K i') / 2)
    (fun θ => by rw [em]; linarith [hi' θ]) (fun θ => by rw [em]; linarith [hi θ])
  obtain ⟨l1, l2⟩ := cmp hL (a := (logSupp L i' - logSupp K i') / 2) (b := (logSupp L i - logSupp K i) / 2)
    (fun θ => by rw [em]; linarith [hi θ]) (fun θ => by rw [em]; linarith [hi' θ])
  set D := deficit areaFun K L with hD
  have eD : D = areaFun M - (areaFun K + areaFun L) / 2 := rfl
  have D0 : 0 ≤ D := by
    have := HA.concave hK hL (t := 1 / 2) (by norm_num) (by norm_num)
    have e : areaFun M = areaFun (wulff id (interp (logSupp K) (logSupp L) (1 / 2))) := rfl
    rw [eD, e]; unfold areaFun; linarith
  have Dδ : D ≤ δ := by rw [eD, hδ]; linarith
  -- the normalization
  obtain ⟨o, -, ho, -, -⟩ := exists_extreme hm
  set s := -m o + 2 * Real.log k - Real.log 2 with hs
  have mlo : ∀ θ, 3 * Real.log k - Real.log 2 ≤ m θ + s := fun θ => by
    rw [hs, em, em]; linarith [lk hK rK o θ, lk hL rL o θ]
  have mhi : ∀ θ, m θ + s ≤ 2 * Real.log k - Real.log 2 := fun θ => by rw [hs]; linarith [ho θ]
  set a := s + (areaFun M - areaFun K) with ha
  set b := s + (areaFun M - areaFun L) with hb
  have bK : ∀ θ, |logSupp K θ + a - (m θ + s)| ≤ δ := fun θ => by
    rw [abs_le, ha, em, hδ]; constructor <;> linarith [hi θ, hi' θ]
  have bL : ∀ θ, |logSupp L θ + b - (m θ + s)| ≤ δ := fun θ => by
    rw [abs_le, hb, em, hδ]; constructor <;> linarith [hi θ, hi' θ]
  have wK : Real.exp a • K = wulff id fun θ => logSupp K θ + a := by
    conv_lhs => rw [← hK.wulff_logSupp, smul_wulff]
  have wL : Real.exp b • L = wulff id fun θ => logSupp L θ + b := by
    conv_lhs => rw [← hL.wulff_logSupp, smul_wulff]
  have wM : Real.exp s • M = wulff id fun θ => m θ + s := by rw [hMdef, smul_wulff]
  have hK' := hK.exp_smul a
  have hL' := hL.exp_smul b
  have hM' := hM.exp_smul s
  set K' := Real.exp a • K with hK'def
  set L' := Real.exp b • L with hL'def
  set M' := Real.exp s • M with hM'def
  have eb : Real.exp D * Real.cosh δ = Real.exp (D + Real.log (Real.cosh δ)) := by
    rw [Real.exp_add, Real.exp_log (Real.cosh_pos δ)]
  have ch : Real.cosh δ ≤ Real.exp δ := by
    rw [Real.cosh_eq]
    have : Real.exp (-δ) ≤ Real.exp δ := Real.exp_le_exp.2 (by linarith)
    linarith
  have e2 : Real.exp δ ^ 2 = Real.exp (2 * δ) := by rw [sq, ← Real.exp_add]; ring_nf
  have R : ∀ x ∈ Real.exp δ ^ 2 • M', ‖x‖ ≤ 1 / 2 := fun x hx => by
    rw [e2, wM, smul_wulff] at hx
    obtain ⟨θ, hθ⟩ := exists_proj_eq_norm x
    rw [← hθ]
    refine (hx θ).trans ?_
    have : (1 / 2 : ℝ) = Real.exp (-Real.log 2) := by rw [Real.exp_neg, Real.exp_log two_pos]; norm_num
    rw [this]; exact Real.exp_le_exp.2 (by linarith [mhi θ])
  have main := fun (q : Icc (1 : ℝ) 3) => restTot_add_le q.2 hK' hL' hM' (t := Real.exp δ) (β := Real.exp D * Real.cosh δ) (Real.one_le_exp δ0)
    (one_le_mul_of_one_le_of_one_le (Real.one_le_exp D0) (Real.one_le_cosh δ))
    (by rw [sq]; exact mul_le_mul (Real.exp_le_exp.2 Dδ) ch (Real.cosh_pos δ).le (Real.exp_pos _).le) R
    (by rw [wK, wM, smul_wulff]; exact wulff_mono fun θ => by linarith [(abs_le.1 (bK θ)).2])
    (by rw [wK, wM, smul_wulff]; exact wulff_mono fun θ => by linarith [(abs_le.1 (bK θ)).1])
    (by rw [wL, wM, smul_wulff]; exact wulff_mono fun θ => by linarith [(abs_le.1 (bL θ)).2])
    (by rw [wL, wM, smul_wulff]; exact wulff_mono fun θ => by linarith [(abs_le.1 (bL θ)).1])
    (fun x hx y hy => by
      rw [wK] at hx; rw [wL] at hy
      rw [eb, wM, smul_wulff]
      intro θ
      have h1 : proj θ x ≤ Real.exp (logSupp K θ + a) := hx θ
      have h2 : proj θ y ≤ Real.exp (logSupp L θ + b) := hy θ
      show proj θ _ ≤ _
      rw [proj_smul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have h3 := proj_add_le θ x y
      set P := logSupp K θ + a - (m θ + s) with hP
      set Q := logSupp L θ + b - (m θ + s) with hQ
      have ePQ : (P + Q) / 2 = D := by rw [hP, hQ, eD, ha, hb, em]; ring
      have c1 : Real.cosh ((P - Q) / 2) ≤ Real.cosh δ := Real.cosh_le_cosh.2 (by
        rw [abs_of_nonneg δ0, abs_le]
        have p1 := abs_le.1 (bK θ); have p2 := abs_le.1 (bL θ)
        constructor <;> linarith [p1.1, p1.2, p2.1, p2.2])
      have f1 : Real.exp (logSupp K θ + a) = Real.exp (m θ + s) * (Real.exp D * Real.exp ((P - Q) / 2)) := by
        rw [← Real.exp_add, ← Real.exp_add, ← ePQ]; congr 1; rw [hP]; ring
      have f2 : Real.exp (logSupp L θ + b) = Real.exp (m θ + s) * (Real.exp D * Real.exp (-((P - Q) / 2))) := by
        rw [← Real.exp_add, ← Real.exp_add, ← ePQ]; congr 1; rw [hQ]; ring
      rw [Real.exp_add (m θ + s), ← eb]
      calc 1 / 2 * proj θ (x + y) ≤ Real.exp (m θ + s) * (Real.exp D * Real.cosh ((P - Q) / 2)) := by
            rw [Real.cosh_eq]; rw [f1] at h1; rw [f2] at h2; linarith
        _ ≤ _ := by gcongr)
  -- the volumes agree
  have vol : ∀ {X Y : Set Plane}, IsBody X → IsBody Y → areaFun X = areaFun Y → (volume X).toReal = (volume Y).toReal :=
    fun {X Y} hX hY h => by
      rw [areaFun_eq hX, areaFun_eq hY] at h
      have p1 := hX.chordInt_pos (q := 1) (by constructor <;> norm_num)
      have p2 := hY.chordInt_pos (q := 1) (by constructor <;> norm_num)
      rw [hX.chordInt_one] at p1; rw [hY.chordInt_one] at p2
      have := Real.log_injOn_pos (mem_Ioi.2 p1) (mem_Ioi.2 p2) (by linarith)
      exact mul_left_cancel₀ Real.pi_pos.ne' this
  have vK : (volume K').toReal = (volume M').toReal := vol hK' hM' (by rw [hK'def, hM'def, dil hK, dil hM, ha]; ring)
  have vL : (volume L').toReal = (volume M').toReal := vol hL' hM' (by rw [hL'def, hM'def, dil hL, dil hM, hb]; ring)
  have sub : ∀ {c : Dir → ℝ}, (∀ θ, c θ ≤ m θ + s + 2 * δ) → ∀ x ∈ wulff id c, ‖x‖ ≤ 1 / 2 := fun h x hx =>
    R x (by rw [e2, wM, smul_wulff]; exact wulff_mono h hx)
  have RK : ∀ x ∈ K', ‖x‖ ≤ 1 / 2 := by rw [wK]; exact sub fun θ => by linarith [(abs_le.1 (bK θ)).2]
  have RL : ∀ x ∈ L', ‖x‖ ≤ 1 / 2 := by rw [wL]; exact sub fun θ => by linarith [(abs_le.1 (bL θ)).2]
  have RM : ∀ x ∈ M', ‖x‖ ≤ 1 / 2 := by rw [wM]; exact sub fun θ => by linarith
  have low : ∀ {X : Set Plane} {c : Dir → ℝ}, X = wulff id c → IsBody X → (∀ x ∈ X, ‖x‖ ≤ 1 / 2) →
      (∀ θ, m θ + s - δ ≤ c θ) → j ≤ chordInt q X := fun {X c} hX bX RX hc => by
    have h1 := le_chordInt (q := q) bX.measurableSet (by linarith [q.2.1]) (by norm_num) RX (r := k ^ 4 / 4) (by positivity) (by
      rw [hX]
      refine closedBall_subset_wulff fun θ => ?_
      have : 2 * (k ^ 4 / 4) = Real.exp (4 * Real.log k - Real.log 2) := by
        rw [Real.exp_sub, Real.exp_log two_pos, show 4 * Real.log k = Real.log (k ^ 4) by rw [Real.log_pow]; norm_num,
          Real.exp_log (by positivity)]; ring
      rw [this]; exact Real.exp_le_exp.2 (by linarith [hc θ, mlo θ]))
    have e : 2 * (k ^ 4 / 4) = k ^ 4 / 2 := by ring
    rw [e] at h1
    have k4 : k ^ 4 ≤ 1 := pow_le_one₀ hk.le hk1
    have h2 : (k ^ 4 / 2) ^ (3 : ℝ) ≤ (k ^ 4 / 2) ^ (q : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge (by positivity) (by linarith) q.2.2
    have h3 : (k ^ 4 / 2) ^ (3 : ℝ) = (k ^ 4 / 2) ^ 3 := by
      rw [← Real.rpow_natCast]; norm_num
    rw [h3] at h2
    refine le_trans ?_ h1
    calc j = 1 * (k ^ 4 / 2) * (k ^ 4 / 2) ^ 3 := by rw [hj]; ring
      _ ≤ _ := by gcongr; linarith [Real.pi_gt_three]
  have JK := low wK hK' RK fun θ => by linarith [(abs_le.1 (bK θ)).1]
  have JL := low wL hL' RL fun θ => by linarith [(abs_le.1 (bL θ)).1]
  have JM := low wM hM' RM fun θ => by linarith
  have j1 : j ≤ 1 := by
    have k4 : k ^ 4 ≤ 1 := pow_le_one₀ hk.le hk1
    exact pow_le_one₀ (by positivity) (by linarith)
  -- the remainders
  obtain ⟨r1, r2, r3⟩ := main q
  have r4 : restTot q L' ≤ Real.exp δ ^ 2 * restTot q M' ∧ restTot q M' ≤ Real.exp δ ^ 2 * restTot q L' := by
    have h := restTot_add_le q.2 hL' hL' hM' (t := Real.exp δ) (β := Real.exp δ) (Real.one_le_exp δ0) (Real.one_le_exp δ0)
      (by nlinarith [Real.one_le_exp δ0]) R
      (by rw [wL, wM, smul_wulff]; exact wulff_mono fun θ => by linarith [(abs_le.1 (bL θ)).2])
      (by rw [wL, wM, smul_wulff]; exact wulff_mono fun θ => by linarith [(abs_le.1 (bL θ)).1])
      (by rw [wL, wM, smul_wulff]; exact wulff_mono fun θ => by linarith [(abs_le.1 (bL θ)).2])
      (by rw [wL, wM, smul_wulff]; exact wulff_mono fun θ => by linarith [(abs_le.1 (bL θ)).1])
      (fun x hx y hy => by
        have hsub : L' ⊆ Real.exp δ • M' := by
          rw [wL, wM, smul_wulff]; exact wulff_mono fun θ => by linarith [(abs_le.1 (bL θ)).2]
        rw [smul_add]
        exact (hM'.exp_smul δ).convex (hsub hx) (hsub hy) (by norm_num) (by norm_num) (by norm_num))
    exact h.2
  have tK := restTot_eq q.2 hK' RK
  have tL := restTot_eq q.2 hL' RL
  have tM := restTot_eq q.2 hM' RM
  rw [vK] at tK; rw [vL] at tL
  have nK := restTot_nonneg q.2 RK
  have nL := restTot_nonneg q.2 RL
  have nM := restTot_nonneg q.2 RM
  set l := ((q : ℝ) - 1) * (3 - q) with hl
  have l0 : 0 ≤ l := mul_nonneg (by linarith [q.2.1]) (by linarith [q.2.2])
  have l1 : l ≤ 1 := by rw [hl]; nlinarith [sq_nonneg ((q : ℝ) - 2)]
  have up : ∀ {X : Set Plane}, IsBody X → (∀ x ∈ X, ‖x‖ ≤ 1 / 2) → restTot q X ≤ 4 / 3 * l := fun hX RX => by
    refine (restTot_le q.2 hX.measurableSet RX).trans ?_
    have := mul_le_mul_of_nonneg_right Real.pi_le_four (by positivity : 0 ≤ l / 3)
    linarith
  have uK := up hK' RK
  have uL := up hL' RL
  have uM := up hM' RM
  have ek : k⁻¹ = Real.exp (-Real.log k) := by rw [Real.exp_neg, Real.exp_log hk]
  obtain ⟨f1, f2⟩ := factor_bounds (e := k⁻¹) D0 δ0 (by rw [ek]; exact Real.exp_le_exp.2 (Dδ.trans δk))
    (by rw [ek]; exact Real.exp_le_exp.2 δk)
  set E := k⁻¹ with hE
  have E1 : 1 ≤ E := (one_le_inv₀ hk).2 hk1
  have T0 : 0 ≤ Real.exp δ ^ 2 - 1 := by nlinarith [Real.one_le_exp δ0]
  have diff : ∀ {x y : ℝ}, 0 ≤ x → 0 ≤ y → x ≤ 4 / 3 * l → y ≤ 4 / 3 * l → x ≤ Real.exp δ ^ 2 * y →
      y ≤ Real.exp δ ^ 2 * x → (y - x) ^ 2 ≤ 9 * E ^ 4 * (l * δ ^ 2) := fun {x y} hx hy h1 h2 h3 h4 => by
    have g1 := mul_le_mul f2 h1 hx (by positivity)
    have g2 := mul_le_mul f2 h2 hy (by positivity)
    have : (y - x) ^ 2 ≤ (2 * δ * E ^ 2 * (4 / 3 * l)) ^ 2 := sq_le_sq' (by linarith) (by linarith)
    refine this.trans ?_
    have l2 : l ^ 2 ≤ l := by nlinarith
    have := mul_le_mul_of_nonneg_left l2 (by positivity : 0 ≤ 64 / 9 * (E ^ 4 * δ ^ 2))
    have p : 0 ≤ E ^ 4 * δ ^ 2 * l := by positivity
    nlinarith
  have dK := diff nK nM uK uM r2 r3
  have dL := diff nL nM uL uM r4.1 r4.2
  have key := log_mid_le j0 j1 JK JL JM (P := 11 * E ^ 4 * (D + l * δ ^ 2)) (by positivity) (by
    have g := mul_le_mul f1 uM nM (by positivity)
    have h : l * D ≤ D := mul_le_of_le_one_left D0 l1
    have h' := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 32 / 3 * E ^ 4)
    have p : 0 ≤ E ^ 4 * D := by positivity
    have p' : 0 ≤ E ^ 4 * (l * δ ^ 2) := by positivity
    nlinarith)
  have eK : (chordInt q K' - chordInt q M') ^ 2 = (restTot q M' - restTot q K') ^ 2 := by rw [tK, tM]; ring
  have eL : (chordInt q L' - chordInt q M') ^ 2 = (restTot q M' - restTot q L') ^ 2 := by rw [tL, tM]; ring
  rw [eK, eL] at key
  have key2 : 2 * Real.log (chordInt q M') - Real.log (chordInt q K') - Real.log (chordInt q L') ≤
      29 * E ^ 4 / j ^ 2 * (D + l * δ ^ 2) := by
    refine key.trans ?_
    rw [div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have : 0 ≤ E ^ 4 * D := by positivity
    nlinarith
  have dq : ∀ {X : Set Plane}, IsBody X → ∀ s, logChord (ExpLaw.single q).law (Real.exp s • X) =
      logChord (ExpLaw.single q).law X + s := fun hX s => logChord_exp_smul (ExpLaw.single q).mem hX s
  have a1 := dq hK a
  have a2 := dq hL b
  have a3 := dq hM s
  rw [← hK'def, logChord_single] at a1
  rw [← hL'def, logChord_single] at a2
  rw [← hM'def, logChord_single] at a3
  have q1 := q.2.1
  have e : deficit (logChord (ExpLaw.single q).law) K L = logChord (ExpLaw.single q).law M -
    (logChord (ExpLaw.single q).law K + logChord (ExpLaw.single q).law L) / 2 := rfl
  rw [e]
  exact deficit_arith q1 (add_nonneg D0 (mul_nonneg l0 (sq_nonneg δ))) (mul_nonneg l0 (sq_nonneg δ))
    (by positivity) (by rw [ha, hb, eD]; ring) a1 a2 a3 key2

end InverseConstants
