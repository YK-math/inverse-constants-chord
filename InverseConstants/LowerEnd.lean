/-
Copyright (c) 2026 YK-math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: YK-math
-/
module

public import InverseConstants.LowPolygon
public import InverseConstants.UpperEnd

@[expose] public section

/-!
# The lower end for a fixed ratio

For exponents `1 + e` close to one the best constant is at least `e` times the coefficient of the lower end, up to a small
multiple of `e`, uniformly for the ratios away from zero.
-/

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace InverseConstants

variable {ι : Type} {α c z : ι → ℝ} {i j : ι} {u : ι → Dir} {s k κ e θ ε : ℝ}

/-- The final estimate with real numbers. -/
lemma low_real {a b M e d G κE T B s : ℝ} (ha : 1 ≤ a) (hb : |b| ≤ a) (haM : 2 * a ≤ M) (he : 0 < e) (he1 : e ≤ 1) (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    (hG : 0 < G) (hG1 : 1 / (16 * M ^ 2 * e) ≤ G) (hG2 : G ≤ 8 * Real.pi / (a * e) * (1 + 2 * (a + |b| + 1) * e)) (hT : 0 ≤ T) (hB : 0 ≤ B)
    (hs : 0 ≤ s) (hκ : 0 ≤ κE)
    (h : -((2 + e) * κE) ≤ (8 * Real.pi / a * (-(2 * d) + 4 * e + 4 * (a + |b| + 1) * e) + T + B * s) / G) :
    e * (d - (3 * M + 256 * M ^ 2 * (4 + 6 * M) + 1 / 2) * e - 8 * M ^ 2 * T - 8 * M ^ 2 * B * s) ≤ κE := by
  have hpi := Real.pi_pos
  have ha0 : 0 < a := by linarith
  have hM : 0 < M := by linarith
  have b0 := abs_nonneg b
  set Q := 2 * (a + |b| + 1) with hQ
  have Q0 : 0 ≤ Q := by positivity
  have Q1 : Q ≤ 3 * M := by linarith
  have Bs : 0 ≤ B * s := by positivity
  set R := 8 * Real.pi / a * (4 * e + 4 * (a + |b| + 1) * e) + T + B * s with hR
  have pa : 8 * Real.pi / a ≤ 32 := by
    rw [div_le_iff₀ ha0]; linarith [Real.pi_le_four]
  have R1 : R ≤ 32 * ((4 + 6 * M) * e) + T + B * s := by
    have : 4 * e + 4 * (a + |b| + 1) * e ≤ (4 + 6 * M) * e := by nlinarith
    have h0 : 0 ≤ 4 * e + 4 * (a + |b| + 1) * e := by positivity
    have := mul_le_mul pa this h0 (by norm_num)
    linarith
  have R0 : 0 ≤ R := by positivity
  have gi : 1 / G ≤ 16 * M ^ 2 * e := by
    rw [div_le_iff₀ hG]
    have := mul_le_mul_of_nonneg_left hG1 (by positivity : 0 ≤ 16 * M ^ 2 * e)
    rwa [mul_one_div_cancel (by positivity)] at this
  have h1 : (8 * Real.pi / a * (-(2 * d) + 4 * e + 4 * (a + |b| + 1) * e) + T + B * s) / G = -(16 * Real.pi / a * d / G) + R * (1 / G) := by
    rw [hR]; field_simp; ring
  rw [h1] at h
  have h2 : 2 * e * d - 2 * e * (Q * e) ≤ 16 * Real.pi / a * d / G := by
    rw [le_div_iff₀ hG]
    rcases le_or_gt (2 * e * d - 2 * e * (Q * e)) 0 with hn | hn
    · exact (mul_nonpos_of_nonpos_of_nonneg hn hG.le).trans (by positivity)
    · refine (mul_le_mul_of_nonneg_left hG2 hn.le).trans ?_
      have k1 : (d - Q * e) * (1 + Q * e) ≤ d := by
        have : 0 ≤ Q * e := by positivity
        nlinarith
      calc _ = 16 * Real.pi / a * ((d - Q * e) * (1 + Q * e)) := by field_simp; ring
        _ ≤ _ := by gcongr
  have h3 : R * (1 / G) ≤ (32 * ((4 + 6 * M) * e) + T + B * s) * (16 * M ^ 2 * e) :=
    mul_le_mul R1 gi (by positivity) (R0.trans R1)
  have h4 : Q * e ≤ 3 * M * e := mul_le_mul_of_nonneg_right Q1 he.le
  have h5 := mul_le_mul_of_nonneg_left h4 he.le
  set X := 2 * d - 6 * M * e - 16 * M ^ 2 * (32 * ((4 + 6 * M) * e) + T + B * s) with hX
  have h6 : e * X ≤ (2 + e) * κE := by
    rw [hX]; linarith
  have h7 : e * (X / 2 - e / 2) ≤ κE := by
    rcases le_or_gt X 0 with hn | hn
    · exact (mul_nonpos_of_nonneg_of_nonpos he.le (by linarith)).trans hκ
    · have X2 : X ≤ 2 := by
        have : 0 ≤ 6 * M * e := by positivity
        have : 0 ≤ 16 * M ^ 2 * (32 * ((4 + 6 * M) * e) + T + B * s) := by positivity
        linarith
      have h8 : e * (X / 2 - e / 2) * (2 + e) ≤ e * X := by
        have : (X / 2 - e / 2) * (2 + e) ≤ X := by nlinarith
        calc _ = e * ((X / 2 - e / 2) * (2 + e)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left this he.le
      refine le_of_mul_le_mul_right (h8.trans (h6.trans (le_of_eq (mul_comm _ _)))) (by linarith)
  refine le_trans (mul_le_mul_of_nonneg_left (le_of_eq ?_) he.le) h7
  rw [hX]; ring

lemma dMinus_nonneg {H : ℝ} (hH : 0 < H) : 0 ≤ dMinus H := by
  have h1 : 0 ≤ Real.log (1 + H ^ 2) := Real.log_nonneg (by nlinarith [sq_nonneg H])
  have h2 : 0 ≤ Real.log (1 + H⁻¹ ^ 2) := Real.log_nonneg (by nlinarith [sq_nonneg H⁻¹])
  have := Real.pi_pos
  unfold dMinus; positivity

lemma continuousOn_dMinus : ContinuousOn dMinus (Ioi 0) := fun x hx => by
  have hx0 : x ≠ 0 := (mem_Ioi.1 hx).ne'
  have h1 : ContinuousAt (fun x : ℝ => x⁻¹) x := continuousAt_inv₀ hx0
  have h2 : (1 + x⁻¹ ^ 2 : ℝ) ≠ 0 := by positivity
  have h3 : (1 + x ^ 2 : ℝ) ≠ 0 := by positivity
  unfold dMinus
  exact ((((continuousAt_const.add (continuousAt_id.pow 2)).log h3).div continuousAt_id hx0).add
    (continuousAt_id.mul ((continuousAt_const.add (h1.pow 2)).log h2))).div_const _ |>.continuousWithinAt

/-- The coefficient of the lower end is uniformly continuous in the allowed error of the side ratio. -/
lemma exists_dMinus_sideBound (hk : 0 < k) (hε : 0 < ε) :
    ∃ s₀ > 0, ∀ κ, k ≤ κ → κ ≤ 1 / √2 → ∀ s, 0 ≤ s → s ≤ s₀ → dMinus (sideRatio κ) - ε ≤ dMinus (sideBound κ s) := by
  have hc : ContinuousOn dMinus (Icc 1 (2 / k)) := continuousOn_dMinus.mono fun x hx => one_pos.trans_le hx.1
  obtain ⟨d, hd, h⟩ := Metric.uniformContinuousOn_iff.1 (isCompact_Icc.uniformContinuousOn_of_continuous hc) ε hε
  refine ⟨min (1 / 16) (d / (64 * k⁻¹ ^ 2)), by positivity, fun κ hkκ hκ s hs hs0 => ?_⟩
  have s1 := hs0.trans (min_le_left _ _)
  have s2 := hs0.trans (min_le_right _ _)
  rw [le_div_iff₀ (by positivity)] at s2
  obtain ⟨a1, a2⟩ := sideBound_sub_le hk hkκ hκ hs (by linarith)
  have a0 := one_le_sideRatio (hk.trans_le hkκ) hκ
  have a3 := sideBound_le hk hkκ (s := s) (by linarith)
  have := h (sideRatio κ) ⟨a0, a1.trans a3⟩ (sideBound κ s) ⟨a0.trans a1, a3⟩ (by
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith)]; linarith)
  rw [Real.dist_eq] at this
  linarith [(abs_lt.1 this).2]

open scoped Pointwise in
lemma halfOsc_neg {ι : Type*} (z : ι → ℝ) : halfOsc (fun i => -z i) = halfOsc z := by
  have hr : range (fun i => -z i) = -range z := by
    ext x; simp only [mem_range, Set.mem_neg]; exact exists_congr fun i => neg_eq_iff_eq_neg
  have h1 : ⨆ i, -z i = -⨅ i, z i := by rw [iSup, hr, Real.sSup_neg]; rfl
  have h2 : ⨅ i, -z i = -⨆ i, z i := by rw [iInf, hr, Real.sInf_neg]; rfl
  rw [halfOsc, halfOsc, h1, h2]; ring

variable [Fintype ι] [DecidableEq ι]

/-- The constant of the errors of the order of the exponent. -/
noncomputable def lowK (k : ℝ) : ℝ := 3 * (4 / k) + 256 * (4 / k) ^ 2 * (4 + 6 * (4 / k)) + 1 / 2

/-- The second variation in the coordinates of two edges, for the right order of the edges. -/
lemma low_aux (hBM : ∀ q ∈ Icc (1 : ℝ) 3, LogBrunnMinkowski q) (D : PolygonData u c z k) (hθ : 0 < θ) (hθk : θ ≤ (1 / 2) ^ 2 * (k ^ 2 / 16) ^ 2)
    (q : Icc (1 : ℝ) 3) (hq : (q : ℝ) = 1 + e) (hα : ∀ k, (α k : Dir) = u k) (hij : Real.sin (α i - α j) ≠ 0) (hc : c j ≤ c i)
    (hr : Round κ (wulff u c)) (hkκ : k ≤ κ) (N : Near (coefP α c i j) (coefQ α c i j) z s) (hs : 64 * s ≤ 5) (he : 0 < e) (he1 : e ≤ 1) :
    e * (dMinus (sideBound κ s) - lowK k * e - 8 * (4 / k) ^ 2 * ((8 + 2 ^ 20) * lowT θ (1 / 2)) -
      8 * (4 / k) ^ 2 * lowB θ (1 / 2) (4 / k) * s) ≤ curv (logChord (ExpLaw.single q).law) u c z := by
  have hk := D.k_pos
  have hk1 := D.k_le
  have hP := D.poly
  have hκ := hk.trans_le hkκ
  have L := logFunctional_logChord (ExpLaw.single q) hBM
  obtain ⟨ha, hab⟩ := edge_sq (c := c) hij hc
  have hle := edgeA_le hα hij hc hP.isBody hκ hr N.sum_le
  have haM : 2 * edgeA α c i j ≤ 4 / k := by
    have := hle.trans (sideBound_le hk hkκ hs)
    calc _ ≤ 2 * (2 / k) := by linarith
      _ = _ := by ring
  have F : Frm (edgeA α c i j) (edgeB α i j) 1 (1 / 2) (4 / k) := frm_edge ha hab haM
  have hM1 : 1 ≤ 4 / k := by rw [le_div_iff₀ hk]; linarith
  have hJ := formJac_pos (c := c) hij
  have k2 : k ^ 2 ≤ 1 := pow_le_one₀ hk.le hk1
  have θ1 : θ ≤ (1 / 2) ^ 2 := hθk.trans (mul_le_of_le_one_right (by norm_num) (pow_le_one₀ (by positivity) (by linarith)))
  set a := edgeA α c i j with hae
  set b := edgeB α i j with hbe
  have ha1 : 1 ≤ a := by nlinarith [sq_nonneg b]
  have hba : |b| ≤ a := abs_le_of_sq_le_sq (by linarith) ha.le
  set P : ℝ → Set Plane := fun t => pcell (coefP α c i j) (coefQ α c i j) fun k => Real.exp (t * z k) with hPdef
  have P0 : P 0 = pcell (coefP α c i j) (coefQ α c i j) fun _ => 1 := by simp [hPdef]
  have mc : ∀ t : ℝ, MeasurableSet (P t) := fun t => (isClosed_cell _ _ _).measurableSet
  set C := (1 + e) * e / 2 * (Real.exp (c j) ^ (e - 2) * formJac α c i j ^ 2) with hCdef
  have C0 : 0 < C := by positivity
  have ch : ∀ t : ℝ, gEn e a b (P t) ≠ ∞ ∧ 0 < (gEn e a b (P t)).toReal ∧
      chordInt (1 + e) (wulff u fun k => c k + t * z k) = C * (gEn e a b (P t)).toReal := fun t => by
    have hB := isBody_all hP.bounded fun k => c k + t * z k
    have p := hB.chordInt_pos (q := 1 + e) (by rw [← hq]; exact q.2)
    have h1 := ofReal_chordInt_gEn hij he hB (mc t) (wulff_eq_preimage (y := z) hα hij t)
    have h2 : gEn e a b (P t) ≠ ∞ := fun h => by
      rw [← hae, ← hbe, h, ENNReal.mul_top (ENNReal.ofReal_pos.2 C0).ne'] at h1
      exact ENNReal.ofReal_ne_top h1
    have h3 : chordInt (1 + e) (wulff u fun k => c k + t * z k) = C * (gEn e a b (P t)).toReal := by
      have := congrArg ENNReal.toReal h1
      rwa [ENNReal.toReal_ofReal p.le, ENNReal.toReal_mul, ENNReal.toReal_ofReal C0.le] at this
    rw [h3] at p
    exact ⟨h2, pos_of_mul_pos_right p C0.le, h3⟩
  have l1 := tendsto_cell (i := i) (j := j) (α := α) L hP z 0 (w := 2 + e) (C := Real.log C) (F := fun A => Real.log (gEn e a b A).toReal) fun t _ => by
    simp only [sub_zero]
    obtain ⟨-, h2, h3⟩ := ch t
    rw [logChord_single, hq, h3, Real.log_mul C0.ne' h2.ne']
    have : 2 + e ≠ 0 := by linarith
    rw [show 1 + e + 1 = 2 + e by ring, mul_div_cancel₀ _ this]
  simp only [sub_zero] at l1
  have G := ch 0
  rw [P0] at G
  obtain ⟨G1, G2, -⟩ := G
  set g := (gEn e a b (pcell (coefP α c i j) (coefQ α c i j) fun _ => 1)).toReal with hg
  have hsp := N.pos
  have key : ∀ᶠ t : ℝ in 𝓝[>] 0, (Real.log (gEn e a b (pcell (coefP α c i j) (coefQ α c i j) fun k => Real.exp (t * z k))).toReal +
      Real.log (gEn e a b (pcell (coefP α c i j) (coefQ α c i j) fun k => Real.exp (-t * z k))).toReal - 2 * Real.log g) / t ^ 2 ≤
      (8 * Real.pi / a * (-(2 * dMinus (sideBound κ s)) + 4 * e + 6 * t + 4 * (a + |b| + 1) * e) + (8 + 2 ^ 20) * lowT θ (1 / 2) +
        lowB θ (1 / 2) (4 / k) * s) / g := by
    filter_upwards [Ioo_mem_nhdsGT hsp] with t ht
    have t2 : 0 < t ^ 2 := by have := ht.1; positivity
    have R := N.log_gEn_second (κ := k ^ 2 / 16) (t := t) hs hθ (θ1.trans (by norm_num)) he he1 F θ1 (by positivity) (by linarith) hθk hab hle ht.1 ht.2.le
      (ch t).1 (ch (-t)).1 G1 (ch t).2.1 (ch (-t)).2.1 G2 fun v hv =>
        D.covR_cell_le hBM hα hij F ht.1.le (by linarith [ht.2]) (by
          calc 4 / k * ‖v‖ ≤ 4 / k * (k ^ 2 / 16) := by gcongr
            _ = k / 4 := by field_simp; ring
            _ ≤ _ := by linarith)
    rw [div_le_iff₀ t2]
    refine R.trans (le_of_eq ?_)
    ring
  have lim2 : Tendsto (fun t : ℝ => (8 * Real.pi / a * (-(2 * dMinus (sideBound κ s)) + 4 * e + 6 * t + 4 * (a + |b| + 1) * e) + (8 + 2 ^ 20) * lowT θ (1 / 2) +
        lowB θ (1 / 2) (4 / k) * s) / g) (𝓝[>] 0) (𝓝 ((8 * Real.pi / a * (-(2 * dMinus (sideBound κ s)) + 4 * e + 4 * (a + |b| + 1) * e) +
          (8 + 2 ^ 20) * lowT θ (1 / 2) + lowB θ (1 / 2) (4 / k) * s) / g)) := by
    have h : Continuous fun t : ℝ => (8 * Real.pi / a * (-(2 * dMinus (sideBound κ s)) + 4 * e + 6 * t + 4 * (a + |b| + 1) * e) + (8 + 2 ^ 20) * lowT θ (1 / 2) +
        lowB θ (1 / 2) (4 / k) * s) / g := by fun_prop
    have := (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa only [mul_zero, add_zero] using this
  have fin := le_of_tendsto_of_tendsto l1 lim2 key
  have H0 : 0 < sideBound κ s := ha.trans_le hle
  have T0 : 0 ≤ lowT θ (1 / 2) := by
    have := ballInt_nonneg (3 / 2)
    unfold lowT; positivity
  have g1 : 1 / (16 * (4 / k) ^ 2 * e) ≤ g := by
    have := N.le_gEn hs he he1 F hM1
    exact (ENNReal.ofReal_le_iff_le_toReal G1).1 this
  have g2 : g ≤ 8 * Real.pi / (a * e) * (1 + 2 * (a + |b| + 1) * e) := by
    have hp := Real.pi_pos
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) (N.gEn_le he he1 ha hab)
  exact low_real ha1 hba haM he he1 (dMinus_nonneg H0) (dMinus_le_one H0) G2 g1 g2 (by positivity) (lowB_nonneg hθ F) hsp.le (L.curv_nonneg hP z) fin

omit [DecidableEq ι] in
/-- **The second variation at exponents close to one.** -/
theorem low_polygon (hBM : ∀ q ∈ Icc (1 : ℝ) 3, LogBrunnMinkowski q) (D : PolygonData u c z k) (hθ : 0 < θ) (hθk : θ ≤ (1 / 2) ^ 2 * (k ^ 2 / 16) ^ 2)
    (q : Icc (1 : ℝ) 3) (hq : (q : ℝ) = 1 + e) (hr : Round κ (wulff u c)) (hkκ : k ≤ κ) (hsp : 0 < s) (hsA : √(2 * curv areaFun u c z) ≤ s)
    (hs : 64 * s ≤ 5) (he : 0 < e) (he1 : e ≤ 1) :
    e * (dMinus (sideBound κ s) - lowK k * e - 8 * (4 / k) ^ 2 * ((8 + 2 ^ 20) * lowT θ (1 / 2)) -
      8 * (4 / k) ^ 2 * lowB θ (1 / 2) (4 / k) * s) ≤ curv (logChord (ExpLaw.single q).law) u c z := by
  classical
  choose α hα using fun k => QuotientAddGroup.mk_surjective (u k)
  have hα' : ∀ k, (α k : Dir) = u k := hα
  have L := logFunctional_logChord (ExpLaw.single q) hBM
  have hP := D.poly
  obtain ⟨i, j, hij, h2, hi, hj, H⟩ := exists_parallel hBM hP hα' D.osc hsA (by linarith)
  have b1 := abs_le.1 (D.vel_le i)
  have b2 := abs_le.1 (D.vel_le j)
  have z0 : (z i + z j) / 2 = 0 := by linarith
  rcases le_total (c j) (c i) with hc | hc
  · have N := near_of_parallel hij h2 hi hj hsp (by linarith) fun k => (H k).2
    simp only [z0, sub_zero] at N
    exact low_aux hBM D hθ hθk q hq hα' hij hc hr hkκ N hs he he1
  · have hji : Real.sin (α j - α i) ≠ 0 := by rw [← neg_sub, Real.sin_neg]; exact neg_ne_zero.2 hij
    have en : curv (logChord (ExpLaw.single q).law) u c (fun k => -z k) = curv (logChord (ExpLaw.single q).law) u c z := by
      rw [L.curv_eq hP, L.curv_eq hP, show (fun k => -z k) = -z from rfl, Matrix.mulVec_neg, neg_dotProduct_neg]
    have N := near_of_parallel (z := fun k => -z k) (c := c) hji (by linarith) (fun k => neg_le_neg (hj k)) (fun k => neg_le_neg (hi k)) hsp
      (by linarith) fun k => by
        obtain ⟨-, a1, a2⟩ := H k
        rw [(coef_swap (i := i) (j := j) k).1, (coef_swap (i := i) (j := j) k).2]
        refine ⟨by linarith, ?_⟩
        rw [← abs_neg]
        convert a2 using 2; ring
    have z0' : (-z j + -z i) / 2 = 0 := by linarith
    simp only [z0', sub_zero] at N
    have := low_aux hBM D.neg hθ hθk q hq hα' hji hc hr hkκ N hs he he1
    rwa [en] at this

omit [Fintype ι] [DecidableEq ι] in
/-- **The lower end, lower bound for a fixed ratio.** The volume inequality in dimension four is used for the polygons whose
area functional does not have a small second variation. -/
theorem exists_le_bestConst_low (hBM : ∀ q ∈ Icc (1 : ℝ) 3, LogBrunnMinkowski q) (h4 : VolumeLogBrunnMinkowski 4)
    (hk : 0 < k) (hε : 0 < ε) : ∃ e₀ > 0, ∀ q : Icc (1 : ℝ) 3, (q : ℝ) - 1 ≤ e₀ → ∀ κ, k ≤ κ → κ ≤ 1 / √2 →
      ((q : ℝ) - 1) * (dMinus (sideRatio κ) - ε) ≤ bestConst (ExpLaw.single q) κ := by
  have r2 : (1 : ℝ) / √2 < 1 := by
    rw [div_lt_one (by positivity)]; exact Real.lt_sqrt_of_sq_lt (by norm_num)
  by_cases hk1 : k ≤ 1
  swap
  · exact ⟨1, one_pos, fun q _ κ h1 h2 => by linarith⟩
  obtain ⟨m, hm, hA⟩ := exists_mul_curv_area_le hBM h4 hk
  obtain ⟨s₀, hs0, hd⟩ := exists_dMinus_sideBound hk (by positivity : 0 < ε / 4)
  -- the choice of the length of the truncation
  obtain ⟨θ, hθ, hθk, hθT⟩ : ∃ θ : ℝ, 0 < θ ∧ θ ≤ (1 / 2) ^ 2 * (k ^ 2 / 16) ^ 2 ∧ 8 * (4 / k) ^ 2 * ((8 + 2 ^ 20) * lowT θ (1 / 2)) ≤ ε / 4 := by
    have hc : Continuous fun θ : ℝ => 8 * (4 / k) ^ 2 * ((8 + 2 ^ 20) * lowT θ (1 / 2)) := by
      unfold lowT
      exact continuous_const.mul (continuous_const.mul (((Real.continuous_rpow_const (by norm_num)).mul continuous_const).mul continuous_const))
    have h0 := hc.tendsto 0
    have e0 : lowT 0 (1 / 2) = 0 := by rw [lowT, Real.zero_rpow (by norm_num), zero_mul, zero_mul]
    simp only [e0, mul_zero] at h0
    have h1 := (h0.mono_left (nhdsWithin_le_nhds (s := Ioi 0))).eventually_lt_const (show (0 : ℝ) < ε / 4 by positivity)
    have h2 : Ioo (0 : ℝ) ((1 / 2) ^ 2 * (k ^ 2 / 16) ^ 2) ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT (by positivity)
    obtain ⟨θ, a1, a2⟩ := (h1.and h2).exists
    exact ⟨θ, a2.1, a2.2.le, a1.le⟩
  set B := 8 * (4 / k) ^ 2 * |lowB θ (1 / 2) (4 / k)| with hB
  have B0 : 0 ≤ B := by positivity
  have K0 : 0 ≤ lowK k := by unfold lowK; positivity
  set s := min (min s₀ (5 / 64)) (ε / (4 * (B + 1))) with hs
  have sp : 0 < s := by positivity
  have s1 : s ≤ s₀ := (min_le_left _ _).trans (min_le_left _ _)
  have s2 : s ≤ 5 / 64 := (min_le_left _ _).trans (min_le_right _ _)
  have s3 : s ≤ ε / (4 * (B + 1)) := min_le_right _ _
  refine ⟨min (min 1 (ε / (4 * (lowK k + 1)))) (m * s ^ 2 / 2), by positivity, fun q hq κ hkκ hκ => ?_⟩
  have q1 := hq.trans ((min_le_left _ _).trans (min_le_left _ _))
  have q2 := hq.trans ((min_le_left _ _).trans (min_le_right _ _))
  have q3 := hq.trans (min_le_right _ _)
  have hκ0 := hk.trans_le hkκ
  have hκ1 := hκ.trans_lt r2
  have qb : 0 ≤ 3 - (q : ℝ) := by linarith [q.2.2]
  have qa : 0 ≤ (q : ℝ) - 1 := by linarith [q.2.1]
  have L := logFunctional_logChord (ExpLaw.single q) hBM
  have LA := logFunctional_logChord (ExpLaw.single expOne) hBM
  rw [(threeInfima _ hBM hκ0.le hκ1).2.2]
  refine le_csInf (nonempty_polygonValues hκ0.le hκ1) ?_
  rintro _ ⟨ι, _, u, c, z, hP, hr, hz, rfl⟩
  classical
  have hdh := dMinus_le_one (one_pos.trans_le (one_le_sideRatio hκ0 hκ))
  obtain ⟨σ, a, H, hr', e⟩ := exists_normalized_all hk hkκ hκ1 hP hr hz
  rw [← e L]
  rcases le_or_gt (√(2 * curv areaFun u c z)) s with hs' | hs'
  · rcases qa.eq_or_lt with h0 | h0
    · rw [← h0, zero_mul]; exact L.curv_nonneg H.poly _
    · refine le_trans ?_ (low_polygon hBM H hθ hθk q (e := q - 1) (by ring) (fun θ φ => (hr' θ φ).le) hkκ sp (by rw [e LA]; exact hs') (by linarith) h0 q1)
      refine mul_le_mul_of_nonneg_left ?_ qa
      have d1 := hd κ hkκ hκ s sp.le s1
      have d2 : lowK k * ((q : ℝ) - 1) ≤ ε / 4 := by
        calc _ ≤ (lowK k + 1) * (ε / (4 * (lowK k + 1))) := by gcongr; linarith
          _ = _ := by field_simp
      have d3 : 8 * (4 / k) ^ 2 * lowB θ (1 / 2) (4 / k) * s ≤ ε / 4 := by
        calc _ ≤ B * s := by rw [hB]; gcongr; exact le_abs_self _
          _ ≤ (B + 1) * (ε / (4 * (B + 1))) := by gcongr; linarith
          _ = _ := by field_simp
      linarith
  · have h1 := hA H q
    rw [e LA] at h1
    have h2 : s ^ 2 < 2 * curv areaFun u c z := (Real.lt_sqrt sp.le).1 hs'
    have h3 := mul_nonneg qa qb
    have h4 : m * (s ^ 2 / 2) ≤ m * (curv areaFun u c z + ((q : ℝ) - 1) * (3 - q)) := by gcongr; linarith
    have h5 : ((q : ℝ) - 1) * (dMinus (sideRatio κ) - ε) ≤ (q - 1) * 1 := by gcongr; linarith
    linarith

end InverseConstants
