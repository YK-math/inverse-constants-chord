/-
Copyright (c) 2026 YK-math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: YK-math
-/
module

public import InverseConstants.NetPoint
public import InverseConstants.DegreeLower

/-!
# Comparison of the second variations of the chord functional and of the area

The mean of the second differences of the areas of the slices is integrated over the translations and over the scales. For all
exponents `q` in `[1, 3]` the second variation of the logarithm of the chord integral is at least a fixed multiple of the
second variation of the logarithm of the area.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal Pointwise

namespace InverseConstants

/-! ### A lemma of Fatou type -/

lemma eventually_integral_ge {β : Type*} [MeasurableSpace β] {μ : Measure β} {l : Filter ℝ} [l.IsCountablyGenerated] {f : ℝ → β → ℝ}
    {g B : β → ℝ} (hf : ∀ᶠ t in l, Integrable (f t) μ) (hg : Integrable g μ) (hB : Integrable B μ)
    (h1 : ∀ᶠ t in l, ∀ᵐ x ∂μ, -B x ≤ f t x) (h2 : ∀ᵐ x ∂μ, ∀ η > 0, ∀ᶠ t in l, g x - η ≤ f t x) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ t in l, ∫ x, g x ∂μ - η ≤ ∫ x, f t x ∂μ := by
  have T : Tendsto (fun t => ∫ x, min (f t x) (g x) ∂μ) l (𝓝 (∫ x, g x ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => |g x| + |B x|) ?_ ?_ (hg.abs.add hB.abs) ?_
    · exact hf.mono fun t ht => (ht.inf hg).aestronglyMeasurable
    · filter_upwards [h1] with t ht
      filter_upwards [ht] with x hx
      rw [Real.norm_eq_abs, abs_le]
      have a1 := neg_abs_le (g x)
      have a2 := le_abs_self (g x)
      have a3 := le_abs_self (B x)
      have a4 := abs_nonneg (B x)
      have a5 := abs_nonneg (g x)
      exact ⟨le_min (by linarith) (by linarith), (min_le_right _ _).trans (by linarith)⟩
    · filter_upwards [h2] with x hx
      refine tendsto_order.2 ⟨fun b hb => ?_, fun b hb => Eventually.of_forall fun t => (min_le_right _ _).trans_lt hb⟩
      filter_upwards [hx ((g x - b) / 2) (by linarith)] with t ht
      exact lt_min (by linarith) hb
  filter_upwards [hf, T.eventually (eventually_gt_nhds (sub_lt_self _ hη))] with t h3 h4
  exact h4.le.trans (integral_mono (h3.inf hg) h3 fun x => min_le_left _ _)

variable {ι : Type} [Fintype ι] {u : ι → Dir} {α : ι → ℝ} {c z x y : ι → ℝ} {t s k η a q : ℝ} {d : Plane} {M : ℕ}

/-- The second difference of the volumes of pairs. -/
noncomputable def pairDefect (u : ι → Dir) (c z : ι → ℝ) (a t : ℝ) : ℝ :=
  (2 * pairVol (wulff u c) a - pairVol (wulff u (lineC c z t)) a - pairVol (wulff u (lineC c z (-t))) a) / t ^ 2

/-- The second difference of the areas of the slices. -/
noncomputable def covDefect (u : ι → Dir) (c z : ι → ℝ) (d : Plane) (t : ℝ) : ℝ :=
  (2 * covR (wulff u c) d - covR (wulff u (lineC c z t)) d - covR (wulff u (lineC c z (-t))) d) / t ^ 2

lemma eventually_small : ∀ᶠ t in 𝓝[≠] (0 : ℝ), 16 * |t| ≤ 1 := by
  have : Continuous fun t : ℝ => 16 * |t| := by fun_prop
  exact (this.continuousAt.eventually (eventually_le_nhds (by simp))).filter_mono nhdsWithin_le_nhds

namespace NetData

variable [DecidableEq ι] (D : NetData α u c z k)

include D

lemma isBody_line (t : ℝ) : IsBody (wulff u (lineC c z t)) := (D.net.congr _).isBody

lemma integrableOn_covDefect (a t : ℝ) : IntegrableOn (fun d => covDefect u c z d t) (Metric.closedBall 0 a) :=
  ((((D.poly.isBody.integrableOn_covR a).const_mul 2).sub ((D.isBody_line t).integrableOn_covR a)).sub
    ((D.isBody_line (-t)).integrableOn_covR a)).div_const _

lemma integral_covDefect (a t : ℝ) : ∫ d in Metric.closedBall 0 a, covDefect u c z d t = pairDefect u c z a t := by
  have i1 := (D.poly.isBody.integrableOn_covR a).const_mul 2
  have i2 := (D.isBody_line t).integrableOn_covR a
  have i3 := (D.isBody_line (-t)).integrableOn_covR a
  have i12 : IntegrableOn (fun d => 2 * covR (wulff u c) d - covR (wulff u (lineC c z t)) d) (Metric.closedBall 0 a) := i1.sub i2
  unfold covDefect pairDefect
  rw [integral_div, integral_sub i12 i3, integral_sub i1 i2, integral_const_mul]
  rfl

omit [Fintype ι] [DecidableEq ι] D in
lemma _root_.InverseConstants.setIntegral_turn (j : ℕ) (a : ℝ) (f : Plane → ℝ) :
    ∫ d in Metric.closedBall 0 a, f (turn M j d) = ∫ d in Metric.closedBall 0 a, f d := by
  have h := (turn M j).measurePreserving.setIntegral_preimage_emb (turn M j).toHomeomorph.measurableEmbedding f (Metric.closedBall 0 a)
  rw [← h]
  congr 2
  ext d
  simp

/-- The second difference of the volumes of pairs at a small scale. -/
lemma eventually_pairDefect (hBM : ∀ q ∈ Icc (1 : ℝ) 3, LogBrunnMinkowski q) (hM : 0 < M) (hMk : 4 * Real.pi ≤ k * M) (ha0 : 0 ≤ a)
    (ha : a ≤ k / 4) (hη : 0 < η) : ∀ᶠ t in 𝓝[≠] (0 : ℝ), 2 * (gainConst k M * ((volume (wulff u c)).toReal * curv areaFun u c z) -
      lossConst k * a) * (Real.pi * a ^ 2) - η ≤ pairDefect u c z a t := by
  have M0 : (0 : ℝ) < M := by exact_mod_cast hM
  have L0 : 0 ≤ lossConst k := by
    have := D.k_pos
    have := D.netConst_pos
    unfold lossConst; positivity
  set G := 2 * (gainConst k M * ((volume (wulff u c)).toReal * curv areaFun u c z) - lossConst k * a) with hG
  have iD : ∀ (t : ℝ) (j : ℕ), IntegrableOn (fun d => covDefect u c z (turn M j d) t) (Metric.closedBall 0 a) := fun t j => by
    have h := (turn M j).measurePreserving.integrableOn_comp_preimage (turn M j).toHomeomorph.measurableEmbedding
      (f := fun d => covDefect u c z d t) (s := Metric.closedBall 0 a)
    have e : turn M j ⁻¹' Metric.closedBall 0 a = Metric.closedBall 0 a := by ext d; simp
    rw [e] at h
    exact h.2 (D.integrableOn_covDefect a t)
  have iS : ∀ t, IntegrableOn (fun d => (M : ℝ)⁻¹ * ∑ j : Fin M, covDefect u c z (turn M j d) t) (Metric.closedBall 0 a) := fun t =>
    (integrable_finsetSum _ fun (j : Fin M) _ => iD t j).const_mul _
  have eS : ∀ t, ∫ d in Metric.closedBall 0 a, (M : ℝ)⁻¹ * ∑ j : Fin M, covDefect u c z (turn M j d) t = pairDefect u c z a t := fun t => by
    rw [integral_const_mul, integral_finsetSum _ fun (j : Fin M) _ => iD t j]
    simp only [setIntegral_turn _ _ fun d => covDefect u c z d t, D.integral_covDefect]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, inv_mul_cancel_left₀ M0.ne']
  have eG : ∫ _ in Metric.closedBall (0 : Plane) a, G = G * (Real.pi * a ^ 2) := by
    rw [setIntegral_const, smul_eq_mul, Measure.real, volume_closedBall_toReal ha0, mul_comm]
  have hfin : volume (Metric.closedBall (0 : Plane) a) ≠ ⊤ := measure_closedBall_lt_top.ne
  have key := eventually_integral_ge (μ := volume.restrict (Metric.closedBall (0 : Plane) a)) (l := 𝓝[≠] (0 : ℝ))
    (f := fun t d => (M : ℝ)⁻¹ * ∑ j : Fin M, covDefect u c z (turn M j d) t) (g := fun _ => G) (B := fun _ => 10000)
    (Eventually.of_forall iS) (integrableOn_const hfin) (integrableOn_const hfin) ?_ ?_ hη
  · filter_upwards [key] with t ht
    rwa [eG, eS] at ht
  · filter_upwards [eventually_small, self_mem_nhdsWithin] with t h1 (h2 : t ≠ 0)
    filter_upwards [ae_restrict_mem Metric.isClosed_closedBall.measurableSet] with d hd
    rw [mem_closedBall_zero_iff] at hd
    have : ∑ _j : Fin M, (-10000 : ℝ) ≤ ∑ j : Fin M, covDefect u c z (turn M j d) t := Finset.sum_le_sum fun j _ =>
      D.neg_le_covR (by rw [LinearIsometryEquiv.norm_map]; exact hd.trans ha) h1 h2
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    calc (-10000 : ℝ) = (M : ℝ)⁻¹ * (M * -10000) := by field_simp
      _ ≤ _ := by gcongr
  · filter_upwards [ae_restrict_mem Metric.isClosed_closedBall.measurableSet, ae_restrict_of_ae ae_ne_zero] with d hd hd0 η' hη'
    rw [mem_closedBall_zero_iff] at hd
    filter_upwards [D.eventually_mean_covR hBM hM hMk hd0 (hd.trans ha) hη'] with t ht
    refine le_trans (sub_le_sub_right ?_ _) ht
    have := mul_le_mul_of_nonneg_left hd L0
    rw [hG]; linarith

/-- The uniform bound at small scales. -/
lemma neg_le_pairDefect_small (ha0 : 0 ≤ a) (ha : a ≤ k / 4) (ht : 16 * |t| ≤ 1) (ht0 : t ≠ 0) :
    -(10000 * Real.pi * a ^ 2) ≤ pairDefect u c z a t := by
  have h := setIntegral_mono_on (f := fun _ => (-10000 : ℝ)) (integrableOn_const measure_closedBall_lt_top.ne)
    (D.integrableOn_covDefect a t) Metric.isClosed_closedBall.measurableSet fun d hd =>
      D.neg_le_covR (by rw [mem_closedBall_zero_iff] at hd; exact hd.trans ha) ht ht0
  rw [setIntegral_const, smul_eq_mul, Measure.real, volume_closedBall_toReal ha0, D.integral_covDefect] at h
  linarith

/-- The uniform bound at all scales. -/
lemma neg_le_pairDefect (h4 : VolumeLogBrunnMinkowski 4) (ha : 0 < a) (ht : 16 * |t| ≤ 1) (ht0 : t ≠ 0) :
    -16384 ≤ pairDefect u c z a t := by
  have hB := D.poly.isBody
  have hL := D.isBody_line t
  have hK := D.isBody_line (-t)
  have hz : ∀ i, |t * z i| ≤ 2 * |t| := fun i => by
    rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (D.vel i) (abs_nonneg _)
  have t0 := abs_nonneg t
  have vol : ∀ {t' : ℝ}, |t'| = |t| → IsBody (wulff u (lineC c z t')) → pairVol (wulff u (lineC c z t')) a ≤ 64 := fun {t'} h' hb => by
    have h1 : wulff u (lineC c z t') ⊆ Real.exp (2 * |t|) • wulff u c := wulff_sub_subset fun i => by
      have h3 : |t' * z i| ≤ 2 * |t| := by rw [abs_mul, h', ← abs_mul]; exact hz i
      have := le_abs_self (t' * z i)
      show c i + t' * z i ≤ _
      linarith
    have h2 := hB.volume_le_of_subset h1
    have h3 : Real.exp (2 * (2 * |t|)) ≤ 2 := by
      have e1 : Real.exp (2 * (2 * |t|)) ≤ Real.exp (1 / 2) := Real.exp_le_exp.2 (by linarith)
      have e2 := Real.add_one_le_exp (-(1 / 2) : ℝ)
      have e3 : Real.exp (1 / 2 : ℝ) * Real.exp (-(1 / 2)) = 1 := by rw [← Real.exp_add]; simp
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have h5 : (volume (wulff u (lineC c z t'))).toReal ≤ 8 := h2.trans (by
      calc _ ≤ 2 * (4 : ℝ) := mul_le_mul h3 D.volume_le ENNReal.toReal_nonneg (by norm_num)
        _ = 8 := by norm_num)
    refine (hb.pairVol_le_sq a).trans ?_
    calc _ ≤ (8 : ℝ) ^ 2 := pow_le_pow_left₀ ENNReal.toReal_nonneg h5 2
      _ = _ := by norm_num
  have s1 : wulff u (lineC c z t) ⊆ Real.exp (4 * |t|) • wulff u (lineC c z (-t)) := wulff_sub_subset fun i => by
    have := abs_le.1 (hz i)
    show c i + t * z i ≤ c i + -t * z i + 4 * |t|
    linarith [this.1, this.2]
  have s2 : wulff u (lineC c z (-t)) ⊆ Real.exp (4 * |t|) • wulff u (lineC c z t) := wulff_sub_subset fun i => by
    have := abs_le.1 (hz i)
    show c i + -t * z i ≤ c i + t * z i + 4 * |t|
    linarith [this.1, this.2]
  have p1 := hL.pairVol_le_of_subset hK (by positivity) s1 ha.le
  have p2 := hK.pairVol_le_of_subset hL (by positivity) s2 ha.le
  have m := half_add_le_sqrt' (s := 4 * (4 * |t|)) (M := 64) (pairVol_nonneg _ a) (pairVol_nonneg _ a) (by positivity) (by linarith)
    p1 p2 (vol rfl hL) (vol (abs_neg t) hK)
  have eK : lineC c z (-t) = fun i => c i - t * z i := by funext i; simp only [lineC]; ring
  have g := pairVol_mul_le h4 hK hL hB (fun x hx => by
    rw [eK] at hx hK
    exact mem_wulff_of_sq_le hK hL hx) ha ha
  rw [Real.sqrt_mul_self ha.le, mul_comm] at g
  have g' := Real.sqrt_le_iff.2 ⟨pairVol_nonneg _ _, g⟩
  have T : (4 * (4 * |t|)) ^ 2 / 2 * 64 = 8192 * t ^ 2 := by rw [mul_pow, mul_pow, sq_abs]; ring
  rw [T] at m
  rw [pairDefect, le_div_iff₀ (by positivity)]
  linarith

/-- The value of the lower bound for the integral over the scales. -/
lemma eventually_chordInt (hBM : ∀ q ∈ Icc (1 : ℝ) 3, LogBrunnMinkowski q) (h4 : VolumeLogBrunnMinkowski 4) (hM : 0 < M)
    (hMk : 4 * Real.pi ≤ k * M) (hq : 1 < q) (hq3 : q < 3) (hη : 0 < η) : ∀ᶠ t in 𝓝[≠] (0 : ℝ),
      (3 - q) * (k ^ 4 / 16 * gainConst k M * curv areaFun u c z) - (q - 1) * (12 * lossConst k + 400000 / k ^ 2) - η ≤
        (2 * chordInt q (wulff u c) - chordInt q (wulff u (lineC c z t)) - chordInt q (wulff u (lineC c z (-t)))) / t ^ 2 := by
  have hk := D.k_pos
  have hk1 := D.k_le
  have q1 : 0 < q - 1 := sub_pos.2 hq
  have q3 : 0 < 3 - q := sub_pos.2 hq3
  have M0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hp := Real.pi_pos
  have hB := D.poly.isBody
  have LA := logFunctional_logChord (ExpLaw.single expOne) hBM
  have Q0 : 0 ≤ curv areaFun u c z := LA.curv_nonneg D.poly z
  have L0 : 0 ≤ lossConst k := by have := D.netConst_pos; unfold lossConst; positivity
  have K0 : 0 ≤ gainConst k M := by unfold gainConst; positivity
  set V := (volume (wulff u c)).toReal with hV
  have V1 : k ^ 2 ≤ V := D.sum_len_sq.2.2
  set Q := curv areaFun u c z with hQ
  set A := q * (q - 1) * (3 - q) / 2 with hA
  have A0 : 0 < A := by positivity
  set a0 := k / 4 with ha0
  have a00 : 0 < a0 := by positivity
  have a01 : a0 ≤ 1 := by linarith
  set lo := Real.log a0 with hlo
  have elo : Real.exp lo = a0 := Real.exp_log a00
  have lo0 : lo ≤ 0 := Real.log_nonpos a00.le a01
  set R1 := (Iic lo).indicator (fun s => Real.exp ((q - 1) * s)) with hR1
  set R2 := (Ioi lo).indicator (fun s => Real.exp ((q - 3) * s)) with hR2
  have i1 : Integrable R1 := (integrableOn_exp_mul_Iic q1 _).integrable_indicator measurableSet_Iic
  have i2 : Integrable R2 := (integrableOn_exp_mul_Ioi (by linarith) _).integrable_indicator measurableSet_Ioi
  set R3 := (Iic lo).indicator (fun s => Real.exp (q * s)) with hR3
  have i3 : Integrable R3 := (integrableOn_exp_mul_Iic (by linarith) _).integrable_indicator measurableSet_Iic
  have e1 : ∫ s, R1 s = Real.exp ((q - 1) * lo) / (q - 1) := by
    rw [hR1, integral_indicator measurableSet_Iic, integral_exp_mul_Iic q1]
  have e2 : ∫ s, R2 s = Real.exp ((q - 3) * lo) / (3 - q) := by
    rw [hR2, integral_indicator measurableSet_Ioi, integral_exp_mul_Ioi (by linarith), ← neg_div_neg_eq, neg_neg]; congr 1; ring
  have e3 : ∫ s, R3 s = Real.exp (q * lo) / q := by
    rw [hR3, integral_indicator measurableSet_Iic, integral_exp_mul_Iic (by linarith)]
  have pt : ∀ s t, (2 * scaleDens q (wulff u c) s - scaleDens q (wulff u (lineC c z t)) s - scaleDens q (wulff u (lineC c z (-t))) s) / t ^ 2 =
      A * (Real.exp ((q - 3) * s) * pairDefect u c z (Real.exp s) t) := fun s t => by
    simp only [scaleDens, pairDefect, ← hA]; ring
  obtain ⟨iP, eP⟩ := hB.integral_scaleDens hq hq3
  have e4 : ∀ s : ℝ, Real.exp ((q - 3) * s) * Real.exp s ^ 2 = Real.exp ((q - 1) * s) := fun s => by
    rw [← Real.exp_natCast_mul, ← Real.exp_add]; congr 1; push_cast; ring
  have key := eventually_integral_ge (μ := volume) (l := 𝓝[≠] (0 : ℝ))
    (f := fun t s => (2 * scaleDens q (wulff u c) s - scaleDens q (wulff u (lineC c z t)) s - scaleDens q (wulff u (lineC c z (-t))) s) / t ^ 2)
    (g := fun s => A * (2 * Real.pi) * (gainConst k M * (V * Q)) * R1 s - A * (2 * Real.pi) * lossConst k * R3 s - A * 16384 * R2 s)
    (B := fun s => A * (10000 * Real.pi) * R1 s + A * 16384 * R2 s) ?_ (((i1.const_mul _).sub (i3.const_mul _)).sub (i2.const_mul _))
    ((i1.const_mul _).add (i2.const_mul _)) ?_ ?_ hη
  · filter_upwards [key] with t ht
    obtain ⟨iK, eK⟩ := (D.isBody_line t).integral_scaleDens hq hq3
    obtain ⟨iL, eL⟩ := (D.isBody_line (-t)).integral_scaleDens hq hq3
    have j1 : Integrable fun s => 2 * scaleDens q (wulff u c) s - scaleDens q (wulff u (lineC c z t)) s := (iP.const_mul 2).sub iK
    have j2 : Integrable fun s => A * (2 * Real.pi) * (gainConst k M * (V * Q)) * R1 s - A * (2 * Real.pi) * lossConst k * R3 s :=
      (i1.const_mul _).sub (i3.const_mul _)
    rw [integral_div, integral_sub j1 iL, integral_sub (iP.const_mul 2) iK, integral_const_mul, eP, eK, eL,
      integral_sub j2 (i2.const_mul _), integral_sub (i1.const_mul _) (i3.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul, e1, e2, e3] at ht
    refine le_trans (sub_le_sub_right ?_ _) ht
    have x1 : a0 ^ 2 ≤ Real.exp ((q - 1) * lo) := by
      rw [← elo, ← Real.exp_natCast_mul]; exact Real.exp_le_exp.2 (by push_cast; nlinarith)
    have x2 : Real.exp (q * lo) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    have x3 : Real.exp ((q - 3) * lo) ≤ (a0 ^ 2)⁻¹ := by
      rw [← elo, ← Real.exp_natCast_mul, ← Real.exp_neg]; exact Real.exp_le_exp.2 (by push_cast; nlinarith)
    have y1 : A * (2 * Real.pi) * (gainConst k M * (V * Q)) * (Real.exp ((q - 1) * lo) / (q - 1)) =
        (3 - q) * (q * Real.pi * gainConst k M * V * Q * Real.exp ((q - 1) * lo)) := by rw [hA]; field_simp
    have y2 : A * (2 * Real.pi) * lossConst k * (Real.exp (q * lo) / q) =
        (q - 1) * ((3 - q) * Real.pi * lossConst k * Real.exp (q * lo)) := by rw [hA]; field_simp
    have y3 : A * 16384 * (Real.exp ((q - 3) * lo) / (3 - q)) = (q - 1) * (8192 * q * Real.exp ((q - 3) * lo)) := by
      rw [hA]; field_simp; norm_num
    rw [y1, y2, y3]
    have z1 : k ^ 4 / 16 * gainConst k M * Q ≤ q * Real.pi * gainConst k M * V * Q * Real.exp ((q - 1) * lo) := by
      calc k ^ 4 / 16 * gainConst k M * Q = 1 * 1 * gainConst k M * k ^ 2 * Q * a0 ^ 2 := by rw [ha0]; ring
        _ ≤ _ := by gcongr; linarith [Real.pi_gt_three]
    have z2 : (3 - q) * Real.pi * lossConst k * Real.exp (q * lo) ≤ 12 * lossConst k := by
      calc _ ≤ 2 * 4 * lossConst k * 1 := by gcongr; linarith; exact Real.pi_le_four
        _ ≤ _ := by linarith
    have z3 : 8192 * q * Real.exp ((q - 3) * lo) ≤ 400000 / k ^ 2 := by
      calc _ ≤ 8192 * 3 * (a0 ^ 2)⁻¹ := by gcongr
        _ = 393216 / k ^ 2 := by rw [ha0]; field_simp; norm_num
        _ ≤ _ := by gcongr; norm_num
    have w1 := mul_le_mul_of_nonneg_left z1 q3.le
    have w2 := mul_le_mul_of_nonneg_left z2 q1.le
    have w3 := mul_le_mul_of_nonneg_left z3 q1.le
    linarith
  · refine Eventually.of_forall fun t => ?_
    obtain ⟨iK, -⟩ := (D.isBody_line t).integral_scaleDens hq hq3
    obtain ⟨iL, -⟩ := (D.isBody_line (-t)).integral_scaleDens hq hq3
    exact (((iP.const_mul 2).sub iK).sub iL).div_const _
  · filter_upwards [eventually_small, self_mem_nhdsWithin] with t h1 (h2 : t ≠ 0)
    refine Eventually.of_forall fun s => ?_
    simp only [pt]
    rcases le_or_gt s lo with hs | hs
    · have r1 : R1 s = Real.exp ((q - 1) * s) := indicator_of_mem (s := Iic lo) hs _
      have r2 : R2 s = 0 := indicator_of_notMem (s := Ioi lo) (by simpa using hs) _
      have := D.neg_le_pairDefect_small (Real.exp_pos s).le (by rw [← ha0, ← elo]; exact Real.exp_le_exp.2 hs) h1 h2
      rw [r1, r2, ← e4]
      calc _ = A * (Real.exp ((q - 3) * s) * -(10000 * Real.pi * Real.exp s ^ 2)) := by ring
        _ ≤ _ := by gcongr
    · have r1 : R1 s = 0 := indicator_of_notMem (s := Iic lo) (by simpa using hs) _
      have r2 : R2 s = Real.exp ((q - 3) * s) := indicator_of_mem (s := Ioi lo) hs _
      have := D.neg_le_pairDefect h4 (Real.exp_pos s) h1 h2
      rw [r1, r2]
      calc _ = A * (Real.exp ((q - 3) * s) * -16384) := by ring
        _ ≤ _ := by gcongr
  · refine Eventually.of_forall fun s η' hη' => ?_
    simp only [pt]
    rcases le_or_gt s lo with hs | hs
    · have r1 : R1 s = Real.exp ((q - 1) * s) := indicator_of_mem (s := Iic lo) hs _
      have r2 : R2 s = 0 := indicator_of_notMem (s := Ioi lo) (by simpa using hs) _
      have r3 : R3 s = Real.exp ((q - 1) * s) * Real.exp s := by
        rw [← Real.exp_add, show (q - 1) * s + s = q * s by ring]; exact indicator_of_mem (s := Iic lo) hs _
      have B0 : 0 < A * Real.exp ((q - 3) * s) := by positivity
      filter_upwards [D.eventually_pairDefect hBM hM hMk (Real.exp_pos s).le (by rw [← ha0, ← elo]; exact Real.exp_le_exp.2 hs)
        (div_pos hη' B0)] with t ht
      have := mul_le_mul_of_nonneg_left ht B0.le
      rw [mul_sub, mul_div_cancel₀ _ B0.ne'] at this
      rw [r1, r2, r3, ← e4]
      calc _ = _ := by ring
        _ ≤ _ := this
        _ = _ := by ring
    · have r1 : R1 s = 0 := indicator_of_notMem (s := Iic lo) (by simpa using hs) _
      have r3 : R3 s = 0 := indicator_of_notMem (s := Iic lo) (by simpa using hs) _
      have r2 : R2 s = Real.exp ((q - 3) * s) := indicator_of_mem (s := Ioi lo) hs _
      filter_upwards [eventually_small, self_mem_nhdsWithin] with t h1 (h2 : t ≠ 0)
      have := D.neg_le_pairDefect h4 (Real.exp_pos s) h1 h2
      rw [r1, r2, r3]
      calc _ ≤ A * (Real.exp ((q - 3) * s) * -16384) := by linarith
        _ ≤ _ := by gcongr

/-- The second variation for one exponent is almost a multiple of that of the area. -/
lemma le_curv (hBM : ∀ q ∈ Icc (1 : ℝ) 3, LogBrunnMinkowski q) (h4 : VolumeLogBrunnMinkowski 4) (hM : 0 < M)
    (hMk : 4 * Real.pi ≤ k * M) {q : Icc (1 : ℝ) 3} (hq : 1 < (q : ℝ)) (hq3 : (q : ℝ) < 3) :
      (3 - (q : ℝ)) * (k ^ 4 / 16 * gainConst k M * curv areaFun u c z) - ((q : ℝ) - 1) * (12 * lossConst k + 400000 / k ^ 2) ≤
        256 * curv (logChord (ExpLaw.single q).law) u c z := by
  have LF := logFunctional_logChord (ExpLaw.single q) hBM
  have hB := D.poly.isBody
  have pP := hB.chordInt_pos q.2
  have q0 : 0 < (q : ℝ) + 1 := by linarith
  set I0 := chordInt q (wulff u c) with hI0
  have I1 : I0 ≤ 64 := (chordInt_le_sixteen hB D.le hq hq3).trans (by linarith [Real.pi_le_four])
  set G := (3 - (q : ℝ)) * (k ^ 4 / 16 * gainConst k M * curv areaFun u c z) - ((q : ℝ) - 1) * (12 * lossConst k + 400000 / k ^ 2) with hG
  have C0 := LF.curv_nonneg D.poly z
  have P0 : 0 < I0 * ((q : ℝ) + 1) := by positivity
  suffices h : G ≤ I0 * ((q : ℝ) + 1) * curv (logChord (ExpLaw.single q).law) u c z by
    refine h.trans (mul_le_mul_of_nonneg_right ?_ C0)
    calc _ ≤ 64 * (4 : ℝ) := mul_le_mul I1 (by linarith) q0.le (by norm_num)
      _ = _ := by norm_num
  refine le_of_forall_sub_le fun η hη => ?_
  rw [← div_le_iff₀' P0]
  refine LF.le_curv D.poly z ?_
  have hsub : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] 0 := nhdsWithin_mono _ fun x (hx : 0 < x) => hx.ne'
  filter_upwards [(D.eventually_chordInt hBM h4 hM hMk hq hq3 hη).filter_mono hsub, self_mem_nhdsWithin] with t ht (t0 : 0 < t)
  have eK : (fun i => c i - t * z i) = lineC c z (-t) := by funext i; simp only [lineC]; ring
  rw [eK, show (fun i => c i + t * z i) = lineC c z t from rfl]
  have pK := (D.isBody_line (-t)).chordInt_pos q.2
  have pL := (D.isBody_line t).chordInt_pos q.2
  rw [← hG, le_div_iff₀ (by positivity), ← hI0] at ht
  simp only [logChord_single, ← hI0]
  have l1 := Real.log_le_sub_one_of_pos (div_pos pK pP)
  have l2 := Real.log_le_sub_one_of_pos (div_pos pL pP)
  rw [Real.log_div pK.ne' pP.ne'] at l1
  rw [Real.log_div pL.ne' pP.ne'] at l2
  rw [← sub_nonneg]
  have e : (2 * I0 - chordInt q (wulff u (lineC c z t)) - chordInt q (wulff u (lineC c z (-t)))) / I0 =
      2 - chordInt q (wulff u (lineC c z (-t))) / I0 - chordInt q (wulff u (lineC c z t)) / I0 := by field_simp; ring
  have h5 : (G - η) * t ^ 2 / I0 ≤ 2 * Real.log I0 - Real.log (chordInt q (wulff u (lineC c z (-t)))) - Real.log (chordInt q (wulff u (lineC c z t))) := by
    refine (div_le_div_of_nonneg_right ht pP.le).trans ?_
    rw [e]; linarith
  have h6 := div_le_div_of_nonneg_right h5 q0.le
  have e7 : (G - η) * t ^ 2 / I0 / ((q : ℝ) + 1) = (G - η) / (I0 * ((q : ℝ) + 1)) * t ^ 2 := by field_simp
  rw [e7] at h6
  rw [sub_nonneg]
  refine h6.trans (le_of_eq ?_)
  ring

end NetData

/-- **The comparison of the second variation of the chord functional with that of the area**, uniformly in the exponent. -/
theorem exists_mul_curv_area_le (hBM : ∀ q ∈ Icc (1 : ℝ) 3, LogBrunnMinkowski q) (h4 : VolumeLogBrunnMinkowski 4) (hk : 0 < k) :
    ∃ m > 0, ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {u : ι → Dir} {c z : ι → ℝ}, PolygonData u c z k →
      ∀ q : Icc (1 : ℝ) 3, m * (curv areaFun u c z + ((q : ℝ) - 1) * (3 - q)) ≤ curv (logChord (ExpLaw.single q).law) u c z := by
  obtain ⟨m, hm, h⟩ := curv_ge_endpoint hBM h4 hk
  obtain ⟨M, hM⟩ := exists_nat_gt (4 * Real.pi / k)
  have hp := Real.pi_pos
  have M0 : (0 : ℝ) < M := lt_trans (by positivity) hM
  have M0' : 0 < M := by exact_mod_cast M0
  have hMk : 4 * Real.pi ≤ k * M := by rw [div_lt_iff₀ hk] at hM; linarith
  set c1 := k ^ 4 / 16 * gainConst k M with hc1
  have c10 : 0 < c1 := by unfold gainConst at hc1; rw [hc1]; positivity
  set c2 := 12 * lossConst k + 400000 / k ^ 2 with hc2
  have c20 : 0 < c2 := by unfold lossConst netConst at hc2; rw [hc2]; positivity
  -- a common bound for the curvature of the area
  set K := c2 / m + 256 with hK
  have K0 : 0 < K := by positivity
  set m1 := min (min (c1 / K) (k ^ 4 / 256)) 1 with hm1
  have m10 : 0 < m1 := by positivity
  refine ⟨min (m1 / 2) (m / 2), by positivity, fun {ι _ _ u c z} H q => ?_⟩
  have LF := logFunctional_logChord (ExpLaw.single q) hBM
  have LA := logFunctional_logChord (ExpLaw.single expOne) hBM
  have Q0 : 0 ≤ curv areaFun u c z := LA.curv_nonneg H.poly z
  have C0 := LF.curv_nonneg H.poly z
  have E := h H q
  have q1 : 0 ≤ (q : ℝ) - 1 := by linarith [q.2.1]
  have q3 : 0 ≤ 3 - (q : ℝ) := by linarith [q.2.2]
  suffices S : (q : ℝ) = 1 ∨ m1 * curv areaFun u c z ≤ curv (logChord (ExpLaw.single q).law) u c z by
    have S' : m1 * curv areaFun u c z ≤ curv (logChord (ExpLaw.single q).law) u c z := by
      rcases S with S | S
      · have : q = expOne := Subtype.ext S
        rw [this]
        calc _ ≤ 1 * curv areaFun u c z := mul_le_mul_of_nonneg_right (min_le_right _ _) Q0
          _ = _ := one_mul _
      · exact S
    calc _ ≤ m1 / 2 * curv areaFun u c z + m / 2 * (((q : ℝ) - 1) * (3 - q)) := by
          rw [mul_add]; gcongr
          · exact min_le_left _ _
          · exact min_le_right _ _
      _ ≤ _ := by linarith
  rcases eq_or_lt_of_le q.2.1 with hq | hq
  · exact Or.inl hq.symm
  right
  rcases eq_or_lt_of_le q.2.2 with hq3 | hq3
  · rw [curv_three H.poly z hq3]
    exact mul_le_of_le_one_left Q0 (min_le_right _ _)
  rcases le_or_gt (q : ℝ) 2 with hq2 | hq2
  · -- the normalized velocity
    set w := weight areaFun u c with hw
    have hw1 : ∑ i, w i = 1 := sum_weight_area H.poly
    have hw0 : ∀ i, 0 ≤ w i := LA.weight_nonneg H.poly
    set μ := ∑ i, w i * z i with hμ
    have μ1 : |μ| ≤ 1 := by
      calc |μ| ≤ ∑ i, |w i * z i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i, w i := Finset.sum_le_sum fun i _ => by
          rw [abs_mul, abs_of_nonneg (hw0 i)]; exact mul_le_of_le_one_right (hw0 i) (H.vel_le i)
        _ = 1 := hw1
    choose α hα using fun i => QuotientAddGroup.mk_surjective (u i)
    have D : NetData α u c (fun i => z i - μ) k :=
      { poly := H.poly, ang := hα, k_pos := hk, k_le := H.k_le, ball := H.ball, le := H.le
        vel := fun i => (abs_sub _ _).trans (by linarith [H.vel_le i])
        mean := by
          show ∑ i, w i * (z i - μ) = 0
          simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, ← hμ]; ring }
    have R := D.le_curv hBM h4 M0' hMk hq hq3
    rw [LF.curv_sub_const H.poly, LA.curv_sub_const H.poly, ← hc1, ← hc2] at R
    have r1 : (q : ℝ) - 1 ≤ curv (logChord (ExpLaw.single q).law) u c z / m := by
      rw [le_div_iff₀ hm]
      refine le_trans ?_ E
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right q1 (by linarith)) hm.le
    have r2 : c1 * curv areaFun u c z ≤ K * curv (logChord (ExpLaw.single q).law) u c z := by
      have t1 : c1 * curv areaFun u c z ≤ (3 - (q : ℝ)) * (c1 * curv areaFun u c z) :=
        le_mul_of_one_le_left (by positivity) (by linarith)
      have t2 := mul_le_mul_of_nonneg_right r1 c20.le
      have t3 : curv (logChord (ExpLaw.single q).law) u c z / m * c2 = c2 / m * curv (logChord (ExpLaw.single q).law) u c z := by ring
      rw [hK, add_mul]; linarith
    calc _ ≤ c1 / K * curv areaFun u c z := mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _)) Q0
      _ = c1 * curv areaFun u c z / K := by ring
      _ ≤ _ := by rw [div_le_iff₀' K0]; exact r2
  · refine le_trans (mul_le_mul_of_nonneg_right ?_ Q0) (H.curv_ge_area hBM h4 q hq3)
    refine ((min_le_left _ _).trans (min_le_right _ _)).trans ?_
    exact le_mul_of_one_le_right (by positivity) (by linarith)

end InverseConstants
