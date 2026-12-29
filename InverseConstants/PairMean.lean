/-
Copyright (c) 2026 YK-math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: YK-math
-/
module

public import InverseConstants.SliceArea

/-!
# The mean of the volumes of pairs at a fixed scale

After normalization of the areas, the arithmetic mean of the volumes of pairs at the scale `a` exceeds the volume for the
polygon in the middle by at most a second order term, and there is a gain at the small scales.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal Pointwise

namespace InverseConstants

variable {K L P : Set Plane} {ι : Type} [Fintype ι] {u : ι → Dir} {c z : ι → ℝ} {a k r t ε τ s q κ γ : ℝ}

lemma half_add_le_sqrt {F G m : ℝ} (hF : F ∈ Icc (1 / 2 : ℝ) 1) (hG : G ∈ Icc (1 / 2 : ℝ) 1) (hm : |F - G| ≤ m) :
    (F + G) / 2 ≤ √(F * G) + m ^ 2 / 4 := by
  have hz2 : (F - G) ^ 2 ≤ m ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hm 2
  have p1 : 1 / 2 ≤ √(F * G) := Real.le_sqrt_of_sq_le (by nlinarith [hF.1, hG.1])
  have p2 := Real.sq_sqrt (show 0 ≤ F * G by nlinarith [hF.1, hG.1])
  nlinarith [sq_nonneg (F - G), hF.1, hG.1]

lemma half_add_le_sqrt' {x y M : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : 0 ≤ s) (hs1 : s ≤ 1) (h1 : x ≤ Real.exp s * y)
    (h2 : y ≤ Real.exp s * x) (hM : x ≤ M) (hM' : y ≤ M) : (x + y) / 2 ≤ √(x * y) + s ^ 2 / 2 * M := by
  have key : ∀ {x y : ℝ}, 0 ≤ x → 0 ≤ y → x ≤ Real.exp s * y → y ≤ M → y ≤ x → (√x - √y) ^ 2 ≤ s ^ 2 * M := fun {x y} hx hy h1 hM h => by
    have e : Real.exp s = Real.exp (s / 2) ^ 2 := by rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
    have h3 : √x ≤ Real.exp (s / 2) * √y := by
      rw [← Real.sqrt_sq (Real.exp_pos (s / 2)).le, ← Real.sqrt_mul (sq_nonneg _), ← e]; exact Real.sqrt_le_sqrt h1
    have h4 : Real.exp (s / 2) - 1 ≤ s := by
      have := Real.abs_exp_sub_one_le (x := s / 2) (by rw [abs_of_nonneg (by linarith)]; linarith)
      rw [abs_of_nonneg (show 0 ≤ s / 2 by linarith)] at this
      linarith [le_abs_self (Real.exp (s / 2) - 1)]
    have h5 := Real.sqrt_le_sqrt h
    have h6 := Real.sqrt_nonneg y
    have h7 : √x - √y ≤ s * √y := by nlinarith
    calc _ ≤ (s * √y) ^ 2 := pow_le_pow_left₀ (sub_nonneg.2 h5) h7 2
      _ = s ^ 2 * y := by rw [mul_pow, Real.sq_sqrt hy]
      _ ≤ _ := by gcongr
  have sx := Real.sq_sqrt hx
  have sy := Real.sq_sqrt hy
  rw [Real.sqrt_mul hx]
  rcases le_total y x with h | h
  · nlinarith [key hx hy h1 hM' h]
  · nlinarith [key hy hx h2 hM h]

/-- The normalized arithmetic mean of two quantities attached to `K` and `L`. -/
noncomputable def pairMean (K L : Set Plane) (x y : ℝ) : ℝ :=
  √((volume K).toReal * (volume L).toReal) * ((x / (volume K).toReal + y / (volume L).toReal) / 2)

lemma pairMean_mul (r x y : ℝ) : pairMean K L (r * x) (r * y) = r * pairMean K L x y := by
  unfold pairMean; ring

/-- The geometric mean is below the normalized arithmetic mean. -/
lemma sqrt_le_pairMean (hK : IsBody K) (hL : IsBody L) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : √(x * y) ≤ pairMean K L x y := by
  have k := hK.volume_toReal_pos
  have l := hL.volume_toReal_pos
  have e : x * y = ((volume K).toReal * (volume L).toReal) * ((x / (volume K).toReal) * (y / (volume L).toReal)) := by field_simp
  rw [e, Real.sqrt_mul (by positivity), pairMean]
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩) (Real.sqrt_nonneg _)
  nlinarith [sq_nonneg (x / (volume K).toReal - y / (volume L).toReal)]

lemma pairMean_covR_le (hK : IsBody K) (hL : IsBody L) (hr : 0 < r) (hb : Metric.closedBall 0 r ⊆ K)
    (hb' : Metric.closedBall 0 r ⊆ L) (h0 : 0 ≤ s) (hs : 4 * s ≤ 1) (h : K ⊆ Real.exp s • L) (h' : L ⊆ Real.exp s • K)
    {d : Plane} (hd : 4 * ‖d‖ ≤ r) :
    pairMean K L (covR K d) (covR L d) ≤ √(covR K d * covR L d) +
      √((volume K).toReal * (volume L).toReal) * (64 * s ^ 2 * ‖d‖ ^ 2 / r ^ 2) := by
  have k := hK.volume_toReal_pos
  have l := hL.volume_toReal_pos
  have hd' : ‖d‖ ≤ r := by linarith [norm_nonneg d]
  have x1 := hK.relLoss_le hr hb hd'
  have x2 := hL.relLoss_le hr hb' hd'
  have n1 := hK.relLoss_nonneg d
  have n2 := hL.relLoss_nonneg d
  have hf : 2 / r * ‖d‖ ≤ 1 / 2 := by rw [div_mul_eq_mul_div, div_le_iff₀ hr]; linarith
  have w1 := hK.relLoss_le_of_subset hL h0 h h' d (ρ := 1) zero_le_one
  have w2 := hL.relLoss_le_of_subset hK h0 h' h d (ρ := 1) zero_le_one
  rw [one_smul, max_self, mul_one] at w1 w2
  have e1 : Real.exp (4 * s) - 1 ≤ 8 * s := by
    have := Real.abs_exp_sub_one_le (x := 4 * s) (by rw [abs_of_nonneg (by linarith)]; exact hs)
    rw [abs_of_nonneg (show 0 ≤ 4 * s by linarith)] at this
    linarith [le_abs_self (Real.exp (4 * s) - 1)]
  have hm : |(1 - relLoss K d) - (1 - relLoss L d)| ≤ 8 * s * (2 / r * ‖d‖) := by
    have y1 : (Real.exp (4 * s) - 1) * relLoss L d ≤ 8 * s * (2 / r * ‖d‖) := mul_le_mul e1 x2 n2 (by linarith)
    have y2 : (Real.exp (4 * s) - 1) * relLoss K d ≤ 8 * s * (2 / r * ‖d‖) := mul_le_mul e1 x1 n1 (by linarith)
    rw [abs_le]; constructor <;> linarith
  have key := half_add_le_sqrt (F := 1 - relLoss K d) (G := 1 - relLoss L d) ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hm
  have S0 := Real.sqrt_nonneg ((volume K).toReal * (volume L).toReal)
  have h1 := mul_le_mul_of_nonneg_left key S0
  rw [pairMean, hK.covR_eq, hL.covR_eq, mul_div_cancel_left₀ _ k.ne', mul_div_cancel_left₀ _ l.ne',
    show (volume K).toReal * (1 - relLoss K d) * ((volume L).toReal * (1 - relLoss L d)) =
      ((volume K).toReal * (volume L).toReal) * ((1 - relLoss K d) * (1 - relLoss L d)) by ring, Real.sqrt_mul (by positivity) (_ * _)]
  refine h1.trans (le_of_eq ?_)
  field_simp; ring

lemma pairMean_pairVol_le (hK : IsBody K) (hL : IsBody L) (h0 : 0 ≤ s) (hs : 6 * s ≤ 1) (h : K ⊆ Real.exp s • L)
    (h' : L ⊆ Real.exp s • K) (ha : 0 ≤ a) {M : ℝ} (hM : (volume K).toReal ≤ M) (hM' : (volume L).toReal ≤ M) :
    pairMean K L (pairVol K a) (pairVol L a) ≤ √(pairVol K a * pairVol L a) +
      √((volume K).toReal * (volume L).toReal) * (18 * s ^ 2 * M) := by
  have k := hK.volume_toReal_pos
  have l := hL.volume_toReal_pos
  have p1 := hK.pairVol_le_of_subset hL h0 h ha
  have p2 := hL.pairVol_le_of_subset hK h0 h' ha
  have v1 := hK.volume_le_of_subset h'
  have v2 := hL.volume_le_of_subset h
  have n1 := pairVol_nonneg K a
  have n2 := pairVol_nonneg L a
  have q1 : pairVol K a / (volume K).toReal ≤ (volume K).toReal := by rw [div_le_iff₀ k, ← sq]; exact hK.pairVol_le_sq a
  have q2 : pairVol L a / (volume L).toReal ≤ (volume L).toReal := by rw [div_le_iff₀ l, ← sq]; exact hL.pairVol_le_sq a
  have rat : ∀ {x y v w : ℝ}, 0 < v → 0 < w → 0 ≤ y → x ≤ Real.exp (4 * s) * y → w ≤ Real.exp (2 * s) * v →
      x / v ≤ Real.exp (6 * s) * (y / w) := fun {x y v w} hv hw hy h1 h2 => by
    rw [div_le_iff₀ hv]
    calc x ≤ Real.exp (4 * s) * y := h1
      _ = Real.exp (4 * s) * (y / w * w) := by rw [div_mul_cancel₀ _ hw.ne']
      _ ≤ Real.exp (4 * s) * (y / w * (Real.exp (2 * s) * v)) := by gcongr
      _ = Real.exp (4 * s) * Real.exp (2 * s) * (y / w) * v := by ring
      _ = _ := by rw [← Real.exp_add]; ring_nf
  have key := half_add_le_sqrt' (s := 6 * s) (div_nonneg n1 k.le) (div_nonneg n2 l.le) (by linarith) hs (rat k l n2 p1 v1) (rat l k n1 p2 v2)
    (q1.trans hM) (q2.trans hM')
  have h1 := mul_le_mul_of_nonneg_left key (Real.sqrt_nonneg ((volume K).toReal * (volume L).toReal))
  have e : pairVol K a * pairVol L a = ((volume K).toReal * (volume L).toReal) *
      ((pairVol K a / (volume K).toReal) * (pairVol L a / (volume L).toReal)) := by field_simp
  rw [pairMean, e, Real.sqrt_mul (by positivity) (_ * _)]
  refine h1.trans (le_of_eq ?_)
  ring

/-- Integration of a gain on the slices. -/
lemma pairMean_pairVol_le_of_slices (hK : IsBody K) (hL : IsBody L) (hP : IsBody P) (hr : 0 < r) (hb : Metric.closedBall 0 r ⊆ K)
    (hb' : Metric.closedBall 0 r ⊆ L) (h0 : 0 ≤ s) (hs : 4 * s ≤ 1) (h : K ⊆ Real.exp s • L) (h' : L ⊆ Real.exp s • K)
    (ha : 0 ≤ a) (har : 4 * a ≤ r) {B : Set Plane} (hB : MeasurableSet B) (hBa : B ⊆ Metric.closedBall 0 a) {η : ℝ}
    (H : ∀ d ∈ Metric.closedBall (0 : Plane) a, √(covR K d * covR L d) ≤ covR P d - B.indicator (fun _ => η) d) :
    pairMean K L (pairVol K a) (pairVol L a) ≤ pairVol P a - η * (volume B).toReal +
      √((volume K).toReal * (volume L).toReal) * (64 * s ^ 2 * a ^ 2 / r ^ 2) * (Real.pi * a ^ 2) := by
  have iK := hK.integrableOn_covR a
  have iL := hL.integrableOn_covR a
  have iP := hP.integrableOn_covR a
  have hfin : volume (Metric.closedBall (0 : Plane) a) ≠ ∞ := measure_closedBall_lt_top.ne
  have iB : IntegrableOn (B.indicator fun _ => η) (Metric.closedBall 0 a) := (integrableOn_const hfin).indicator hB
  set S := √((volume K).toReal * (volume L).toReal) with hS
  have S0 : 0 ≤ S := Real.sqrt_nonneg _
  have e : pairMean K L (pairVol K a) (pairVol L a) = ∫ d in Metric.closedBall (0 : Plane) a, pairMean K L (covR K d) (covR L d) := by
    simp only [pairMean, pairVol]
    rw [integral_const_mul, integral_div, integral_add (iK.div_const _) (iL.div_const _), integral_div, integral_div]
  have iM : IntegrableOn (fun d => pairMean K L (covR K d) (covR L d)) (Metric.closedBall 0 a) := by
    simp only [pairMean]
    exact (((iK.div_const _).add (iL.div_const _)).div_const 2).const_mul _
  have iPB : IntegrableOn (fun d => covR P d - B.indicator (fun _ => η) d) (Metric.closedBall 0 a) := iP.sub iB
  rw [e]
  refine (setIntegral_mono_on (g := fun d => covR P d - B.indicator (fun _ => η) d + S * (64 * s ^ 2 * a ^ 2 / r ^ 2)) iM
    (iPB.add (integrableOn_const hfin)) Metric.isClosed_closedBall.measurableSet fun d hd => ?_).trans (le_of_eq ?_)
  · have hd' := hd
    rw [mem_closedBall_zero_iff] at hd'
    refine (pairMean_covR_le hK hL hr hb hb' h0 hs h h' (by linarith)).trans (add_le_add (H d hd) ?_)
    gcongr
  · rw [integral_add iPB (integrableOn_const hfin), integral_sub iP iB, setIntegral_const, setIntegral_indicator hB,
      inter_eq_self_of_subset_right hBa, setIntegral_const, Measure.real, Measure.real, volume_closedBall_toReal ha, pairVol]
    simp only [smul_eq_mul]; ring

end InverseConstants
