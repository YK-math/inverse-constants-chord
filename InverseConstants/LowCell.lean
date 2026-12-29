/-
Copyright (c) 2026 YK-math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: YK-math
-/
module

public import InverseConstants.LowPair
public import InverseConstants.BodySecond

/-!
# The truncated energy of a polygon close to a square

The second difference of the energy of the truncated kernel for a polygon close to the square is bounded above by the coefficient
of the lower end, up to an error of the order of the distance to the square.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace InverseConstants

variable {a b m M t e θ H s : ℝ} {ι : Type} [Fintype ι] {p q y : ι → ℝ}

/-- The constant of the comparison with the square. -/
noncomputable def lowCmp (θ m M : ℝ) : ℝ :=
  secConst * kerConst (2 / θ ^ 2) m M + 8 * (3 * lowSec θ M * (ballVol * (layerConst + 9 * ballInt (5 / 2))))

lemma lowCmp_nonneg (hθ : 0 < θ) (F : Frm a b 1 m M) : 0 ≤ lowCmp θ m M := by
  have := kerConst_nonneg (k := 2 / θ ^ 2) (by positivity) F
  have := lowSec_nonneg hθ M
  have := ballInt_nonneg (5 / 2)
  have := ballVol_nonneg
  have := layerConst_nonneg
  have := secConst_nonneg
  unfold lowCmp; positivity

/-- **The second difference of the truncated energy of a polygon close to the square.** -/
theorem Near.dbl_low_second (N : Near p q y s) (hs : 64 * s ≤ 5) (hθ : 0 < θ) (hθ1 : θ ≤ 1) (he : 0 < e) (he1 : e ≤ 1) (F : Frm a b 1 m M)
    (hθm : θ ≤ m ^ 2) (hab : 1 + b ^ 2 ≤ a ^ 2) (hH : a ≤ H) (ht0 : 0 ≤ t) (hts : t ≤ s) :
    dbl (lowKer e θ a b) (pcell p q fun k => Real.exp (t * y k)) + dbl (lowKer e θ a b) (pcell p q fun k => Real.exp (-t * y k)) -
      2 * dbl (lowKer e θ a b) (pcell p q fun _ => 1) ≤
      8 * Real.pi / a * t ^ 2 * (-(2 * dMinus H) + 4 * e + 6 * t + 4 * (a + |b| + 1) * e) +
      8 * t ^ 2 * (θ ^ (1 / 4 : ℝ) * m ^ (-(5 / 2) : ℝ) * ballInt (3 / 2)) + lowCmp θ m M * s * t ^ 2 := by
  have hat : |t| = t := abs_of_nonneg ht0
  have hsp := N.pos
  have ht8 : |t| ≤ 1 / 8 := by rw [hat]; linarith
  have K := ker_lowKer hθ hθ1 he he1 F
  have hC := kerConst_nonneg (k := 2 / θ ^ 2) (by positivity) F
  have hL := lowSec_nonneg hθ M
  have t2 := sq_nonneg t
  set P := pcell p q fun _ => (1 : ℝ) with hP
  have mP : MeasurableSet P := (isClosed_cell p q _).measurableSet
  have hP2 : ∀ y ∈ P, ‖y‖ ≤ 2 := fun y hy => norm_le_of_unitSq (N.cell_subset hy)
  have hP4 : ∀ y ∈ P, ‖y‖ ≤ 4 := fun y hy => (hP2 y hy).trans (by norm_num)
  have hR2 : ∀ y ∈ unitSq, ‖y‖ ≤ 2 := fun y hy => norm_le_of_unitSq hy
  have hR4 : ∀ y ∈ unitSq, ‖y‖ ≤ 4 := fun y hy => (hR2 y hy).trans (by norm_num)
  have e1 := N.dbl_second (t := t) (by rwa [hat]) K hC
  set B : Set Plane := Metric.closedBall 0 8 with hB
  have mB : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  set g : Plane → ℝ := B.indicator (sdiff (lowKer e θ a b) t) with hg
  have z0 : ∀ v : Plane, 0 ≤ ‖v‖ ^ ((5 / 2 : ℝ) - 3) := fun v => Real.rpow_nonneg (norm_nonneg _) _
  have mg : Measurable g := (measurable_sdiff K.meas t).indicator mB
  have memB : ∀ v : Plane, v ∈ B ↔ ‖v‖ ≤ 8 := fun v => by rw [hB, mem_closedBall_zero_iff]
  have bg : ∀ v, |g v| ≤ 3 * lowSec θ M * t ^ 2 * ‖v‖ ^ ((5 / 2 : ℝ) - 3) := fun v => by
    by_cases hv : v ∈ B
    · rw [hg, indicator_of_mem hv]
      rcases eq_or_ne v 0 with rfl | hv0
      · unfold sdiff
        rw [map_zero, map_zero, lowKer_zero]
        simpa using mul_nonneg (mul_nonneg (by linarith : 0 ≤ 3 * lowSec θ M) t2) (z0 0)
      have h8 := (memB v).1 hv
      refine (abs_sdiff_lowKer_le hθ hθ1 he he1 F ht8 h8).trans ?_
      have k1 : (1 / 3 : ℝ) ≤ ‖v‖ ^ ((5 / 2 : ℝ) - 3) := by
        refine le_trans ?_ (Real.rpow_le_rpow_of_nonpos (norm_pos_iff.2 hv0) h8 (by norm_num))
        rw [show (5 / 2 : ℝ) - 3 = -(1 / 2) by norm_num, Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow, one_div]
        exact inv_anti₀ (by positivity) (Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩)
      have := mul_le_mul_of_nonneg_left k1 (by positivity : 0 ≤ 3 * lowSec θ M * t ^ 2)
      linarith
    · rw [hg, indicator_of_notMem hv, abs_zero]; exact mul_nonneg (by positivity) (z0 v)
  have c1 : dbl (sdiff (lowKer e θ a b) t) P = dbl g P := dbl_congr mP hP4 fun v hv => by rw [hg, indicator_of_mem ((memB v).2 hv)]
  have c2 : dbl (sdiff (lowKer e θ a b) t) unitSq = dbl g unitSq :=
    dbl_congr measurableSet_unitSq hR4 fun v hv => by rw [hg, indicator_of_mem ((memB v).2 hv)]
  have c5 := (abs_le.1 (abs_double_sub_le measurableSet_unitSq hR2 (dil_unitSq_mono (by linarith : -(8 * s) ≤ 8 * s)) (by linarith) (by linarith)
    N.sand_unitSq (sand_unitSq_self (by linarith [N.pos])) mg bg (by positivity))).2
  have c5' : dbl g P - dbl g unitSq ≤ 3 * lowSec θ M * t ^ 2 * (ballVol * (layerConst + 9 * ballInt (5 / 2))) * (8 * s) := c5
  have c6 := dbl_lowKer_square hθ hθ1 he he1 F hθm hab hH ht0 (by rwa [hat] at ht8)
  rw [c2] at c6
  have e1' : _ ≤ dbl (sdiff (lowKer e θ a b) t) P + secConst * kerConst (2 / θ ^ 2) m M * s * t ^ 2 := e1
  rw [c1] at e1'
  refine e1'.trans ?_
  have fin : lowCmp θ m M * s * t ^ 2 = secConst * kerConst (2 / θ ^ 2) m M * s * t ^ 2 +
      3 * lowSec θ M * t ^ 2 * (ballVol * (layerConst + 9 * ballInt (5 / 2))) * (8 * s) := by unfold lowCmp; ring
  rw [fin]
  linarith

end InverseConstants
