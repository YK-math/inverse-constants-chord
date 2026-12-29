/-
Copyright (c) 2026 YK-math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: YK-math
-/
module

public import InverseConstants.CompareLower
public import InverseConstants.CompareUpper
public import InverseConstants.OneExponentBound

@[expose] public section

/-!
# The comparison of the midpoint deficits

The midpoint deficit of exponent `q` is comparable to the deficit of the area plus `(q - 1) (3 - q)` times the square of the
distance, and to the combination `(q - 2) ^ 2` times the deficit of the area plus `(q - 1) (3 - q)` times the deficit of the
exponent `2`.
-/

open Set MeasureTheory

namespace InverseConstants

variable {k : ℝ}

/-- The midpoint deficit of a single exponent. -/
noncomputable def deficitAt (q : Icc (1 : ℝ) 3) (K L : Set Plane) : ℝ := deficit (logChord (ExpLaw.single q).law) K L

/-- The exponent `2`. -/
noncomputable def expTwo : Icc (1 : ℝ) 3 := ⟨2, by constructor <;> norm_num⟩

/-- **The comparison proposition.** The constants depend only on the lower bound `k` for the ratios. -/
theorem exists_compare (hBM : ∀ q ∈ Icc (1 : ℝ) 3, LogBrunnMinkowski q) (h4 : VolumeLogBrunnMinkowski 4) (hk : 0 < k) :
    ∃ c > 0, ∃ C > 0, ∀ {K L : Set Plane}, IsBody K → IsBody L → Round k K → Round k L → ∀ q : Icc (1 : ℝ) 3,
      c * (deficit areaFun K L + ((q : ℝ) - 1) * (3 - q) * logDist K L ^ 2) ≤ deficitAt q K L ∧
        deficitAt q K L ≤ C * (deficit areaFun K L + ((q : ℝ) - 1) * (3 - q) * logDist K L ^ 2) := by
  have hk' : 0 < min k (1 / 2) := lt_min hk (by norm_num)
  obtain ⟨c, hc, h1⟩ := exists_mul_deficit_le hBM h4 hk'
  obtain ⟨C, hC, h2⟩ := exists_deficit_le hBM hk
  have r : ∀ {K : Set Plane}, IsBody K → Round k K → Round (min k (1 / 2)) K := fun hK h θ φ =>
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (hK.supp_pos θ).le).trans (h θ φ)
  exact ⟨c, hc, C, hC, fun hK hL rK rL q =>
    ⟨h1 le_rfl ((min_le_right _ _).trans_lt (by norm_num)) hK hL (r hK rK) (r hL rL) q, h2 hK hL rK rL q⟩⟩

/-- **The two extreme deficits and the middle one control all exponents.** -/
theorem exists_compare_two (hBM : ∀ q ∈ Icc (1 : ℝ) 3, LogBrunnMinkowski q) (h4 : VolumeLogBrunnMinkowski 4) (hk : 0 < k) :
    ∃ c > 0, ∃ C > 0, ∀ {K L : Set Plane}, IsBody K → IsBody L → Round k K → Round k L → ∀ q : Icc (1 : ℝ) 3,
      c * (((q : ℝ) - 2) ^ 2 * deficit areaFun K L + ((q : ℝ) - 1) * (3 - q) * deficitAt expTwo K L) ≤ deficitAt q K L ∧
        deficitAt q K L ≤
          C * (((q : ℝ) - 2) ^ 2 * deficit areaFun K L + ((q : ℝ) - 1) * (3 - q) * deficitAt expTwo K L) := by
  obtain ⟨c, hc, C, hC, h⟩ := exists_compare hBM h4 hk
  refine ⟨c / (1 + C), by positivity, C * (1 + c⁻¹), by positivity, fun {K L} hK hL rK rL q => ?_⟩
  obtain ⟨a1, a2⟩ := h hK hL rK rL q
  obtain ⟨b1, b2⟩ := h hK hL rK rL expTwo
  have e2 : ((expTwo : Icc (1 : ℝ) 3) : ℝ) = 2 := rfl
  rw [e2] at b1 b2
  set D := deficit areaFun K L with hD
  set l := ((q : ℝ) - 1) * (3 - q) with hl
  have l0 : 0 ≤ l := mul_nonneg (by linarith [q.2.1]) (by linarith [q.2.2])
  have el : ((q : ℝ) - 2) ^ 2 = 1 - l := by rw [hl]; ring
  have l1 : 0 ≤ 1 - l := by rw [← el]; positivity
  have D0 : 0 ≤ D := by
    have := (logFunctional_logChord (ExpLaw.single expOne) hBM).concave hK hL (t := 1 / 2) (by norm_num) (by norm_num)
    rw [hD]; unfold deficit areaFun; linarith
  set δ := logDist K L ^ 2 with hδ
  have δ0 : 0 ≤ δ := sq_nonneg _
  norm_num at b1 b2
  clear_value l D δ
  rw [el]
  have c1 := mul_le_mul_of_nonneg_left b1 l0
  have c2 := mul_le_mul_of_nonneg_left b2 l0
  have t : 0 ≤ (1 - l) * D := mul_nonneg l1 D0
  have t' : 0 ≤ l * δ := mul_nonneg l0 δ0
  have t2 : 0 ≤ l * D := mul_nonneg l0 D0
  constructor
  · refine le_trans ?_ a1
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hc.le
    nlinarith
  · refine a2.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC.le
    have : D + l * δ = (1 - l) * D + c⁻¹ * (l * (c * (D + δ))) := by field_simp; ring
    rw [this]
    have h3 := mul_le_mul_of_nonneg_left c1 (inv_pos.2 hc).le
    have h4 : 0 ≤ l * deficitAt expTwo K L := le_trans (mul_nonneg l0 (mul_nonneg hc.le (add_nonneg D0 δ0))) c1
    have h5 : 0 ≤ c⁻¹ * ((1 - l) * D) := by positivity
    linarith

/-- **The comparison for a law of the exponent.** The constants do not depend on the law. -/
theorem exists_compare_law (hBM : ∀ q ∈ Icc (1 : ℝ) 3, LogBrunnMinkowski q) (h4 : VolumeLogBrunnMinkowski 4) (hk : 0 < k) :
    ∃ c > 0, ∃ C > 0, ∀ {K L : Set Plane}, IsBody K → IsBody L → Round k K → Round k L → ∀ P : ExpLaw,
      c * (deficit areaFun K L + endDefect P * logDist K L ^ 2) ≤ deficit (logChord P.law) K L ∧
        deficit (logChord P.law) K L ≤ C * (deficit areaFun K L + endDefect P * logDist K L ^ 2) := by
  obtain ⟨c, hc, C, hC, h⟩ := exists_compare hBM h4 hk
  refine ⟨c, hc, C, hC, fun {K L} hK hL rK rL P => ?_⟩
  have i1 : Integrable (fun q : ℝ => deficit areaFun K L + (q - 1) * (3 - q) * logDist K L ^ 2) P.law :=
    (integrable_const _).add ((integrable_endDefect P).mul_const _)
  have e : ∀ a : ℝ, ∫ q, a * (deficit areaFun K L + (q - 1) * (3 - q) * logDist K L ^ 2) ∂P.law =
      a * (deficit areaFun K L + endDefect P * logDist K L ^ 2) := fun a => by
    rw [integral_const_mul, integral_add (integrable_const _) ((integrable_endDefect P).mul_const _), integral_mul_const]
    simp [endDefect]
  rw [deficit_logChord P hK hL, ← e c, ← e C]
  constructor
  · refine integral_mono_ae (i1.const_mul _) (integrable_deficit P hK hL) (P.mem.mono fun q hq => ?_)
    have := (h hK hL rK rL (expProj q)).1
    rwa [expProj_eq hq] at this
  · refine integral_mono_ae (integrable_deficit P hK hL) (i1.const_mul _) (P.mem.mono fun q hq => ?_)
    have := (h hK hL rK rL (expProj q)).2
    rwa [expProj_eq hq] at this

end InverseConstants
