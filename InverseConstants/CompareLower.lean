/-
Copyright (c) 2026 YK-math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: YK-math
-/
module

public import InverseConstants.Dominate
public import InverseConstants.NetIntegral

@[expose] public section

/-!
# The comparison of the midpoint deficits, lower half

For two bodies of the class, the midpoint deficit of the logarithmic chord integral of exponent `q` is at least a multiple of
the deficit of the area plus `(q - 1) (3 - q)` times the square of the distance. The constant depends only on a lower bound
for the ratios.
-/

open Set Filter Topology MeasureTheory

namespace InverseConstants

variable {k : ℝ}

/-- **The comparison proposition, lower half.** -/
theorem exists_mul_deficit_le (hBM : ∀ q ∈ Icc (1 : ℝ) 3, LogBrunnMinkowski q) (h4 : VolumeLogBrunnMinkowski 4) (hk : 0 < k) :
    ∃ m > 0, ∀ {κ : ℝ}, k ≤ κ → κ < 1 → ∀ {K L : Set Plane}, IsBody K → IsBody L → Round κ K → Round κ L →
      ∀ q : Icc (1 : ℝ) 3, m * (deficit areaFun K L + ((q : ℝ) - 1) * (3 - q) * logDist K L ^ 2) ≤
        deficit (logChord (ExpLaw.single q).law) K L := by
  classical
  obtain ⟨m, hm, h⟩ := exists_mul_curv_area_le hBM h4 hk
  set m' := min m (k ^ 5 / 15552) with hm'
  have m0 : 0 < m' := lt_min hm (by positivity)
  refine ⟨m' / 8, by positivity, fun {κ} hkκ hκ1 K L hK hL rK rL q => ?_⟩
  have HΦ := logFunctional_logChord (ExpLaw.single q) hBM
  have HA := logFunctional_logChord (ExpLaw.single expOne) hBM
  have hl : 0 ≤ ((q : ℝ) - 1) * (3 - q) := mul_nonneg (by linarith [q.2.1]) (by linarith [q.2.2])
  have hT : RelativeBound κ m' (m' * (((q : ℝ) - 1) * (3 - q))) (logChord (ExpLaw.single q).law) areaFun := by
    refine RelativeBound.of_normalized HΦ HA fun {ι} _ u c hP hr z hz => ?_
    classical
    obtain ⟨s, a, H, -, e⟩ := exists_normalized_all hk hkκ hκ1 hP hr hz
    have h1 := h H q
    rw [e HΦ, e HA, mul_add] at h1
    exact (add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) (HA.curv_nonneg hP z))
      (mul_le_mul_of_nonneg_right (min_le_left _ _) hl)).trans h1
  have hD : Dominates κ m' (logChord (ExpLaw.single q).law) areaFun := fun hK hL hr h h' =>
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (sub_nonneg.2 (HA.mono hK hL h))).trans
      ((dominates_area hk hkκ hκ1 q).1 hK hL hr h h')
  have hd : 0 ≤ deficit areaFun K L := by
    have := HA.concave hK hL (t := 1 / 2) (by norm_num) (by norm_num)
    unfold deficit; linarith
  have := deficit_sub_le HΦ HA m0.le (hk.le.trans hkκ) hκ1 hT hD hK hL rK rL
  nlinarith

end InverseConstants
