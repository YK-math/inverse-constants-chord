/-
Copyright (c) 2026 YK-math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: YK-math
-/
module

public import InverseConstants.NearOne

/-!
# Exponents close to one

The lower bound `c (κ - 1 / √2)` for the second variation if the exponent `q` satisfies `q - 1 ≤ c' (κ - 1 / √2)`.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal Pointwise

namespace InverseConstants

variable {K L P : Set Plane} {ι : Type} [Fintype ι] {u : ι → Dir} {c z : ι → ℝ} {a k r t ε τ s q κ γ : ℝ} {i : ι} {y : Plane}

namespace GainData

variable (G : GainData u c z k κ γ ε i y)

include G

set_option maxHeartbeats 1000000 in
-- the proof is one long computation with explicit constants
/-- The deficit of the chord integrals for exponents close to one. -/
theorem deficit_ge (hBM : ∀ q ∈ Icc (1 : ℝ) 3, LogBrunnMinkowski q) (h4 : VolumeLogBrunnMinkowski 4) (hq : 1 < q)
    (hqγ : q - 1 ≤ γ * k ^ 6 / 2 ^ 42) :
    k ^ 4 * γ / 2 ^ 21 * ε ^ 2 ≤ 2 * Real.log (chordInt q (wulff u c)) - Real.log (chordInt q (wulff u fun i => c i - ε * z i)) -
      Real.log (chordInt q (wulff u fun i => c i + ε * z i)) := by
  have hk := G.data.k_pos
  have hk1 := G.data.k_le
  have hε := G.ε_pos
  have hε1 := G.ε_le'
  have γ0 := G.γ_pos
  have γ1 := G.γ_le
  have hB := G.data.poly.isBody
  have hK := G.data.isBody_line' ε
  have hL := G.data.isBody_line ε
  have q1 : 0 < q - 1 := sub_pos.2 hq
  have k6 : k ^ 6 ≤ k := by
    have : k ^ 6 ≤ k ^ 1 := pow_le_pow_of_le_one hk.le hk1 (by norm_num)
    simpa using this
  have γk : γ * k ^ 6 ≤ k * γ := by rw [mul_comm]; gcongr
  have γk1 : k * γ ≤ 1 := by nlinarith
  have hq2 : q ≤ 3 / 2 := by linarith
  have hq3 : q < 3 := by linarith
  have q3 : 0 < 3 - q := sub_pos.2 hq3
  set V := (volume (wulff u c)).toReal with hV
  have V0 : 0 < V := hB.volume_toReal_pos
  set A := q * (q - 1) * (3 - q) / 2 with hA
  have A0 : 0 < A := by positivity
  set a0 := k * γ / 200 with ha0
  have a00 : 0 < a0 := by positivity
  set C := 2 ^ 23 * V / k ^ 4 * ε ^ 2 with hC
  set g := V * k ^ 2 / 2 ^ 14 * γ * ε ^ 2 with hg
  have C0 : 0 < C := by positivity
  have g0 : 0 < g := by positivity
  set R1 := (Iic (0 : ℝ)).indicator (fun s => Real.exp ((q + 1) * s)) with hR1
  set R2 := (Ioi (0 : ℝ)).indicator (fun s => Real.exp ((q - 3) * s)) with hR2
  set R3 := (Iic (Real.log a0)).indicator (fun s => Real.exp ((q - 1) * s)) with hR3
  have i1 : Integrable R1 := (integrableOn_exp_mul_Iic (by linarith) 0).integrable_indicator measurableSet_Iic
  have i2 : Integrable R2 := (integrableOn_exp_mul_Ioi (by linarith) 0).integrable_indicator measurableSet_Ioi
  have i3 : Integrable R3 := (integrableOn_exp_mul_Iic q1 _).integrable_indicator measurableSet_Iic
  have e1 : ∫ s, R1 s = 1 / (q + 1) := by
    rw [hR1, integral_indicator measurableSet_Iic, integral_exp_mul_Iic (by linarith)]; simp
  have e2 : ∫ s, R2 s = 1 / (3 - q) := by
    rw [hR2, integral_indicator measurableSet_Ioi, integral_exp_mul_Ioi (by linarith)]
    rw [mul_zero, Real.exp_zero, ← neg_div_neg_eq, neg_neg]; congr 1; ring
  have e3 : ∫ s, R3 s = Real.exp ((q - 1) * Real.log a0) / (q - 1) := by
    rw [hR3, integral_indicator measurableSet_Iic, integral_exp_mul_Iic q1]
  obtain ⟨iK, eK⟩ := hK.integral_scaleDens hq hq3
  obtain ⟨iL, eL⟩ := hL.integral_scaleDens hq hq3
  obtain ⟨iP, eP⟩ := hB.integral_scaleDens hq hq3
  have pw : ∀ s, pairMean (wulff u fun i => c i - ε * z i) (wulff u fun i => c i + ε * z i)
      (scaleDens q (wulff u fun i => c i - ε * z i) s) (scaleDens q (wulff u fun i => c i + ε * z i) s) ≤
      scaleDens q (wulff u c) s + (A * C * (R1 s + R2 s) - A * g * R3 s) := fun s => by
    have h := G.pairMean_le hBM h4 (Real.exp_pos s)
    have f0 : 0 ≤ A * Real.exp ((q - 3) * s) := by positivity
    have eq : ∀ Q : Set Plane, scaleDens q Q s = A * Real.exp ((q - 3) * s) * pairVol Q (Real.exp s) := fun Q => by
      rw [scaleDens]; ring
    rw [eq, eq, eq, pairMean_mul]
    refine (mul_le_mul_of_nonneg_left h f0).trans ?_
    have t1 : Real.exp ((q - 3) * s) * min 1 (Real.exp s ^ 4) ≤ R1 s + R2 s := by
      rcases le_or_gt s 0 with hs | hs
      · have : R1 s = Real.exp ((q + 1) * s) := indicator_of_mem (s := Iic 0) hs _
        have h2 : R2 s = 0 := indicator_of_notMem (s := Ioi 0) (by simpa using hs) _
        rw [this, h2, add_zero]
        refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (Real.exp_pos _).le).trans (le_of_eq ?_)
        rw [← Real.exp_natCast_mul, ← Real.exp_add]; congr 1; push_cast; ring
      · have : R1 s = 0 := indicator_of_notMem (s := Iic 0) (by simpa using hs) _
        have h2 : R2 s = Real.exp ((q - 3) * s) := indicator_of_mem (s := Ioi 0) hs _
        rw [this, h2, zero_add]
        exact mul_le_of_le_one_right (Real.exp_pos _).le (min_le_left _ _)
    have t2 : Real.exp ((q - 3) * s) * (if 200 * Real.exp s ≤ k * γ then V * k ^ 2 / 2 ^ 14 * γ * ε ^ 2 * Real.exp s ^ 2 else 0) = g * R3 s := by
      by_cases hs : s ≤ Real.log a0
      · have h1 : R3 s = Real.exp ((q - 1) * s) := indicator_of_mem (s := Iic (Real.log a0)) hs _
        have h2 := (Real.le_log_iff_exp_le a00).1 hs
        rw [ite_eq_left (by rw [ha0] at h2; linarith), h1, ← Real.exp_natCast_mul, ← hg]
        calc _ = g * (Real.exp ((q - 3) * s) * Real.exp (((2 : ℕ) : ℝ) * s)) := by ring
          _ = _ := by rw [← Real.exp_add]; congr 2; push_cast; ring
      · have h1 : R3 s = 0 := indicator_of_notMem (s := Iic (Real.log a0)) hs _
        have h2 : ¬ 200 * Real.exp s ≤ k * γ := fun h => hs ((Real.le_log_iff_exp_le a00).2 (by rw [ha0]; linarith))
        rw [ite_eq_right h2, h1]; simp
    have t3 := mul_le_mul_of_nonneg_left t1 (mul_pos A0 C0).le
    calc _ = A * Real.exp ((q - 3) * s) * pairVol (wulff u c) (Real.exp s) -
          A * (Real.exp ((q - 3) * s) * (if 200 * Real.exp s ≤ k * γ then V * k ^ 2 / 2 ^ 14 * γ * ε ^ 2 * Real.exp s ^ 2 else 0)) +
          A * C * (Real.exp ((q - 3) * s) * min 1 (Real.exp s ^ 4)) := by rw [hC]; ring
      _ ≤ _ := by rw [t2]; linarith
  have pK := hK.chordInt_pos (q := q) (by constructor <;> linarith)
  have pL := hL.chordInt_pos (q := q) (by constructor <;> linarith)
  have pP := hB.chordInt_pos (q := q) (by constructor <;> linarith)
  have I := integral_mono (((((iK.div_const _).add (iL.div_const _)).div_const 2).const_mul _))
    (iP.add ((((i1.add i2).const_mul (A * C))).sub (i3.const_mul (A * g)))) pw
  have eM : ∫ s, pairMean (wulff u fun i => c i - ε * z i) (wulff u fun i => c i + ε * z i)
      (scaleDens q (wulff u fun i => c i - ε * z i) s) (scaleDens q (wulff u fun i => c i + ε * z i) s) =
      pairMean (wulff u fun i => c i - ε * z i) (wulff u fun i => c i + ε * z i)
        (chordInt q (wulff u fun i => c i - ε * z i)) (chordInt q (wulff u fun i => c i + ε * z i)) := by
    simp only [pairMean]
    rw [integral_const_mul, integral_div, integral_add (iK.div_const _) (iL.div_const _), integral_div, integral_div, eK, eL]
  have iR : Integrable fun s => A * C * (R1 s + R2 s) := (i1.add i2).const_mul (A * C)
  have iG : Integrable fun s => A * g * R3 s := i3.const_mul (A * g)
  have iD : Integrable fun s => A * C * (R1 s + R2 s) - A * g * R3 s := iR.sub iG
  have eR : ∫ s, (scaleDens q (wulff u c) s + (A * C * (R1 s + R2 s) - A * g * R3 s)) =
      chordInt q (wulff u c) + (A * C * (1 / (q + 1) + 1 / (3 - q)) - A * g * (Real.exp ((q - 1) * Real.log a0) / (q - 1))) := by
    rw [integral_add iP iD, integral_sub iR iG, integral_const_mul, integral_const_mul, integral_add i1 i2, e1, e2, e3, eP]
  have I2 := (sqrt_le_pairMean hK hL pK.le pL.le).trans (eM.symm.le.trans (I.trans eR.le))
  have x1 : 1 / 3 ≤ Real.exp ((q - 1) * Real.log a0) := by
    have h1 : -1 ≤ (q - 1) * Real.log a0 := by
      have h2 : q - 1 ≤ a0 := by rw [ha0]; linarith
      have h3 := Real.log_le_sub_one_of_pos (inv_pos.2 a00)
      rw [Real.log_inv] at h3
      have h4 : a0 * a0⁻¹ = 1 := mul_inv_cancel₀ a00.ne'
      have h5 : 0 < a0⁻¹ := inv_pos.2 a00
      calc -1 = -(a0 * a0⁻¹) := by rw [h4]
        _ ≤ -((q - 1) * a0⁻¹) := by gcongr
        _ = (q - 1) * (-a0⁻¹) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) q1.le
    have h2 := Real.exp_le_exp.2 h1
    have h3 : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; simp
    have h4 := Real.exp_one_lt_d9
    nlinarith [Real.exp_pos (-1)]
  have x2 : g / 4 ≤ A * g * (Real.exp ((q - 1) * Real.log a0) / (q - 1)) := by
    have e : A * g * (Real.exp ((q - 1) * Real.log a0) / (q - 1)) = q * (3 - q) / 2 * g * Real.exp ((q - 1) * Real.log a0) := by
      rw [hA]; field_simp
    rw [e]
    have h1 : 3 / 4 ≤ q * (3 - q) / 2 := by nlinarith
    calc g / 4 = 3 / 4 * g * (1 / 3) := by ring
      _ ≤ _ := by gcongr
  have x3 : A * C * (1 / (q + 1) + 1 / (3 - q)) ≤ g / 16 := by
    have e : A * C * (1 / (q + 1) + 1 / (3 - q)) = 2 * q / (q + 1) * (q - 1) * C := by
      rw [hA]; field_simp; ring
    rw [e]
    have h1 : 2 * q / (q + 1) ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
    calc _ ≤ 2 * (γ * k ^ 6 / 2 ^ 42) * C := by gcongr
      _ = g / 16 := by
        have hk4 : k ^ 4 ≠ 0 := (pow_pos hk 4).ne'
        have e2 : k ^ 6 / k ^ 4 = k ^ 2 := by rw [div_eq_iff hk4]; ring
        calc _ = γ * V * ε ^ 2 / 2 ^ 18 * (k ^ 6 / k ^ 4) := by rw [hC]; ring
          _ = _ := by rw [e2, hg]; ring
  have I3 : √(chordInt q (wulff u fun i => c i - ε * z i) * chordInt q (wulff u fun i => c i + ε * z i)) ≤
      chordInt q (wulff u c) - g / 8 := by linarith
  have spos : 0 < √(chordInt q (wulff u fun i => c i - ε * z i) * chordInt q (wulff u fun i => c i + ε * z i)) :=
    Real.sqrt_pos.2 (mul_pos pK pL)
  have l1 := Real.log_le_log spos I3
  rw [Real.log_sqrt (mul_pos pK pL).le, Real.log_mul pK.ne' pL.ne'] at l1
  have hpos : 0 < chordInt q (wulff u c) - g / 8 := spos.trans_le I3
  have l2 := Real.log_le_sub_one_of_pos (div_pos hpos pP)
  rw [Real.log_div hpos.ne' pP.ne', sub_div, div_self pP.ne'] at l2
  have up : chordInt q (wulff u c) ≤ 64 := (chordInt_le_sixteen hB G.data.le hq hq3).trans (by linarith [Real.pi_le_four])
  have V3 : 3 * k ^ 2 ≤ V := le_trans (by have := Real.pi_gt_three; gcongr) (hB.le_volume hk.le G.data.ball)
  have l3 : k ^ 4 * γ / 2 ^ 22 * ε ^ 2 ≤ g / 8 / chordInt q (wulff u c) := by
    rw [le_div_iff₀ pP]
    calc _ ≤ k ^ 4 * γ / 2 ^ 22 * ε ^ 2 * 64 := by gcongr
      _ = (k ^ 2) * k ^ 2 / 2 ^ 14 * γ * ε ^ 2 / 4 := by ring
      _ ≤ g / 8 := by
        rw [hg]
        have : 0 ≤ k ^ 2 / 2 ^ 14 * γ * ε ^ 2 := by positivity
        have h2 := mul_le_mul_of_nonneg_right V3 this
        nlinarith [mul_nonneg (sq_nonneg k) this]
  linarith

end GainData

end InverseConstants
