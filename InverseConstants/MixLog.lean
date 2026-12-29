/-
Copyright (c) 2026 YK-math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: YK-math
-/
module

public import Mathlib

@[expose] public section

/-!
# Second logarithmic differences of mixtures

Suppose that a family of log-concave quantities changes, relative to a common factor, by a small amount. Then the second logarithmic
differences of two mixtures of the family can be compared when the density of one mixture dominates a multiple of the other.
-/

open Set MeasureTheory

namespace InverseConstants

variable {p p' F Fp Fm w : ℝ → ℝ} {a κ gp gm : ℝ}

lemma exp_le_quad {x : ℝ} (hx : |x| ≤ 1) : Real.exp x ≤ 1 + x + x ^ 2 := by
  have := Real.abs_exp_sub_one_sub_id_le hx
  linarith [(abs_le.1 this).2]

lemma sub_one_le_log {x : ℝ} (hx : 1 / 2 ≤ x) : x - 1 ≤ Real.log x + 2 * (x - 1) ^ 2 := by
  have h0 : 0 < x := by linarith
  have h1 := Real.one_sub_inv_le_log_of_pos h0
  have h2 : 1 - x⁻¹ = (x - 1) - (x - 1) ^ 2 / x := by field_simp; ring
  have h3 : (x - 1) ^ 2 / x ≤ 2 * (x - 1) ^ 2 := by
    rw [div_le_iff₀ h0]; nlinarith [sq_nonneg (x - 1)]
  linarith

/-- The data of the comparison of mixtures. -/
structure MixData (p p' F Fp Fm w : ℝ → ℝ) (a κ gp gm : ℝ) : Prop where
  a_nonneg : 0 ≤ a
  κ_nonneg : 0 ≤ κ
  κ_le : κ ≤ 1 / 4
  p_nonneg : ∀ u, 0 ≤ p' u
  le : ∀ u, a * p' u ≤ p u
  F_pos : ∀ u, 0 < F u
  Fp_pos : ∀ u, 0 < Fp u
  Fm_pos : ∀ u, 0 < Fm u
  gp_pos : 0 < gp
  gm_pos : 0 < gm
  mul_le : ∀ u, Fp u * Fm u ≤ F u ^ 2
  w_nonneg : ∀ u, 0 ≤ w u
  w_le : ∀ u, w u ≤ 1
  hp : ∀ u, |Real.log (Fp u) - Real.log (F u) - Real.log gp| ≤ κ * w u
  hm : ∀ u, |Real.log (Fm u) - Real.log (F u) - Real.log gm| ≤ κ * w u
  int : Integrable fun u => p u * F u
  intp : Integrable fun u => p u * Fp u
  intm : Integrable fun u => p u * Fm u
  int' : Integrable fun u => p' u * F u
  intp' : Integrable fun u => p' u * Fp u
  intm' : Integrable fun u => p' u * Fm u
  intw : Integrable fun u => p u * F u * w u ^ 2
  pos : 0 < ∫ u, p u * F u
  posp : 0 < ∫ u, p u * Fp u
  posm : 0 < ∫ u, p u * Fm u
  pos' : 0 < ∫ u, p' u * F u

namespace MixData

variable (H : MixData p p' F Fp Fm w a κ gp gm)
include H

lemma ratio {G : ℝ → ℝ} {g : ℝ} (hG : ∀ u, 0 < G u) (hg : 0 < g) (u : ℝ) :
    G u / g = F u * Real.exp (Real.log (G u) - Real.log (F u) - Real.log g) := by
  rw [Real.exp_sub, Real.exp_sub, Real.exp_log (hG u), Real.exp_log (H.F_pos u), Real.exp_log hg]
  have := (H.F_pos u).ne'
  field_simp

lemma point (u : ℝ) : Fp u / gp + Fm u / gm - 2 * F u ≤ F u * (-(Real.log gp + Real.log gm) + 2 * κ ^ 2 * w u ^ 2) := by
  have hF := H.F_pos u
  have kw : κ * w u ≤ 1 := by have := H.κ_le; have := H.w_le u; have := H.κ_nonneg; have := H.w_nonneg u; nlinarith
  have b : ∀ x : ℝ, |x| ≤ κ * w u → Real.exp x ≤ 1 + x + κ ^ 2 * w u ^ 2 := fun x hx => by
    have := exp_le_quad (hx.trans kw)
    have h2 : x ^ 2 ≤ (κ * w u) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hx 2
    rw [mul_pow] at h2; linarith
  have h1 := b _ (H.hp u)
  have h2 := b _ (H.hm u)
  have h3 : Real.log (Fp u) + Real.log (Fm u) ≤ 2 * Real.log (F u) := by
    rw [← Real.log_mul (H.Fp_pos u).ne' (H.Fm_pos u).ne']
    refine (Real.log_le_log (mul_pos (H.Fp_pos u) (H.Fm_pos u)) (H.mul_le u)).trans ?_
    rw [Real.log_pow]; norm_num
  rw [H.ratio H.Fp_pos H.gp_pos, H.ratio H.Fm_pos H.gm_pos]
  have : F u * (Real.exp (Real.log (Fp u) - Real.log (F u) - Real.log gp) + Real.exp (Real.log (Fm u) - Real.log (F u) - Real.log gm) - 2) ≤
      F u * (-(Real.log gp + Real.log gm) + 2 * κ ^ 2 * w u ^ 2) := mul_le_mul_of_nonneg_left (by linarith) hF.le
  linarith

lemma near {G : ℝ → ℝ} {g : ℝ} (hG : ∀ u, 0 < G u) (hg : 0 < g) (h : ∀ u, |Real.log (G u) - Real.log (F u) - Real.log g| ≤ κ * w u)
    (hi : Integrable fun u => p' u * G u) :
    0 < ∫ u, p' u * G u ∧ |(∫ u, p' u * G u) / (g * ∫ u, p' u * F u) - 1| ≤ 2 * κ := by
  have P := H.pos'
  have κ0 := H.κ_nonneg
  have κ1 := H.κ_le
  have key : ∀ u, |p' u * G u / g - p' u * F u| ≤ 2 * κ * (p' u * F u) := fun u => by
    have hF := H.F_pos u
    have hp := H.p_nonneg u
    have kw : κ * w u ≤ κ := mul_le_of_le_one_right κ0 (H.w_le u)
    have h1 := (h u).trans kw
    have h2 := Real.abs_exp_sub_one_le (h1.trans (by linarith))
    rw [mul_div_assoc, H.ratio hG hg u, show p' u * (F u * Real.exp (Real.log (G u) - Real.log (F u) - Real.log g)) - p' u * F u =
      (p' u * F u) * (Real.exp (Real.log (G u) - Real.log (F u) - Real.log g) - 1) by ring, abs_mul, abs_of_nonneg (by positivity), mul_comm]
    exact mul_le_mul_of_nonneg_right (h2.trans (by linarith)) (by positivity)
  have h1 : |(∫ u, p' u * G u) / g - ∫ u, p' u * F u| ≤ 2 * κ * ∫ u, p' u * F u := by
    rw [← integral_div, ← integral_sub (hi.div_const g) H.int', ← integral_const_mul]
    exact abs_integral_le_integral_abs.trans (integral_mono ((hi.div_const g).sub H.int').abs (H.int'.const_mul _) key)
  have h2 : |(∫ u, p' u * G u) / (g * ∫ u, p' u * F u) - 1| ≤ 2 * κ := by
    rw [← div_div, div_sub_one P.ne', abs_div, abs_of_pos P, div_le_iff₀ P]; exact h1
  refine ⟨?_, h2⟩
  have h3 : 0 < (∫ u, p' u * G u) / (g * ∫ u, p' u * F u) := by have := (abs_le.1 h2).1; linarith
  exact (div_pos_iff_of_pos_right (mul_pos hg P)).1 h3

/-- **The comparison of the second logarithmic differences of two mixtures.** -/
theorem log_le : Real.log (∫ u, p u * Fp u) + Real.log (∫ u, p u * Fm u) - 2 * Real.log (∫ u, p u * F u) ≤
    a * (∫ u, p' u * F u) / (∫ u, p u * F u) *
      (Real.log (∫ u, p' u * Fp u) + Real.log (∫ u, p' u * Fm u) - 2 * Real.log (∫ u, p' u * F u) + 16 * κ ^ 2) +
      2 * κ ^ 2 * ((∫ u, p u * F u * w u ^ 2) / ∫ u, p u * F u) := by
  obtain ⟨gp0, np⟩ := H.near H.Fp_pos H.gp_pos H.hp H.intp'
  obtain ⟨gm0, nm⟩ := H.near H.Fm_pos H.gm_pos H.hm H.intm'
  have P := H.pos
  have P' := H.pos'
  have hgp := H.gp_pos
  have hgm := H.gm_pos
  have a0 := H.a_nonneg
  have κ1 := H.κ_le
  set E := ∫ u, p u * F u with hE
  set Ep := ∫ u, p u * Fp u with hEp
  set Em := ∫ u, p u * Fm u with hEm
  set G := ∫ u, p' u * F u with hG
  set Gp := ∫ u, p' u * Fp u with hGp
  set Gm := ∫ u, p' u * Fm u with hGm
  set W := ∫ u, p u * F u * w u ^ 2 with hW
  set σ := -(Real.log gp + Real.log gm) with hσ
  have j1 : Integrable fun u => p u * Fp u / gp + p u * Fm u / gm := (H.intp.div_const gp).add (H.intm.div_const gm)
  have j2 : Integrable fun u => p' u * Fp u / gp + p' u * Fm u / gm := (H.intp'.div_const gp).add (H.intm'.div_const gm)
  have j3 : Integrable fun u => p u * F u - a * (p' u * F u) := H.int.sub (H.int'.const_mul a)
  have i1 : Integrable fun u => p u * Fp u / gp + p u * Fm u / gm - 2 * (p u * F u) := j1.sub (H.int.const_mul 2)
  have i2 : Integrable fun u => a * (p' u * Fp u / gp + p' u * Fm u / gm - 2 * (p' u * F u)) := (j2.sub (H.int'.const_mul 2)).const_mul a
  have i3 : Integrable fun u => (p u * F u - a * (p' u * F u)) * σ + 2 * κ ^ 2 * (p u * F u * w u ^ 2) :=
    (j3.mul_const σ).add (H.intw.const_mul (2 * κ ^ 2))
  have main : Ep / gp + Em / gm - 2 * E ≤ a * (Gp / gp + Gm / gm - 2 * G) + ((E - a * G) * σ + 2 * κ ^ 2 * W) := by
    have e1 : ∫ u, (p u * Fp u / gp + p u * Fm u / gm - 2 * (p u * F u)) = Ep / gp + Em / gm - 2 * E := by
      rw [integral_sub j1 (H.int.const_mul 2),
        integral_add (H.intp.div_const gp) (H.intm.div_const gm), integral_div, integral_div, integral_const_mul]
    have e2 : ∫ u, a * (p' u * Fp u / gp + p' u * Fm u / gm - 2 * (p' u * F u)) = a * (Gp / gp + Gm / gm - 2 * G) := by
      rw [integral_const_mul, integral_sub j2 (H.int'.const_mul 2),
        integral_add (H.intp'.div_const gp) (H.intm'.div_const gm), integral_div, integral_div, integral_const_mul]
    have e3 : ∫ u, ((p u * F u - a * (p' u * F u)) * σ + 2 * κ ^ 2 * (p u * F u * w u ^ 2)) = (E - a * G) * σ + 2 * κ ^ 2 * W := by
      rw [integral_add (j3.mul_const σ) (H.intw.const_mul (2 * κ ^ 2)), integral_mul_const,
        integral_sub H.int (H.int'.const_mul a), integral_const_mul, integral_const_mul]
    rw [← e1, ← e2, ← e3, ← integral_add i2 i3]
    refine integral_mono i1 (i2.add i3) fun u => ?_
    have h1 := H.point u
    have h2 := H.le u
    have h3 : 0 ≤ 2 * κ ^ 2 * (a * p' u * F u * w u ^ 2) := by
      have := H.p_nonneg u; have := (H.F_pos u).le; positivity
    have h4 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 h2)
    simp only
    have e : p u * Fp u / gp + p u * Fm u / gm - 2 * (p u * F u) =
      a * (p' u * Fp u / gp + p' u * Fm u / gm - 2 * (p' u * F u)) + (p u - a * p' u) * (Fp u / gp + Fm u / gm - 2 * F u) := by ring
    rw [e]
    have e' : (p u - a * p' u) * (F u * (σ + 2 * κ ^ 2 * w u ^ 2)) =
      (p u * F u - a * (p' u * F u)) * σ + 2 * κ ^ 2 * (p u * F u * w u ^ 2) - 2 * κ ^ 2 * (a * p' u * F u * w u ^ 2) := by ring
    linarith
  set Λ := a * G / E with hΛ
  have Λ0 : 0 ≤ Λ := by positivity
  -- the second mixture
  have yb : ∀ {G' g : ℝ}, 0 < G' → 0 < g → |G' / (g * G) - 1| ≤ 2 * κ → G' / g ≤ G * (1 + Real.log G' - Real.log g - Real.log G + 8 * κ ^ 2) :=
    fun {G' g} h0 hg h => by
      have h1 := sub_one_le_log (x := G' / (g * G)) (by have := (abs_le.1 h).1; linarith)
      have h2 : (G' / (g * G) - 1) ^ 2 ≤ 4 * κ ^ 2 := by
        rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) h 2).trans (by ring_nf; rfl)
      rw [Real.log_div h0.ne' (mul_pos hg P').ne', Real.log_mul hg.ne' P'.ne'] at h1
      have h3 : G' / g = G * (G' / (g * G)) := by field_simp
      rw [h3]; exact mul_le_mul_of_nonneg_left (by linarith) P'.le
  have xb : ∀ {E' g : ℝ}, 0 < E' → 0 < g → E * (1 + Real.log E' - Real.log g - Real.log E) ≤ E' / g := fun {E' g} h0 hg => by
    have h1 := Real.log_le_sub_one_of_pos (div_pos h0 (mul_pos hg P))
    rw [Real.log_div h0.ne' (mul_pos hg P).ne', Real.log_mul hg.ne' P.ne'] at h1
    have h3 : E' / g = E * (E' / (g * E)) := by field_simp
    rw [h3]; exact mul_le_mul_of_nonneg_left (by linarith) P.le
  have x1 := xb H.posp hgp
  have x2 := xb H.posm hgm
  have y1 := mul_le_mul_of_nonneg_left (yb gp0 hgp np) a0
  have y2 := mul_le_mul_of_nonneg_left (yb gm0 hgm nm) a0
  have aG : a * G = Λ * E := by rw [hΛ, div_mul_cancel₀ _ P.ne']
  have fin : E * (Real.log Ep + Real.log Em - 2 * Real.log E) ≤
      E * (Λ * (Real.log Gp + Real.log Gm - 2 * Real.log G + 16 * κ ^ 2) + 2 * κ ^ 2 * (W / E)) := by
    have e1 : E * (Λ * (Real.log Gp + Real.log Gm - 2 * Real.log G + 16 * κ ^ 2) + 2 * κ ^ 2 * (W / E)) =
        (a * G) * (Real.log Gp + Real.log Gm - 2 * Real.log G + 16 * κ ^ 2) + 2 * κ ^ 2 * W := by
      rw [aG]; field_simp
    rw [e1]
    have e2 : (E - a * G) * σ = -(E * (Real.log gp + Real.log gm)) + a * G * (Real.log gp + Real.log gm) := by rw [hσ]; ring
    linarith
  exact le_of_mul_le_mul_left fin P

end MixData

end InverseConstants
