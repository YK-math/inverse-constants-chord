/-
Copyright (c) 2026 YK-math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: YK-math
-/
module

public import InverseConstants.KernelPert
public import InverseConstants.RadialPert

@[expose] public section

/-!
# The second difference of the double integral of a singular kernel

Near a parallelogram the second difference is that of the kernel alone, up to a multiple of `s * t ^ 2`.
-/

open Set Filter Topology MeasureTheory
open scoped ENNReal Pointwise

namespace InverseConstants

/-- The double integral of a kernel over a set. -/
noncomputable def dbl (h : Plane → ℝ) (A : Set Plane) : ℝ := ∫ x in A, pot h A x

variable {f h h' : Plane → ℝ} {C c c' s t : ℝ} {P Q A : Set Plane} {x : Plane} {ι : Type} [Fintype ι] {p q y : ι → ℝ}

lemma measurableEmbedding_stretch (t : ℝ) : MeasurableEmbedding (stretch t) :=
  (continuous_stretch t).measurableEmbedding fun a b h => by rw [← stretch_neg_stretch t a, h, stretch_neg_stretch]

lemma dbl_preimage (f : Plane → ℝ) (A : Set Plane) (t : ℝ) : dbl (fun v => f (stretch t v)) (stretch t ⁻¹' A) = dbl f A := by
  have e : ∀ x, pot (fun v => f (stretch t v)) (stretch t ⁻¹' A) x = pot f A (stretch t x) := fun x => by
    unfold pot
    simp only [map_sub]
    exact (measurePreserving_stretch t).setIntegral_preimage_emb (measurableEmbedding_stretch t) (fun y => f (stretch t x - y)) A
  unfold dbl
  simp only [e]
  exact (measurePreserving_stretch t).setIntegral_preimage_emb (measurableEmbedding_stretch t) _ _

lemma dbl_add (hm : Measurable h) (hh : ∀ v, |h v| ≤ c * ‖v‖ ^ ((5 / 2 : ℝ) - 3)) (hc : 0 ≤ c)
    (hm' : Measurable h') (hh' : ∀ v, |h' v| ≤ c' * ‖v‖ ^ ((5 / 2 : ℝ) - 3)) (hc' : 0 ≤ c')
    (hA : MeasurableSet A) (hA4 : ∀ y ∈ A, ‖y‖ ≤ 4) : dbl (fun v => h v + h' v) A = dbl h A + dbl h' A := by
  unfold dbl
  rw [← integral_add (integrableOn_pot' hm hh hc hA hA4 hA hA4) (integrableOn_pot' hm' hh' hc' hA hA4 hA hA4)]
  refine setIntegral_congr_fun hA fun x hx => ?_
  exact integral_add (integrableOn_pot hm hh hA hA4 (hA4 x hx)) (integrableOn_pot hm' hh' hA hA4 (hA4 x hx))

lemma abs_exp_sub_one_le (ht : |t| ≤ 1) : |Real.exp t - 1| ≤ 2 * |t| := by
  have h1 := Real.abs_exp_sub_one_sub_id_le ht
  have h2 := abs_le.1 h1
  have h3 : t ^ 2 ≤ |t| := by rw [← sq_abs]; nlinarith [abs_nonneg t]
  have h4 := neg_abs_le t
  have h5 := le_abs_self t
  rw [abs_le]; constructor <;> linarith

lemma norm_stretch_sub_le (ht : |t| ≤ 1) (v : Plane) : ‖stretch t v - v‖ ≤ 2 * |t| * ‖v‖ := by
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [PiLp.sub_apply, stretch_zero_apply, stretch_one_apply, Real.norm_eq_abs, sq_abs]
  have h1 := abs_exp_sub_one_le ht
  have h2 := abs_exp_sub_one_le (t := -t) (by rwa [abs_neg])
  rw [abs_neg] at h2
  have h3 : (Real.exp t - 1) ^ 2 ≤ (2 * |t|) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have h4 : (Real.exp (-t) - 1) ^ 2 ≤ (2 * |t|) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
  nlinarith [mul_le_mul_of_nonneg_right h3 (sq_nonneg (v 0)), mul_le_mul_of_nonneg_right h4 (sq_nonneg (v 1))]

/-- The kernel moves slowly under the stretch. -/
lemma Ker.abs_stretch_sub_le (H : Ker f C) (hC : 0 ≤ C) (ht : |t| ≤ 1 / 8) (v : Plane) :
    |f (stretch t v) - f v| ≤ 8 * C * |t| * ‖v‖ ^ ((5 / 2 : ℝ) - 3) := by
  have hz : f 0 = 0 := le_antisymm (by have := H.le 0; rwa [norm_zero, Real.zero_rpow (by norm_num), mul_zero] at this) (H.nonneg 0)
  rcases eq_or_ne v 0 with rfl | hv
  · rw [map_zero, sub_self, abs_zero]
    exact mul_nonneg (by positivity) (Real.rpow_nonneg (norm_nonneg _) _)
  have hv0 := norm_pos_iff.2 hv
  have h1 := norm_stretch_sub_le (ht.trans (by norm_num)) v
  have h2 : ‖v‖ / 2 ≤ ‖stretch t v‖ := by
    have := norm_sub_norm_le v (stretch t v)
    rw [norm_sub_rev] at this
    nlinarith
  have h3 : ‖stretch t v‖ ^ ((3 / 2 : ℝ) - 3) ≤ 3 * ‖v‖ ^ ((3 / 2 : ℝ) - 3) := by
    refine (Real.rpow_le_rpow_of_nonpos (by linarith) h2 (by norm_num)).trans ?_
    rw [Real.div_rpow hv0.le (by norm_num), div_eq_mul_inv, mul_comm, ← Real.rpow_neg (by norm_num)]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hv0.le _)
    have h4 : (2 : ℝ) ^ (-((3 / 2 : ℝ) - 3)) = ((2 : ℝ) ^ (1 / 2 : ℝ)) ^ 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    have h5 : ((2 : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    have h6 : (0 : ℝ) < (2 : ℝ) ^ (1 / 2 : ℝ) := by positivity
    rw [h4]
    have h7 : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 3 / 2 := by nlinarith
    nlinarith
  have h8 : ‖v‖ ^ ((5 / 2 : ℝ) - 3) = ‖v‖ * ‖v‖ ^ ((3 / 2 : ℝ) - 3) := by
    rw [show (5 / 2 : ℝ) - 3 = ((3 / 2 : ℝ) - 3) + 1 by norm_num, Real.rpow_add_one hv0.ne', mul_comm]
  have h9 := Real.rpow_nonneg hv0.le ((3 / 2 : ℝ) - 3)
  refine (H.diff _ _).trans ?_
  calc _ ≤ C * (2 * |t| * ‖v‖) * (3 * ‖v‖ ^ ((3 / 2 : ℝ) - 3) + ‖v‖ ^ ((3 / 2 : ℝ) - 3)) := by gcongr
    _ = _ := by rw [h8]; ring

/-- The potential is Lipschitz. -/
lemma Ker.lipschitzOnWith_pot (H : Ker f C) (hC : 0 ≤ C) (hA : MeasurableSet A) (hA4 : ∀ y ∈ A, ‖y‖ ≤ 4) :
    LipschitzOnWith (C * (2 * ballInt (3 / 2))).toNNReal (pot f A) (Metric.closedBall 0 4) := by
  have J := ballInt_nonneg (3 / 2)
  have hh : ∀ v, |f v| ≤ C * ‖v‖ ^ ((5 / 2 : ℝ) - 3) := fun v => by rw [abs_of_nonneg (H.nonneg v)]; exact H.le v
  refine LipschitzOnWith.of_dist_le_mul fun a ha b hb => ?_
  rw [mem_closedBall_zero_iff] at ha hb
  rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq, dist_eq_norm]
  obtain ⟨i1, h1⟩ := integrableOn_kernel (q := 3 / 2) (by norm_num) hA hA4 ha
  obtain ⟨i2, h2⟩ := integrableOn_kernel (q := 3 / 2) (by norm_num) hA hA4 hb
  have j1 := integrableOn_pot H.meas hh hA hA4 ha
  have j2 := integrableOn_pot H.meas hh hA hA4 hb
  unfold pot
  rw [← integral_sub j1 j2]
  refine abs_integral_le_integral_abs.trans ?_
  calc _ ≤ ∫ y in A, C * ‖a - b‖ * (‖a - y‖ ^ ((3 / 2 : ℝ) - 3) + ‖b - y‖ ^ ((3 / 2 : ℝ) - 3)) := by
        refine integral_mono (j1.sub j2).abs ((i1.add i2).const_mul _) fun y => ?_
        have := H.diff (a - y) (b - y)
        rwa [sub_sub_sub_cancel_right] at this
    _ = C * ‖a - b‖ * ((∫ y in A, ‖a - y‖ ^ ((3 / 2 : ℝ) - 3)) + ∫ y in A, ‖b - y‖ ^ ((3 / 2 : ℝ) - 3)) := by
        rw [integral_const_mul, integral_add i1 i2]
    _ ≤ C * ‖a - b‖ * (2 * ballInt (3 / 2)) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by ring

/-- The constant of the error of the second difference. -/
noncomputable def secConst : ℝ := 2 * 10 ^ 6 * (2 * ballInt (3 / 2) + ballInt (5 / 2)) + 400 * (layerConst * (9 * ballVol)) +
  640 * (ballVol * (layerConst + 9 * ballInt (5 / 2)))

lemma secConst_nonneg : 0 ≤ secConst := by
  have := ballInt_nonneg (5 / 2)
  have := ballInt_nonneg (3 / 2)
  have := layerConst_nonneg
  have := ballVol_nonneg
  unfold secConst; positivity

omit [Fintype ι] in
lemma dil_mono_of_cell {r r' : ℝ} (h : r ≤ r') : dil (pcell p q fun _ => 1) r ⊆ dil (pcell p q fun _ => 1) r' := fun x hx k => by
  have h1 := hx k
  have e : ∀ r, |p k * (Real.exp (-r) • x) 0 + q k * (Real.exp (-r) • x) 1| = Real.exp (-r) * |p k * x 0 + q k * x 1| := fun r => by
    rw [← abs_of_pos (Real.exp_pos (-r)), ← abs_mul, abs_of_pos (Real.exp_pos (-r))]
    simp only [PiLp.smul_apply, smul_eq_mul]; ring_nf
  rw [e] at h1 ⊢
  exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith)) (abs_nonneg _)).trans h1

lemma dil_zero (P : Set Plane) : dil P 0 = P := by ext x; simp [dil]

namespace Near

variable (H : Near p q y s)
include H

omit [Fintype ι] in
lemma sand (ht : |t| ≤ s) : Sand (pulled p q y 0) (pulled p q y t) (40 * s * |t|) where
  meas := (isClosed_pulled p q y t).measurableSet
  lower x hx := by
    have h := H.smul_mem_pulled ht (x := Real.exp (-(-(40 * s * |t|))) • x) hx
    rwa [smul_smul, ← Real.exp_add, neg_neg, neg_add_cancel, Real.exp_zero, one_smul] at h
  upper _ hx := H.smul_mem_zero ht hx

/-- **The second difference of the double integral.** -/
theorem dbl_second (ht : |t| ≤ s) (K : Ker f C) (hC : 0 ≤ C) :
    dbl f (pcell p q fun k => Real.exp (t * y k)) + dbl f (pcell p q fun k => Real.exp (-t * y k)) - 2 * dbl f (pcell p q fun _ => 1) ≤
      dbl (fun v => f (stretch t v) + f (stretch (-t) v) - 2 * f v) (pcell p q fun _ => 1) + secConst * C * s * t ^ 2 := by
  have hs0 := H.pos
  have hs1 := H.small
  have hh : ∀ v, |f v| ≤ C * ‖v‖ ^ ((5 / 2 : ℝ) - 3) := fun v => by rw [abs_of_nonneg (K.nonneg v)]; exact K.le v
  have hP0 : pulled p q y 0 = pcell p q fun _ => 1 := pulled_zero
  set P := pcell p q fun _ => (1 : ℝ) with hPd
  have mP : MeasurableSet P := (isClosed_cell _ _ _).measurableSet
  have P2 : ∀ x ∈ P, ‖x‖ ≤ 2 := fun x hx => norm_le_two_of_coord (H.coord_le (t := 0) (by rwa [hP0]))
  have P4 : ∀ x ∈ P, ‖x‖ ≤ 4 := fun x hx => (P2 x hx).trans (by norm_num)
  have J1 := ballInt_nonneg (5 / 2)
  have J2 := ballInt_nonneg (3 / 2)
  have hW := ballVol_nonneg
  have hL := layerConst_nonneg
  -- the potential, extended
  have lip := K.lipschitzOnWith_pot hC mP P4
  obtain ⟨Y, hY, hYe⟩ := lip.extend_real
  have eY : ∀ x, ‖x‖ ≤ 4 → pot f P x = Y x := fun x hx => hYe (mem_closedBall_zero_iff.2 hx)
  have pos : ∀ x, 0 ≤ pot f P x := fun x => integral_nonneg fun y => K.nonneg _
  have q4 : ∀ σ, ∀ x ∈ pulled p q y σ, ‖x‖ ≤ 4 := fun σ x hx => (norm_le_two_of_coord (H.coord_le hx)).trans (by norm_num)
  have mQ : ∀ σ, MeasurableSet (pulled p q y σ) := fun σ => (isClosed_pulled p q y σ).measurableSet
  have hrad := H.lintegral_pair_le ht hY (M := C * ballInt (5 / 2)) (fun x hx => by rw [← eY x (hx.trans (by norm_num))]; exact pos x)
    (fun x hx => by
      have h4 := hx.trans (show (2 : ℝ) ≤ 4 by norm_num)
      rw [← eY x h4]; exact (le_abs_self _).trans (abs_pot_le K.meas hh hC mP P4 h4))
  have eI : ∀ σ, ∫⁻ x in pulled p q y σ, ENNReal.ofReal (Y x) = ENNReal.ofReal (∫ x in pulled p q y σ, pot f P x) := fun σ => by
    rw [ofReal_integral_eq_lintegral_ofReal (integrableOn_pot' K.meas hh hC mP P4 (mQ σ) (q4 σ)) (ae_of_all _ pos)]
    exact setLIntegral_congr_fun (mQ σ) fun x hx => by rw [eY x (q4 σ x hx)]
  have p0 : ∀ σ, 0 ≤ ∫ x in pulled p q y σ, pot f P x := fun σ => integral_nonneg pos
  rw [eI, eI, eI, hP0, Real.coe_toNNReal _ (by positivity), ← ENNReal.ofReal_add (p0 _) (p0 _),
    show ∀ z : ℝ, 2 * ENNReal.ofReal z = ENNReal.ofReal (2 * z) from fun z => by rw [ENNReal.ofReal_mul (by norm_num)]; simp,
    ← ENNReal.ofReal_add (by have := p0 0; rw [hP0] at this; linarith) (by positivity),
    ENNReal.ofReal_le_ofReal_iff (add_nonneg (by have := p0 0; rw [hP0] at this; linarith) (by positivity))] at hrad
  -- each side
  have side : ∀ σ, |σ| = |t| → dbl f (pcell p q fun k => Real.exp (σ * y k)) ≤
      2 * (∫ x in pulled p q y σ, pot f P x) - dbl f P + dbl (fun v => f (stretch σ v) - f v) P +
        (200 * (layerConst * (9 * ballVol)) + 320 * (ballVol * (layerConst + 9 * ballInt (5 / 2)))) * C * s * t ^ 2 := fun σ hσ => by
    have hσs : |σ| ≤ s := hσ.trans_le ht
    have hσ8 : |σ| ≤ 1 / 8 := by linarith
    have hσ0 := abs_nonneg σ
    have he0 : 0 ≤ 40 * s * |σ| := by positivity
    have he1 : 40 * s * |σ| ≤ 5 / 8 := by nlinarith
    have S := H.sand hσs
    have S0 : Sand P P (40 * s * |σ|) := ⟨mP, fun x hx => by have := dil_mono_of_cell (by linarith) hx (r' := 0); rwa [dil_zero] at this,
      fun x hx => dil_mono_of_cell he0 (by rwa [dil_zero])⟩
    rw [hP0] at S
    have m1 : Measurable fun v => f (stretch σ v) - f v := (K.meas.comp (continuous_stretch σ).measurable).sub K.meas
    have b1 := K.abs_stretch_sub_le hC hσ8
    have c1 : 0 ≤ 8 * C * |σ| := by positivity
    have e1 : dbl f (pcell p q fun k => Real.exp (σ * y k)) =
        dbl f (pulled p q y σ) + dbl (fun v => f (stretch σ v) - f v) (pulled p q y σ) := by
      rw [← dbl_add K.meas hh hC m1 b1 c1 (mQ σ) (q4 σ), ← dbl_preimage f _ σ]
      simp only [add_sub_cancel]; rfl
    have d1 := double_le mP P2 (S0.lower.trans S0.upper) he0 he1 S S0 K hC
    have d2 := (abs_le.1 (abs_double_sub_le mP P2 (S0.lower.trans S0.upper) he0 he1 S S0 m1 b1 c1)).2
    rw [e1]
    have hsq : |σ| ^ 2 = t ^ 2 := by rw [hσ, sq_abs]
    have t1 : C * layerConst * (9 * ballVol) * (40 * s * |σ|) ^ 2 ≤ 200 * (layerConst * (9 * ballVol)) * C * s * t ^ 2 := by
      have : (40 * s * |σ|) ^ 2 ≤ 200 * s * t ^ 2 := by
        rw [mul_pow, hsq]
        exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg t)
      calc _ ≤ C * layerConst * (9 * ballVol) * (200 * s * t ^ 2) := mul_le_mul_of_nonneg_left this (by positivity)
        _ = _ := by ring
    have t2 : 8 * C * |σ| * (ballVol * (layerConst + 9 * ballInt (5 / 2))) * (40 * s * |σ|) =
        320 * (ballVol * (layerConst + 9 * ballInt (5 / 2))) * C * s * t ^ 2 := by rw [← hsq]; ring
    unfold dbl at *
    linarith
  have a1 := side t rfl
  have a2 := side (-t) (abs_neg t)
  have m1 : ∀ σ, Measurable fun v => f (stretch σ v) - f v := fun σ => (K.meas.comp (continuous_stretch σ).measurable).sub K.meas
  have e2 := dbl_add (m1 t) (K.abs_stretch_sub_le hC (t := t) (by linarith)) (by positivity) (m1 (-t))
    (K.abs_stretch_sub_le hC (t := -t) (by rw [abs_neg]; linarith)) (by positivity) mP P4
  have e3 : dbl (fun v => f (stretch t v) + f (stretch (-t) v) - 2 * f v) P =
      dbl (fun v => f (stretch t v) - f v + (f (stretch (-t) v) - f v)) P := by congr 1; ext v; ring
  rw [e3, e2]
  have e4 : dbl f P = ∫ x in P, pot f P x := rfl
  unfold secConst
  rw [← e4] at hrad
  linarith

end Near

end InverseConstants
