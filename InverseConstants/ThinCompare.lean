/-
Copyright (c) 2026 YK-math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: YK-math
-/
module

public import InverseConstants.ThinMix
public import InverseConstants.LinearImage

@[expose] public section

/-!
# The comparison of a thin image with a fixed image

The second variation at the image of a polygon under the thin map `diag (1, y)` is at least a multiple of the second variation at
the image under the fixed map `diag (1, ρ)`, up to an error of order `β ^ 2 * y ^ (1 - β)`.
-/

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace InverseConstants

variable {ι : Type} [Fintype ι] {w v1 v2 : ι → Dir} {c z e1 e2 : ι → ℝ} {A : Set Plane} {β y ρ t v : ℝ}

lemma linEn_le_model (hβ : 0 < β) (hβ1 : β ≤ 1 / 8) (hy : 0 < y) (hA : MeasurableSet A) (hA4 : ∀ y ∈ A, ‖y‖ ≤ 4) :
    linEn β (shear 0 y hy.ne') A < ∞ ∧ (linEn β (shear 0 y hy.ne') A).toReal ≤ volume.real A ^ 2 + β * lineM ∧
      (linEn β (shear 0 y hy.ne') A).toReal ≤ 2 * lineM := by
  have f0 : IsUnitForm 1 0 := ⟨by simp, by simp, Or.inl rfl⟩
  have h := formEn_eq hβ hβ1 f0 hA hA4
  have h' := formEn_le hβ hβ1 f0 hA hA4
  have e0 : lineEn β 0 A = ENNReal.ofReal (formEn β 1 0 A) := by
    rw [← h.2]; simp only [lineEn, lineKer, lineForm, one_mul]
  have p : 0 ≤ formEn β 1 0 A := (by positivity : (0 : ℝ) ≤ volume.real A ^ 2 / 2).trans h.1
  have l : linEn β (shear 0 y hy.ne') A ≤ ENNReal.ofReal (formEn β 1 0 A) := e0 ▸ linEn_shear_le hy.ne' hβ.le
  have l' := ENNReal.toReal_mono ENNReal.ofReal_ne_top l
  rw [ENNReal.toReal_ofReal p] at l'
  refine ⟨l.trans_lt ENNReal.ofReal_lt_top, l'.trans ?_, l'.trans h'.2.2⟩
  unfold formEn
  have := mul_le_mul_of_nonneg_left ((le_abs_self _).trans h'.2.1) hβ.le
  linarith

/-- The comparison for a fixed displacement. -/
lemma thin_step (hBM : ∀ q ∈ Icc (1 : ℝ) 3, LogBrunnMinkowski q) (hv : 0 < v) (hβ : 0 < β) (hβ1 : β ≤ 1 / 8) (hy : 0 < y) (hyρ : y ≤ ρ)
    (hP : IsPolygon w c) (hP2 : ∀ x ∈ wulff w c, ‖x‖ ≤ 2) (hvP : 2 * v ≤ volume.real (wulff w c)) (hz : ∀ i, |z i| ≤ 1)
    (ht : 0 < t) (ht1 : t ≤ 1 / 4) (hK : lineK v * β * t ≤ 1 / 4) :
    Real.log (linEn β (shear 0 y hy.ne') (wulff w fun i => c i + t * z i)).toReal +
      Real.log (linEn β (shear 0 y hy.ne') (wulff w fun i => c i - t * z i)).toReal -
      2 * Real.log (linEn β (shear 0 y hy.ne') (wulff w c)).toReal ≤
    (y / ρ) ^ (1 - β) * (linEn β (shear 0 ρ (hy.trans_le hyρ).ne') (wulff w c)).toReal / (linEn β (shear 0 y hy.ne') (wulff w c)).toReal *
      (Real.log (linEn β (shear 0 ρ (hy.trans_le hyρ).ne') (wulff w fun i => c i + t * z i)).toReal +
        Real.log (linEn β (shear 0 ρ (hy.trans_le hyρ).ne') (wulff w fun i => c i - t * z i)).toReal -
        2 * Real.log (linEn β (shear 0 ρ (hy.trans_le hyρ).ne') (wulff w c)).toReal + 16 * (lineK v * β * t) ^ 2) +
      2 * (lineK v * β * t) ^ 2 * (2 * lineM * wConst * y ^ (1 - β) / (linEn β (shear 0 y hy.ne') (wulff w c)).toReal) := by
  have hρ := hy.trans_le hyρ
  set P := wulff w c with hPd
  set Qp := wulff w fun i => c i + t * z i with hQp
  set Qm := wulff w fun i => c i - t * z i with hQm
  have mP : MeasurableSet P := isClosed_wulff.measurableSet
  have tz : ∀ i, |t * z i| ≤ t := fun i => by rw [abs_mul, abs_of_pos ht]; exact mul_le_of_le_one_right ht.le (hz i)
  have Sp : Sand P Qp t := sand_line fun i => by simpa using tz i
  have Sm : Sand P Qm t := sand_line fun i => by simpa using tz i
  have S0 : Sand P P t := sand_line fun i => by simpa using ht.le
  have sub := S0.lower.trans S0.upper
  have P4 : ∀ x ∈ P, ‖x‖ ≤ 4 := fun x hx => (hP2 x hx).trans (by norm_num)
  have t58 : t ≤ 5 / 8 := by linarith
  have Q4 : ∀ {Q}, Sand P Q t → ∀ x ∈ Q, ‖x‖ ≤ 4 := fun S x hx => norm_le_of_dil hP2 t58 (S.upper hx)
  have vP : v ≤ volume.real P := by linarith
  have vQ : ∀ {Q}, Sand P Q t → v ≤ volume.real Q := fun {Q} S => by
    have h1 : volume.real (dil P (-t)) ≤ volume.real Q := measureReal_mono S.lower (volume_lt_top (Q4 S)).ne
    rw [volume_dil] at h1
    have h2 : 1 / 2 ≤ Real.exp (2 * -t) := by linarith [Real.add_one_le_exp (2 * -t)]
    nlinarith
  have K0 := lineK_nonneg v
  have Bp := lineEn_bounds hβ hβ1 Sp.meas (Q4 Sp) hv (vQ Sp)
  have Bm := lineEn_bounds hβ hβ1 Sm.meas (Q4 Sm) hv (vQ Sm)
  have B := lineEn_bounds hβ hβ1 mP P4 hv vP
  have pos : ∀ {A u}, 0 < lineEn β u A → lineEn β u A < ∞ → 0 < (lineEn β u A).toReal := fun h h' => ENNReal.toReal_pos h.ne' h'.ne
  have rat : ∀ {Q}, (S : Sand P Q t) → ∀ u, |Real.log (lineEn β u Q).toReal - Real.log (lineEn β u P).toReal -
      Real.log ((lineEn β 0 Q).toReal / (lineEn β 0 P).toReal)| ≤ lineK v * β * t * lineW u := fun {Q} S u => by
    have B' := lineEn_bounds hβ hβ1 S.meas (Q4 S) hv (vQ S) 0
    rw [Real.log_div (pos B'.1 B'.2.1).ne' (pos (B 0).1 (B 0).2.1).ne']
    exact (abs_lineEn_log_le hβ hβ1 mP hP2 sub ht.le t58 S S0 hv vP (vQ S) u).trans (le_of_eq (by ring))
  have Iy := fun {Q} (S : Sand P Q t) => mix_integral hβ hβ1 hy S.meas (Q4 S) hv (vQ S)
  have Iρ := fun {Q} (S : Sand P Q t) => mix_integral hβ hβ1 hρ S.meas (Q4 S) hv (vQ S)
  have Z1 := one_le_mixMass hβ.le
  have Zf := mixMass_lt_top (β := β) (by linarith)
  have Z0 : 0 < (mixMass β).toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Z1).ne' Zf.ne
  have Z1' : 1 ≤ (mixMass β).toReal := by simpa using ENNReal.toReal_mono Zf.ne Z1
  have Wt := mix_weight hβ hβ1 hy mP P4 hv vP
  have H : MixData (mixDen β y) (mixDen β ρ) (fun u => (lineEn β u P).toReal) (fun u => (lineEn β u Qp).toReal) (fun u => (lineEn β u Qm).toReal)
      lineW ((y / ρ) ^ (1 - β)) (lineK v * β * t) ((lineEn β 0 Qp).toReal / (lineEn β 0 P).toReal)
      ((lineEn β 0 Qm).toReal / (lineEn β 0 P).toReal) :=
    { a_nonneg := by positivity
      κ_nonneg := by positivity
      κ_le := hK
      p_nonneg := mixDen_nonneg hρ
      le := mixDen_le hy hyρ (by linarith)
      F_pos := fun u => pos (B u).1 (B u).2.1
      Fp_pos := fun u => pos (Bp u).1 (Bp u).2.1
      Fm_pos := fun u => pos (Bm u).1 (Bm u).2.1
      gp_pos := div_pos (pos (Bp 0).1 (Bp 0).2.1) (pos (B 0).1 (B 0).2.1)
      gm_pos := div_pos (pos (Bm 0).1 (Bm 0).2.1) (pos (B 0).1 (B 0).2.1)
      mul_le := fun u => by
        have := ENNReal.toReal_mono (ENNReal.pow_ne_top (B u).2.1.ne) (lineEn_mul_le (u := u) hBM hβ (by linarith) hP z t)
        rw [ENNReal.toReal_mul, ENNReal.toReal_pow] at this
        rw [mul_comm]; exact this
      w_nonneg := lineW_nonneg
      w_le := lineW_le_one
      hp := rat Sp
      hm := rat Sm
      int := (Iy S0).1
      intp := (Iy Sp).1
      intm := (Iy Sm).1
      int' := (Iρ S0).1
      intp' := (Iρ Sp).1
      intm' := (Iρ Sm).1
      intw := Wt.1
      pos := by rw [(Iy S0).2.1]; exact mul_pos Z0 (Iy S0).2.2
      posp := by rw [(Iy Sp).2.1]; exact mul_pos Z0 (Iy Sp).2.2
      posm := by rw [(Iy Sm).2.1]; exact mul_pos Z0 (Iy Sm).2.2
      pos' := by rw [(Iρ S0).2.1]; exact mul_pos Z0 (Iρ S0).2.2 }
  have main := H.log_le
  rw [(Iy S0).2.1, (Iy Sp).2.1, (Iy Sm).2.1, (Iρ S0).2.1, (Iρ Sp).2.1, (Iρ Sm).2.1, Real.log_mul Z0.ne' (Iy S0).2.2.ne',
    Real.log_mul Z0.ne' (Iy Sp).2.2.ne', Real.log_mul Z0.ne' (Iy Sm).2.2.ne', Real.log_mul Z0.ne' (Iρ S0).2.2.ne',
    Real.log_mul Z0.ne' (Iρ Sp).2.2.ne', Real.log_mul Z0.ne' (Iρ Sm).2.2.ne'] at main
  have E0 := (Iy S0).2.2
  have e1 : (y / ρ) ^ (1 - β) * ((mixMass β).toReal * (linEn β (shear 0 ρ hρ.ne') P).toReal) /
      ((mixMass β).toReal * (linEn β (shear 0 y hy.ne') P).toReal) =
      (y / ρ) ^ (1 - β) * (linEn β (shear 0 ρ hρ.ne') P).toReal / (linEn β (shear 0 y hy.ne') P).toReal := by
    field_simp
  rw [e1] at main
  have e2 : (∫ u, mixDen β y u * (lineEn β u P).toReal * lineW u ^ 2) / ((mixMass β).toReal * (linEn β (shear 0 y hy.ne') P).toReal) ≤
      2 * lineM * wConst * y ^ (1 - β) / (linEn β (shear 0 y hy.ne') P).toReal := by
    have := lineM_nonneg
    have := wConst_nonneg
    exact div_le_div₀ (by positivity) Wt.2 E0 (le_mul_of_one_le_left E0.le Z1')
  have e3 := mul_le_mul_of_nonneg_left e2 (by positivity : 0 ≤ 2 * (lineK v * β * t) ^ 2)
  have e4 : ∀ a b c d : ℝ, a + b + (a + c) - 2 * (a + d) = b + c - 2 * d := fun a b c d => by ring
  rw [e4, e4] at main
  linarith

/-- **The comparison of a thin image with a fixed image.** -/
theorem exists_thin_compare (hBM : ∀ q ∈ Icc (1 : ℝ) 3, LogBrunnMinkowski q) (hv : 0 < v) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) :
    ∃ C, 0 ≤ C ∧ ∀ {ι : Type} [Fintype ι] {w v1 v2 : ι → Dir} {c z e1 e2 : ι → ℝ} {β y : ℝ} (q : Icc (1 : ℝ) 3), (q : ℝ) = 3 - β →
      0 < β → β ≤ 1 / 8 → (hy : 0 < y) → y ≤ ρ → IsPolygon w c → (∀ x ∈ wulff w c, ‖x‖ ≤ 2) → 2 * v ≤ volume.real (wulff w c) →
      (∀ i, |z i| ≤ 1) → IsImage (shear 0 y hy.ne') w v1 e1 → IsImage (shear 0 ρ hρ.ne') w v2 e2 →
      (y / ρ) ^ (1 - β) * (1 - C * β) * curv (logChord (ExpLaw.single q).law) v2 (fun i => c i + e2 i) z - C * β ^ 2 * y ^ (1 - β) ≤
        curv (logChord (ExpLaw.single q).law) v1 (fun i => c i + e1 i) z := by
  classical
  have M0 := lineM_nonneg
  have w0 := wConst_nonneg
  have K0 := lineK_nonneg v
  set C1 := 3 + lineM / v ^ 2 with hC1
  set C2 := 32 * lineM / (v ^ 2 * ρ) * lineK v ^ 2 + 4 * lineM * wConst / v ^ 2 * lineK v ^ 2 with hC2
  have C10 : 0 ≤ C1 := by positivity
  have C20 : 0 ≤ C2 := by positivity
  refine ⟨C1 + C2, by positivity, ?_⟩
  intro ι _ w v1 v2 c z e1 e2 β y q hq hβ hβ1 hy hyρ hP hP2 hvP hz H1 H2
  have mP : MeasurableSet (wulff w c) := isClosed_wulff.measurableSet
  have P4 : ∀ x ∈ wulff w c, ‖x‖ ≤ 4 := fun x hx => (hP2 x hx).trans (by norm_num)
  have T1 := tendsto_linEn hBM (by linarith) q hq hP H1 z
  have T2 := tendsto_linEn hBM (by linarith) q hq hP H2 z
  have L := logFunctional_logChord (ExpLaw.single q) hBM
  have c2 := L.curv_nonneg (H2.isPolygon hP) z
  have By := linEn_le_model hβ hβ1 hy mP P4
  have Bρ := linEn_le_model hβ hβ1 hρ mP P4
  have Gy := linEn_ge hβ hβ1 hy (hyρ.trans hρ1) mP P4 By.1
  have Gρ := linEn_ge hβ hβ1 hρ hρ1 mP P4 Bρ.1
  set Ey := (linEn β (shear 0 y hy.ne') (wulff w c)).toReal with hEy
  set Eρ := (linEn β (shear 0 ρ hρ.ne') (wulff w c)).toReal with hEρ
  set V := volume.real (wulff w c) with hV
  have V2 : 4 * v ^ 2 ≤ V ^ 2 := by nlinarith
  have vv : 0 < v ^ 2 := by positivity
  have Ey1 : v ^ 2 ≤ Ey := by nlinarith
  have Ey0 : 0 < Ey := by linarith
  have Eρ0 : 0 ≤ Eρ := ENNReal.toReal_nonneg
  have a0 : 0 < (y / ρ) ^ (1 - β) := by positivity
  have yβ : 0 < y ^ (1 - β) := by positivity
  set Λ := (y / ρ) ^ (1 - β) * Eρ / Ey with hΛ
  have key : Λ * ((4 - β) * curv (logChord (ExpLaw.single q).law) v2 (fun i => c i + e2 i) z - 16 * (lineK v * β) ^ 2) -
      2 * (lineK v * β) ^ 2 * (2 * lineM * wConst * y ^ (1 - β) / Ey) ≤
      (4 - β) * curv (logChord (ExpLaw.single q).law) v1 (fun i => c i + e1 i) z := by
    refine le_of_tendsto_of_tendsto (((T2.sub_const (16 * (lineK v * β) ^ 2)).const_mul Λ).sub_const _) T1 ?_
    have ev : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ t ≤ 1 / 4 ∧ lineK v * β * t ≤ 1 / 4 := by
      have h1 : ∀ᶠ t : ℝ in 𝓝 0, t < 1 / 4 := gt_mem_nhds (by norm_num)
      have h2 : ∀ᶠ t : ℝ in 𝓝 0, lineK v * β * t < 1 / 4 :=
        (continuous_const.mul continuous_id).continuousAt.eventually_lt continuousAt_const (by simp)
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h1, nhdsWithin_le_nhds h2] with t a b c using ⟨a, b.le, c.le⟩
    filter_upwards [ev] with t ⟨t0, t1, t2⟩
    have h := thin_step hBM hv hβ hβ1 hy hyρ hP hP2 hvP hz t0 t1 t2
    rw [← hEy, ← hEρ, ← hΛ] at h
    rw [le_div_iff₀ (by positivity)]
    have tn : t ≠ 0 := t0.ne'
    set X := 2 * Real.log Eρ - Real.log (linEn β (shear 0 ρ hρ.ne') (wulff w fun i => c i - t * z i)).toReal -
      Real.log (linEn β (shear 0 ρ hρ.ne') (wulff w fun i => c i + t * z i)).toReal with hX
    have e : (Λ * (X / t ^ 2 - 16 * (lineK v * β) ^ 2) - 2 * (lineK v * β) ^ 2 * (2 * lineM * wConst * y ^ (1 - β) / Ey)) * t ^ 2 =
        -(Λ * (-X + 16 * (lineK v * β * t) ^ 2) + 2 * (lineK v * β * t) ^ 2 * (2 * lineM * wConst * y ^ (1 - β) / Ey)) := by
      field_simp
      ring
    rw [e]
    have e' : -X = Real.log (linEn β (shear 0 ρ hρ.ne') (wulff w fun i => c i + t * z i)).toReal +
      Real.log (linEn β (shear 0 ρ hρ.ne') (wulff w fun i => c i - t * z i)).toReal - 2 * Real.log Eρ := by rw [hX]; ring
    rw [e']; linarith
  have Λl : (y / ρ) ^ (1 - β) * (1 - C1 * β) ≤ Λ := by
    rw [hΛ, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ a0.le
    rw [le_div_iff₀ Ey0]
    rcases le_total (1 - C1 * β) 0 with h | h
    · exact (mul_nonpos_of_nonpos_of_nonneg h Ey0.le).trans Eρ0
    · refine le_trans ?_ Gρ
      refine (mul_le_mul_of_nonneg_left By.2.1 h).trans ?_
      have h1 : lineM ≤ lineM / v ^ 2 * V ^ 2 := by
        rw [div_mul_eq_mul_div, le_div_iff₀ vv]; exact mul_le_mul_of_nonneg_left (by linarith) M0
      have h2 : 0 ≤ C1 * β * (β * lineM) := by positivity
      have h3 : C1 * β * V ^ 2 = 3 * β * V ^ 2 + β * (lineM / v ^ 2 * V ^ 2) := by rw [hC1]; ring
      nlinarith [mul_le_mul_of_nonneg_left h1 hβ.le]
  have Λu : Λ ≤ 2 * lineM / (v ^ 2 * ρ) * y ^ (1 - β) := by
    have h1 : (y / ρ) ^ (1 - β) ≤ y ^ (1 - β) / ρ := by
      rw [Real.div_rpow hy.le hρ.le]
      refine div_le_div_of_nonneg_left yβ.le hρ ?_
      calc ρ = ρ ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ ρ ^ (1 - β) := Real.rpow_le_rpow_of_exponent_ge hρ hρ1 (by linarith)
    calc Λ ≤ y ^ (1 - β) / ρ * (2 * lineM) / v ^ 2 := by
          rw [hΛ]; exact div_le_div₀ (by positivity) (mul_le_mul h1 Bρ.2.2 Eρ0 (by positivity)) vv Ey1
      _ = _ := by field_simp
  have Λ0 : 0 ≤ Λ := by positivity
  have Wu : 2 * lineM * wConst * y ^ (1 - β) / Ey ≤ 2 * lineM * wConst / v ^ 2 * y ^ (1 - β) := by
    rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_left (by positivity) vv Ey1
  have err : Λ * (16 * (lineK v * β) ^ 2) + 2 * (lineK v * β) ^ 2 * (2 * lineM * wConst * y ^ (1 - β) / Ey) ≤ C2 * β ^ 2 * y ^ (1 - β) := by
    calc _ ≤ 2 * lineM / (v ^ 2 * ρ) * y ^ (1 - β) * (16 * (lineK v * β) ^ 2) + 2 * (lineK v * β) ^ 2 * (2 * lineM * wConst / v ^ 2 * y ^ (1 - β)) := by gcongr
      _ = _ := by rw [hC2]; ring
  set X1 := curv (logChord (ExpLaw.single q).law) v1 (fun i => c i + e1 i) z with hX1
  set X2 := curv (logChord (ExpLaw.single q).law) v2 (fun i => c i + e2 i) z with hX2
  have err0 : 0 ≤ C2 * β ^ 2 * y ^ (1 - β) := by positivity
  have s1 : Λ * X2 - C2 * β ^ 2 * y ^ (1 - β) ≤ X1 := by
    have h1 : (4 - β) * (Λ * X2 - C2 * β ^ 2 * y ^ (1 - β)) ≤ (4 - β) * X1 := by nlinarith
    exact le_of_mul_le_mul_left h1 (by linarith)
  have s2 : (y / ρ) ^ (1 - β) * (1 - (C1 + C2) * β) * X2 ≤ Λ * X2 := by
    refine mul_le_mul_of_nonneg_right (le_trans ?_ Λl) c2
    refine mul_le_mul_of_nonneg_left ?_ a0.le
    nlinarith [mul_nonneg C20 hβ.le]
  have s3 : C2 * β ^ 2 * y ^ (1 - β) ≤ (C1 + C2) * β ^ 2 * y ^ (1 - β) := by gcongr; linarith
  linarith

end InverseConstants
