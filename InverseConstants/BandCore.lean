/-
Copyright (c) 2026 YK-math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: YK-math
-/
module

public import InverseConstants.SqForm
public import InverseConstants.RayWeight

/-!
# The second variation for the images of the polygons close to a square

The lower bound for the second variation of the logarithmic chord integral in terms of the smaller side of the image.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal Pointwise

namespace InverseConstants

variable {ι : Type} [Fintype ι] {u v : ι → Dir} {α c z ε : ι → ℝ} {σ δ η μ r₀ ω e l A w : ℝ} {T : Plane ≃L[ℝ] Plane}

/-- The bound with a general gain. -/
theorem ray_curv_low [DecidableEq ι] (hBM : ∀ q ∈ Icc (1 : ℝ) 3, LogBrunnMinkowski q) (he : 0 < e) (he1 : e < 1) (q : Icc (1 : ℝ) 3) (hq : (q : ℝ) = 1 + e)
    (S : SqNet α u c z σ μ) {k : ℝ} (D : NetData α u c z k) (HS : IsImage T u v ε) (hA : 0 < A) (hw : 0 < w)
    (hT : ∀ r, ‖T (rayP r)‖ = A * √((r - r₀) ^ 2 + w ^ 2)) {g : Plane → ℝ} {C : ℝ} (hC : 0 ≤ C) (gm : Measurable g) (g0 : ∀ d, 0 ≤ g d)
    (gC : ∀ d, g d ≤ C * covR (wulff u c) d)
    (hG : ∀ d, CutOpen u c d → ∀ ρ : ℝ, g d ≤ ∑ i, edgeLen α u (cutC u c d) i * proj (u i) d * (z i - ρ) ^ 2) :
    (Integrable fun r => wQ w e (r - r₀) * rayAvg e g (rayP r)) ∧
    (∫ r, wQ w e (r - r₀) * rayAvg e g (rayP r)) - varConst k * e * (4 + curv areaFun u c z) * ∫ r, wQ w e (r - r₀) * min 1 |r - r₀| ≤
      (2 + e) * curv (logChord (ExpLaw.single q).law) v (fun i => c i + ε i) z * (2 ^ e / e * (w ^ (-(1 - e)) * wI e)) := by
  classical
  have hK := S.net.isBody
  have hP := D.poly
  have c0 : 0 ≤ curv (logChord (ExpLaw.single q).law) v (fun i => c i + ε i) z := (logFunctional_logChord (ExpLaw.single q) hBM).curv_nonneg (HS.isPolygon hP) z
  set N := A ^ (-(2 - e)) with hN
  have N0 : 0 < N := by positivity
  have hW : ∀ r, ‖T (rayP r)‖ ^ (-(2 - e)) = N * wQ w e (r - r₀) := fun r => by
    rw [hT, Real.mul_rpow hA.le (Real.sqrt_nonneg _), wQ]
  have J0 : ∀ r, 0 < rayInt e (wulff u c) (rayP r) := fun r => hK.rayInt_pos he (rayP_ne_zero r)
  have vol : (volume (wulff u c)).toReal ≤ 1 := by
    have h1 : wulff u c ⊆ (fun x : Plane => (x 0, x 1)) ⁻¹' (Icc (-(1 / 2)) (1 / 2) ×ˢ Icc (-(1 / 2)) (1 / 2)) := fun x hx =>
      ⟨abs_le.1 (S.abs_le_half hx).1, abs_le.1 (S.abs_le_half hx).2⟩
    have h2 : volume (wulff u c) ≤ 1 := by
      refine (measure_mono h1).trans ?_
      rw [measurePreserving_coords.measure_preimage (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet, Measure.volume_eq_prod, Measure.prod_prod,
        Real.volume_Icc]
      norm_num
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using h2)
  have J1 : ∀ r, rayInt e (wulff u c) (rayP r) ≤ 2 ^ e / e := fun r => by
    refine (hK.rayInt_le he one_pos (fun x hx => S.norm_le hx) (rayP_ne_zero r)).trans ?_
    have h1 : (2 * 1 / ‖rayP r‖) ^ e ≤ 2 ^ e := by
      refine Real.rpow_le_rpow (by positivity) ?_ he.le
      rw [mul_one]; exact div_le_self zero_le_two (one_le_norm_rayP r)
    calc _ ≤ 2 ^ e / e * 1 := by gcongr
      _ = _ := mul_one _
  have iQ : Integrable fun r => wQ w e (r - r₀) := (integrable_wQ hw he1).comp_sub_right r₀
  have mQ : Measurable fun r => wQ w e (r - r₀) := ((continuous_wQ hw).comp (by fun_prop)).measurable
  have mJ := hK.measurable_rayInt e
  have G1 : ∀ r, rayAvg e g (rayP r) ≤ C * (2 ^ e / e) := fun r => by
    have h1 := hK.integrable_rayDens he (rayP_ne_zero r)
    calc rayAvg e g (rayP r) ≤ ∫ x, C * rayDens e (wulff u c) (rayP r) x := by
          refine integral_mono (integrable_rayAvg hK gm g0 gC he (rayP_ne_zero r)) (h1.const_mul C) fun x => ?_
          simp only [rayDens]
          nlinarith [mul_le_mul_of_nonneg_left (gC (Real.exp x • rayP r)) (Real.exp_pos (e * x)).le]
      _ = C * rayInt e (wulff u c) (rayP r) := by rw [MeasureTheory.integral_const_mul]; rfl
      _ ≤ _ := mul_le_mul_of_nonneg_left (J1 r) hC
  have G0 : ∀ r, 0 ≤ rayAvg e g (rayP r) := fun r => integral_nonneg fun x => mul_nonneg (Real.exp_pos _).le (g0 _)
  have iG : Integrable fun r => wQ w e (r - r₀) * rayAvg e g (rayP r) :=
    (iQ.mul_const (C * (2 ^ e / e))).mono' (mQ.mul (measurable_rayAvg gm e)).aestronglyMeasurable (ae_of_all _ fun r => by
      rw [Real.norm_of_nonneg (mul_nonneg wQ_nonneg (G0 r))]
      exact mul_le_mul_of_nonneg_left (G1 r) wQ_nonneg)
  have iJ : Integrable fun r => wQ w e (r - r₀) * rayInt e (wulff u c) (rayP r) :=
    (iQ.mul_const (2 ^ e / e)).mono' (mQ.mul mJ).aestronglyMeasurable (ae_of_all _ fun r => by
      rw [Real.norm_of_nonneg (mul_nonneg wQ_nonneg (J0 r).le)]
      exact mul_le_mul_of_nonneg_left (J1 r) wQ_nonneg)
  refine ⟨iG, ?_⟩
  obtain ⟨a, -, ha⟩ := D.exists_var_le hBM he he1.le r₀
  have M := ray_curv hBM he he1 q hq hP S.net D.vel HS (W1 := fun r => N * wQ w e (r - r₀)) (W2 := fun _ => 0) (mQ.const_mul N) measurable_const
    (fun r => mul_nonneg N0.le wQ_nonneg) (fun _ => le_rfl) (fun r => by rw [hW, add_zero]) hC gm g0 gC hG (G2 := 0)
    (fun η hη => Eventually.of_forall fun t => by simp only [zero_mul, integral_zero]; simp [hη.le]) a
  simp only [zero_mul, integral_zero, sub_zero, add_zero, hW, mul_assoc N, MeasureTheory.integral_const_mul] at M
  rw [← mul_sub, show (2 + e) * curv (logChord (ExpLaw.single q).law) v (fun i => c i + ε i) z * (N * ∫ r, wQ w e (r - r₀) * rayInt e (wulff u c) (rayP r)) =
    N * ((2 + e) * curv (logChord (ExpLaw.single q).law) v (fun i => c i + ε i) z * ∫ r, wQ w e (r - r₀) * rayInt e (wulff u c) (rayP r)) by ring] at M
  have M' := le_of_mul_le_mul_left M N0
  have V1 : ∫ r, wQ w e (r - r₀) * ((rayD e α u c z (rayP r) - a * rayInt e (wulff u c) (rayP r)) ^ 2 / rayInt e (wulff u c) (rayP r)) ≤
      varConst k * e * (4 + curv areaFun u c z) * ∫ r, wQ w e (r - r₀) * min 1 |r - r₀| := by
    rw [← MeasureTheory.integral_const_mul]
    refine integral_mono_of_nonneg (ae_of_all _ fun r => mul_nonneg wQ_nonneg (div_nonneg (sq_nonneg _) (J0 r).le)) ?_ (ae_of_all _ fun r => ?_)
    · refine (iQ.mono' (mQ.mul (by fun_prop)).aestronglyMeasurable (ae_of_all _ fun r => ?_)).const_mul _
      simp only [Pi.mul_apply]
      rw [Real.norm_of_nonneg (mul_nonneg wQ_nonneg (le_min zero_le_one (abs_nonneg _)))]
      exact mul_le_of_le_one_right wQ_nonneg (min_le_left _ _)
    · have := mul_le_mul_of_nonneg_left (ha r) (wQ_nonneg (w := w) (e := e) (ρ := r - r₀))
      simp only
      linarith
  have V2 : ∫ r, wQ w e (r - r₀) * rayInt e (wulff u c) (rayP r) ≤ 2 ^ e / e * (w ^ (-(1 - e)) * wI e) := by
    calc _ ≤ ∫ r, wQ w e (r - r₀) * (2 ^ e / e) := integral_mono iJ (iQ.mul_const _) fun r => mul_le_mul_of_nonneg_left (J1 r) wQ_nonneg
      _ = _ := by rw [MeasureTheory.integral_mul_const, integral_sub_right_eq_self (fun r => wQ w e r) r₀, integral_wQ hw]; ring
  have V3 := mul_le_mul_of_nonneg_left V2 (mul_nonneg (by linarith : 0 ≤ 2 + e) c0)
  change (∫ r, wQ w e (r - r₀) * rayAvg e g (rayP r)) - _ ≤ _ at M'
  linarith

/-- **The bound near the direction of the long sides.** -/
theorem band_curv [DecidableEq ι] (hBM : ∀ q ∈ Icc (1 : ℝ) 3, LogBrunnMinkowski q) (he : 0 < e) (he1 : e ≤ 1 / 2) (q : Icc (1 : ℝ) 3) (hq : (q : ℝ) = 1 + e)
    (S : SqNet α u c z σ μ) {k : ℝ} (D : NetData α u c z k) (HS : IsImage T u v ε) (hA : 0 < A) (hw : 0 < w) (hw1 : w ≤ 1)
    (hT : ∀ r, ‖T (rayP r)‖ = A * √((r - r₀) ^ 2 + w ^ 2)) (hη : 0 < η) (hη16 : η ≤ 1 / 16) (hδ : 0 < δ) (hω : 0 < ω)
    (hδω : 16 * (2 * ω + 2 * δ) ≤ 1) (hσ0 : 0 ≤ σ) (hσ : σ ≤ η * δ) (hr₀ : |r₀| ≤ ω) (hE : curv areaFun u c z ≤ 1) :
    (4 * (1 - 2 * (δ + σ)) ^ 2 * (1 - 16 * (2 * ω + 2 * δ)) * (2 * ((1 - 2 * η) ^ (2 + e) / ((1 + e) * (2 + e)))) - varConst k * e * 5 * momConst ω) * wA w e ω ≤
      (2 + e) * curv (logChord (ExpLaw.single q).law) v (fun i => c i + ε i) z * (2 ^ e / e * (w ^ (-(1 - e)) * wI e)) := by
  obtain ⟨g, C, hC, gm, g0, gC, hG, H⟩ := S.exists_band hη hη16 hδ (by linarith : 0 < 2 * ω) hδω hσ0 hσ
  obtain ⟨iG, M⟩ := ray_curv_low hBM he (by linarith) q hq S D HS hA hw hT hC gm g0 gC hG
  have G0 : ∀ r, 0 ≤ rayAvg e g (rayP r) := fun r => integral_nonneg fun x => mul_nonneg (Real.exp_pos _).le (g0 _)
  have hr := abs_le.1 hr₀
  have m1 := mul_wA_le (K := 4 * (1 - 2 * (δ + σ)) ^ 2 * (1 - 16 * (2 * ω + 2 * δ)) * (2 * ((1 - 2 * η) ^ (2 + e) / ((1 + e) * (2 + e))))) hw hω G0 iG
    fun ρ h0 h1 => le_trans (le_of_eq (by ring)) (H e r₀ ρ he (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩))
  have m2 := integral_moment_le (r₀ := r₀) hw hw1 he he1 hω (by linarith)
  have m3 : varConst k * e * (4 + curv areaFun u c z) * ∫ r, wQ w e (r - r₀) * min 1 |r - r₀| ≤ varConst k * e * 5 * (momConst ω * wA w e ω) := by
    have V := D.varConst_nonneg
    have : 0 ≤ ∫ r, wQ w e (r - r₀) * min 1 |r - r₀| := integral_nonneg fun r => mul_nonneg wQ_nonneg (le_min zero_le_one (abs_nonneg _))
    exact mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) m2 this (by positivity)
  rw [sub_mul]
  linarith

/-- **The bound for a direction which is far from the long sides.** -/
theorem tilt_curv [DecidableEq ι] (hBM : ∀ q ∈ Icc (1 : ℝ) 3, LogBrunnMinkowski q) (he : 0 < e) (he1 : e ≤ 1 / 2) (q : Icc (1 : ℝ) 3) (hq : (q : ℝ) = 1 + e)
    (S : SqNet α u c z σ μ) {k : ℝ} (D : NetData α u c z k) (HS : IsImage T u v ε) (hA : 0 < A) (hw : 0 < w) (hw1 : w ≤ 1)
    (hT : ∀ r, ‖T (rayP r)‖ = A * √((r - r₀) ^ 2 + w ^ 2)) (hω : 0 < ω) (hω8 : ω ≤ 1 / 8)
    (hσ0 : 0 ≤ σ) (hσ : σ ≤ ω / 256) (hr₀ : |r₀| ≤ 3 / 2) (hr₁ : ω ≤ |r₀|) (hE : curv areaFun u c z ≤ 1) :
    ω ^ 2 / 2 ^ 14 - varConst k * e * 5 * wI (1 / 2) ≤
      (2 + e) * curv (logChord (ExpLaw.single q).law) v (fun i => c i + ε i) z * (2 ^ e / e * wI (1 / 2)) := by
  obtain ⟨g, C, hC, gm, g0, gC, hG, H⟩ := S.exists_tilt (η := 1 / 8) (δ := ω / 16) (l := ω / 4) (ω := ω / 4) (r₀ := r₀) (by norm_num) le_rfl (by positivity)
    (by linarith) hσ0 (by linarith) (by positivity) (by linarith) (by positivity) hr₀ (by linarith) (by linarith)
  obtain ⟨iG, M⟩ := ray_curv_low hBM he (by linarith) q hq S D HS hA hw hT hC gm g0 gC hG
  have G0 : ∀ r, 0 ≤ rayAvg e g (rayP r) := fun r => integral_nonneg fun x => mul_nonneg (Real.exp_pos _).le (g0 _)
  have m1 := tilt_wQ_le (l := ω / 4 / 512) (ω := ω / 4) hw hw1 he (by positivity) (by linarith) (by positivity) G0 iG (by linarith) fun r hr => H e r he (by linarith) hr
  have V := D.varConst_nonneg
  have p : 0 < w ^ (-(1 - e)) := by positivity
  have I1 := wI_mono he1 (by norm_num)
  have I0 := wI_pos (e := e) (by linarith)
  have c0 : 0 ≤ curv (logChord (ExpLaw.single q).law) v (fun i => c i + ε i) z := (logFunctional_logChord (ExpLaw.single q) hBM).curv_nonneg (HS.isPolygon D.poly) z
  have iQ : Integrable fun r => wQ w e (r - r₀) := (integrable_wQ hw (by linarith)).comp_sub_right r₀
  have m2 : ∫ r, wQ w e (r - r₀) * min 1 |r - r₀| ≤ w ^ (-(1 - e)) * wI (1 / 2) := by
    calc _ ≤ ∫ r, wQ w e (r - r₀) := integral_mono_of_nonneg (ae_of_all _ fun r => mul_nonneg wQ_nonneg (le_min zero_le_one (abs_nonneg _))) iQ
          (ae_of_all _ fun r => mul_le_of_le_one_right wQ_nonneg (min_le_left _ _))
      _ = w ^ (-(1 - e)) * wI e := by rw [integral_sub_right_eq_self (fun r => wQ w e r) r₀, integral_wQ hw]
      _ ≤ _ := by gcongr
  have m3 : varConst k * e * (4 + curv areaFun u c z) * ∫ r, wQ w e (r - r₀) * min 1 |r - r₀| ≤ varConst k * e * 5 * (w ^ (-(1 - e)) * wI (1 / 2)) := by
    have : 0 ≤ ∫ r, wQ w e (r - r₀) * min 1 |r - r₀| := integral_nonneg fun r => mul_nonneg wQ_nonneg (le_min zero_le_one (abs_nonneg _))
    exact mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) m2 this (by positivity)
  have m4 : (2 + e) * curv (logChord (ExpLaw.single q).law) v (fun i => c i + ε i) z * (2 ^ e / e * (w ^ (-(1 - e)) * wI e)) ≤
      (2 + e) * curv (logChord (ExpLaw.single q).law) v (fun i => c i + ε i) z * (2 ^ e / e * (w ^ (-(1 - e)) * wI (1 / 2))) := by gcongr
  refine le_of_mul_le_mul_left ?_ p
  have : ω / 4 / 512 * (ω / 4) * w ^ (-(1 - e)) = w ^ (-(1 - e)) * (ω ^ 2 / 2 ^ 13) := by ring
  have h5 : w ^ (-(1 - e)) * (ω ^ 2 / 2 ^ 14) ≤ w ^ (-(1 - e)) * (ω ^ 2 / 2 ^ 13) := by gcongr <;> norm_num
  nlinarith

end InverseConstants
