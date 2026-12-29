module

public import InverseConstants.SmoothBody

@[expose] public section

/-!
# The first variation at a smooth body

The mass of a nonnegative function under the cone chord measure is an integral over the normal angle `φ` of the upper end point and
the angle `t` which parametrizes the direction of the chord as on the disk.
-/

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace InverseConstants

variable {h h1 h2 : ℝ → ℝ} {K : Set Plane} {q : ℝ} {V : Dir → ℝ}

/-- The weight of the normal angle. -/
noncomputable def angWeight (h h2 : ℝ → ℝ) (V : Dir → ℝ) (φ : ℝ) : ℝ := h φ * (h φ + h2 φ) * V (φ : Dir)

lemma IsSmoothSupp.angWeight_nonneg (H : IsSmoothSupp h h1 h2) (hV : ∀ φ, 0 ≤ V φ) (φ : ℝ) : 0 ≤ angWeight h h2 V φ :=
  mul_nonneg (mul_nonneg (H.pos φ).le (H.curv φ).le) (hV _)

lemma lintegral_half (θ : ℝ) (G : ℝ → ℝ≥0∞) : ∫⁻ φ in Ioo θ (θ + Real.pi), G φ =
    ∫⁻ t in Ioo 0 (2 * Real.pi), ENNReal.ofReal (1 / 2) * G (θ + Real.pi - t / 2) := by
  have hd : ∀ t ∈ Ioo 0 (2 * Real.pi), HasDerivWithinAt (fun t : ℝ => θ + Real.pi - t / 2) (-(1 / 2)) (Ioo 0 (2 * Real.pi)) t :=
    fun t _ => (((hasDerivAt_id' t).div_const 2).const_sub _).hasDerivWithinAt
  have hi : InjOn (fun t : ℝ => θ + Real.pi - t / 2) (Ioo 0 (2 * Real.pi)) := fun a _ b _ e => by simp only at e; linarith
  have e : (fun t : ℝ => θ + Real.pi - t / 2) '' Ioo 0 (2 * Real.pi) = Ioo θ (θ + Real.pi) := by
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩; exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
    · intro hx; exact ⟨2 * (θ + Real.pi - x), ⟨by linarith [hx.2], by linarith [hx.1]⟩, by ring⟩
  rw [← e, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hd hi, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]

lemma IsSmoothSupp.lintegral_rate (H : IsSmoothSupp h h1 h2) (hK : IsBody K) (hs : ∀ φ : ℝ, supp K (φ : Dir) = h φ) (hq : 1 ≤ q)
    (hV : Continuous V) :
    ∫⁻ p in lines K, ENNReal.ofReal (rate q K V p) = ∫⁻ θ in Ioc 0 Real.pi, ∫⁻ t in Ioo 0 (2 * Real.pi),
      ENNReal.ofReal (q * chord K θ (offs h h1 θ (θ + Real.pi - t / 2)) ^ (q - 1) * angWeight h h2 V (θ + Real.pi - t / 2)) := by
  have hm : AEMeasurable (fun p => ENNReal.ofReal (rate q K V p)) (volume.restrict (lines K)) := by
    have := (hK.integrableOn_pow_mul hq (hK.integrableOn_speed_mul hV)).const_mul 2
    refine (this.aemeasurable.congr (ae_of_all _ fun p => ?_)).ennreal_ofReal
    simp only [rate]; ring
  have e1 : volume.restrict (lines K) = (volume.restrict (strip : Set (ℝ × ℝ))).restrict (cross K) := by
    rw [Measure.restrict_restrict hK.measurableSet_cross, inter_comm, lines]
  have e2 : (volume.restrict (strip : Set (ℝ × ℝ))) = (volume.restrict (Ioc 0 Real.pi)).prod volume := by
    rw [strip, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  rw [e1] at hm ⊢
  rw [← lintegral_indicator hK.measurableSet_cross, e2]
  rw [← aemeasurable_indicator_iff hK.measurableSet_cross, e2] at hm
  rw [lintegral_prod _ hm]
  refine lintegral_congr fun θ => ?_
  have e3 : ∫⁻ s, (cross K).indicator (fun p => ENNReal.ofReal (rate q K V p)) (θ, s) =
      ∫⁻ s in {s | |s| < supp K (θ : Dir)}, ENNReal.ofReal (rate q K V (θ, s)) := by
    rw [← lintegral_indicator (measurableSet_lt (by fun_prop) (by fun_prop))]
    rfl
  rw [e3, H.lintegral_offs hs, lintegral_half]
  refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
  have hφ : θ + Real.pi - t / 2 ∈ Ioo θ (θ + Real.pi) := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  set φ := θ + Real.pi - t / 2 with hφd
  have h6 : 0 < Real.sin (φ - θ) := Real.sin_pos_of_pos_of_lt_pi (by linarith [hφ.1]) (by linarith [hφ.2])
  rw [← ENNReal.ofReal_mul (mul_pos (H.curv φ) h6).le, ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  rw [rate, H.speed_eq hK hs hφ, H.normal_eq hK hs hφ, angWeight]
  field_simp

/-- The order of the integrations over the angles can be changed for periodic functions of the normal angle. -/
lemma lintegral_angles {U : ℝ → ℝ → ℝ≥0∞} (hU : Measurable (Function.uncurry U)) (hp : ∀ φ t, U (φ + Real.pi) t = U φ t) :
    ∫⁻ θ in Ioc 0 Real.pi, ∫⁻ t in Ioo 0 (2 * Real.pi), U (θ + Real.pi - t / 2) t =
      ∫⁻ t in Ioo 0 (2 * Real.pi), ∫⁻ φ in Ioc 0 Real.pi, U φ t := by
  rw [lintegral_lintegral_swap]
  · refine lintegral_congr fun t => ?_
    have := lintegral_shift (fun φ => U φ t) 0 Real.pi (Real.pi - t / 2)
    simp only [← add_sub_assoc] at this
    rw [this, zero_add, show Real.pi + Real.pi - t / 2 = (Real.pi - t / 2) + Real.pi by ring,
      lintegral_periodic Real.pi_pos (fun φ => hp φ t) _ 0, zero_add]
  · exact (hU.comp (by fun_prop : Measurable fun x : ℝ × ℝ => (x.1 + Real.pi - x.2 / 2, x.2))).aemeasurable

/-- An upper bound for the mass of a nonnegative function. -/
lemma IsSmoothSupp.lintegral_rate_le (H : IsSmoothSupp h h1 h2) (hK : IsBody K) (hs : ∀ φ : ℝ, supp K (φ : Dir) = h φ) (hq : 1 ≤ q)
    (hV : Continuous V) (hV0 : ∀ φ, 0 ≤ V φ) {U : ℝ → ℝ → ℝ} (hU : Measurable (Function.uncurry U))
    (hp : ∀ φ t, U (φ + Real.pi) t = U φ t)
    (h' : ∀ φ, ∀ t ∈ Ioo 0 (2 * Real.pi), (gap h h1 φ t / Real.sin (t / 2)) ^ (q - 1) * angWeight h h2 V φ ≤ U φ t) :
    ∫⁻ p in lines K, ENNReal.ofReal (rate q K V p) ≤
      ENNReal.ofReal q * ∫⁻ t in Ioo 0 (2 * Real.pi), ∫⁻ φ in Ioc 0 Real.pi, ENNReal.ofReal (U φ t) := by
  rw [H.lintegral_rate hK hs hq hV, ← lintegral_angles (U := fun φ t => ENNReal.ofReal (U φ t)) hU.ennreal_ofReal
    (fun φ t => by simp only [hp]), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun θ => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono_ae' measurableSet_Ioo (ae_of_all _ fun t ht => ?_)
  rw [← ENNReal.ofReal_mul (by linarith)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hc := H.chord_le hK hs ht (θ := θ) (φ := θ + Real.pi - t / 2) (by ring)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h' _ t ht) (by linarith))
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (H.angWeight_nonneg hV0 _)) (by linarith)
  exact Real.rpow_le_rpow (chord_nonneg _ _ _) hc (by linarith)

end InverseConstants
