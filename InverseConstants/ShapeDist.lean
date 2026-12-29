/-
Copyright (c) 2026 YK-math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: YK-math
-/
module


public import InverseConstants.AreaLimit
public import InverseConstants.CubeTime

@[expose] public section

/-!
# The derivative distance of two bodies

`shapeDist K L` is the `L²` norm over a half turn of the derivative of the difference of the logarithmic support functions.
It controls half the oscillation, and its square is at most a constant times the deficit of the area plus the square of half the
oscillation.
-/

open Set Filter Topology MeasureTheory
open scoped NNReal Pointwise

namespace InverseConstants

variable {f g u v : Dir → ℝ} {K L : Set Plane} {k : ℝ}

/-- Lipschitz functions of the direction. -/
def DirLip (u : Dir → ℝ) : Prop := PerLip fun t : ℝ => u (t : Dir)

/-- The integral of the square of the derivative over a half turn. -/
noncomputable def slopeSq (u : Dir → ℝ) : ℝ := ∫ θ in (0 : ℝ)..Real.pi, deriv (fun t : ℝ => u (t : Dir)) θ ^ 2

/-- The `L²` norm over a half turn of the derivative of the difference of the logarithmic support functions. -/
noncomputable def shapeDist (K L : Set Plane) : ℝ := Real.sqrt (slopeSq fun θ => logSupp L θ - logSupp K θ)

lemma slopeSq_nonneg (u : Dir → ℝ) : 0 ≤ slopeSq u := intervalIntegral.integral_nonneg Real.pi_pos.le fun _ _ => sq_nonneg _

lemma shapeDist_nonneg (K L : Set Plane) : 0 ≤ shapeDist K L := Real.sqrt_nonneg _

lemma shapeDist_sq (K L : Set Plane) : shapeDist K L ^ 2 = slopeSq fun θ => logSupp L θ - logSupp K θ := Real.sq_sqrt (slopeSq_nonneg _)

lemma slopeSq_add_const (u : Dir → ℝ) (a : ℝ) : slopeSq (fun θ => u θ + a) = slopeSq u := by
  unfold slopeSq; congr 1; funext θ; rw [deriv_add_const]

lemma slopeSq_mul (u : Dir → ℝ) (a : ℝ) : slopeSq (fun θ => a * u θ) = a ^ 2 * slopeSq u := by
  unfold slopeSq; rw [← intervalIntegral.integral_const_mul]; congr 1; funext θ
  rw [deriv_const_mul_field]; ring

lemma slopeSq_neg (u : Dir → ℝ) : slopeSq (fun θ => -u θ) = slopeSq u := by
  have := slopeSq_mul u (-1); simpa using this

lemma shapeDist_comm (K L : Set Plane) : shapeDist K L = shapeDist L K := by
  unfold shapeDist; rw [← slopeSq_neg]; congr 2; funext θ; ring

namespace DirLip

lemma continuous (h : DirLip u) : Continuous u := continuous_of_coe (PerLip.continuous h)
lemma add (hu : DirLip u) (hv : DirLip v) : DirLip fun θ => u θ + v θ := PerLip.add hu hv
lemma sub (hu : DirLip u) (hv : DirLip v) : DirLip fun θ => u θ - v θ := PerLip.sub hu hv
lemma const_mul (hu : DirLip u) (a : ℝ) : DirLip fun θ => a * u θ := PerLip.const_mul hu a
lemma add_const (hu : DirLip u) (a : ℝ) : DirLip fun θ => u θ + a := PerLip.add hu (PerLip.const a)
lemma neg (hu : DirLip u) : DirLip fun θ => -u θ := by simpa using hu.const_mul (-1)

/-- The oscillation is controlled by the derivative. -/
lemma sq_sub_le (hu : DirLip u) (x y : Dir) : (u x - u y) ^ 2 ≤ Real.pi * slopeSq u := by
  have hp := Real.pi_pos
  set w : ℝ → ℝ := fun t => u (t : Dir) with hw
  have hu' : PerLip w := hu
  have key : ∀ a ∈ Icc (0 : ℝ) Real.pi, ∀ b ∈ Icc (0 : ℝ) Real.pi, a ≤ b → (w b - w a) ^ 2 ≤ Real.pi * slopeSq u := fun a ha b hb hab => by
    have h1 := (hu'.ac a b).integral_deriv_eq_sub
    have h2 : ∫ θ in a..b, deriv w θ ^ 2 ≤ slopeSq u :=
      intervalIntegral.integral_mono_interval ha.1 hab hb.2 (ae_of_all _ fun _ => sq_nonneg _) (hu'.ii_deriv_sq _ _)
    have i1 : IntervalIntegrable (deriv w) volume a b := by
      have := hu'.ii_deriv_mul (F := fun _ => 1) (M := 1) measurable_const (by simp) a b
      simpa using this
    have h3 : ∀ c : ℝ, 0 ≤ (∫ θ in a..b, deriv w θ ^ 2) - 2 * c * (w b - w a) + c ^ 2 * (b - a) := fun c => by
      have : ∫ θ in a..b, (deriv w θ - c) ^ 2 = (∫ θ in a..b, deriv w θ ^ 2) - 2 * c * (w b - w a) + c ^ 2 * (b - a) := by
        have e : ∀ θ, (deriv w θ - c) ^ 2 = deriv w θ ^ 2 - 2 * c * deriv w θ + c ^ 2 := fun θ => by ring
        simp only [e]
        rw [intervalIntegral.integral_add ((hu'.ii_deriv_sq _ _).sub (i1.const_mul _)) intervalIntegrable_const,
          intervalIntegral.integral_sub (hu'.ii_deriv_sq _ _) (i1.const_mul _), intervalIntegral.integral_const_mul, h1,
          intervalIntegral.integral_const, smul_eq_mul]
        ring
      rw [← this]
      exact intervalIntegral.integral_nonneg hab fun _ _ => sq_nonneg _
    have S0 := slopeSq_nonneg u
    have h4 := h3 ((w b - w a) / Real.pi)
    have h5 : ((w b - w a) / Real.pi) ^ 2 * (b - a) ≤ ((w b - w a) / Real.pi) ^ 2 * Real.pi :=
      mul_le_mul_of_nonneg_left (by linarith [ha.1, hb.2]) (sq_nonneg _)
    have h6 : 0 ≤ slopeSq u - (w b - w a) ^ 2 / Real.pi := by
      have e : ((w b - w a) / Real.pi) ^ 2 * Real.pi - 2 * ((w b - w a) / Real.pi) * (w b - w a) = -((w b - w a) ^ 2 / Real.pi) := by
        field_simp; ring
      linarith
    have h7 : (w b - w a) ^ 2 / Real.pi ≤ slopeSq u := by linarith
    rw [div_le_iff₀ hp] at h7; linarith
  have ex : ∀ x : Dir, ∃ a ∈ Icc (0 : ℝ) Real.pi, w a = u x := fun x => by
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
    obtain ⟨a, ha, e⟩ := hu'.per.exists_mem_Ico₀ hp t
    exact ⟨a, ⟨ha.1, ha.2.le⟩, e.symm⟩
  obtain ⟨a, ha, ea⟩ := ex x
  obtain ⟨b, hb, eb⟩ := ex y
  rw [← ea, ← eb]
  rcases le_total a b with h | h
  · have := key a ha b hb h; nlinarith
  · exact key b hb a ha h

end DirLip

lemma IsBody.dirLip_logSupp (hK : IsBody K) : DirLip (logSupp K) := by
  obtain ⟨m, hm, h⟩ := hK.exists_le_supp
  exact hK.perLip_supp.log hm fun θ => h _

lemma dirLip_sub (hK : IsBody K) (hL : IsBody L) : DirLip fun θ => logSupp L θ - logSupp K θ := hL.dirLip_logSupp.sub hK.dirLip_logSupp

/-- Half the oscillation is controlled by the derivative distance. -/
theorem logDist_sq_le (hK : IsBody K) (hL : IsBody L) : logDist K L ^ 2 ≤ Real.pi / 4 * shapeDist K L ^ 2 := by
  obtain ⟨i, j, -, -, h⟩ := exists_extreme (dirLip_sub hK hL).continuous
  have h1 := (dirLip_sub hK hL).sq_sub_le i j
  rw [shapeDist_sq, logDist, h]
  linarith

lemma logDist_le_shapeDist (hK : IsBody K) (hL : IsBody L) : logDist K L ≤ shapeDist K L := by
  refine le_of_sq_le_sq ?_ (shapeDist_nonneg K L)
  have := logDist_sq_le hK hL
  have : Real.pi / 4 * shapeDist K L ^ 2 ≤ 1 * shapeDist K L ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith [Real.pi_le_four]) (sq_nonneg _)
  linarith

/-- The derivative of the logarithmic support function is bounded by the inverse of the ratio. -/
lemma IsBody.abs_deriv_logSupp_le (hK : IsBody K) (hk : 0 < k) (rK : Round k K) {θ : ℝ}
    (hθ : DifferentiableAt ℝ (fun t : ℝ => logSupp K (t : Dir)) θ) : |deriv (fun t : ℝ => logSupp K (t : Dir)) θ| ≤ k⁻¹ := by
  obtain ⟨i, -, hi, -, -⟩ := exists_extreme hK.continuous_supp
  have h1 := hK.abs_deriv_supp_le hi θ
  have h2 : HasDerivAt (fun t : ℝ => supp K (t : Dir)) (supp K (θ : Dir) * deriv (fun t : ℝ => logSupp K (t : Dir)) θ) θ := by
    have := hθ.hasDerivAt.exp
    simp only [hK.exp_logSupp] at this
    exact this
  rw [h2.deriv, abs_mul, abs_of_pos (hK.supp_pos _)] at h1
  have h3 := rK i θ
  have h4 := hK.supp_pos i
  rw [← mul_le_mul_iff_of_pos_left (mul_pos hk h4)]
  have h5 := mul_le_mul_of_nonneg_right h3 (abs_nonneg (deriv (fun t : ℝ => logSupp K (t : Dir)) θ))
  have : k * supp K i * k⁻¹ = supp K i := by field_simp
  linarith

lemma Round.le_one (hK : IsBody K) (rK : Round k K) : k ≤ 1 := by
  have := rK ((0 : ℝ) : Dir) ((0 : ℝ) : Dir)
  have h0 := hK.supp_pos ((0 : ℝ) : Dir)
  by_contra h; push Not at h; nlinarith

lemma Round.log_le (hK : IsBody K) (hk : 0 < k) (rK : Round k K) (θ φ : Dir) : Real.log k + logSupp K θ ≤ logSupp K φ := by
  rw [logSupp, ← Real.log_mul hk.ne' (hK.supp_pos θ).ne']
  exact Real.log_le_log (mul_pos hk (hK.supp_pos θ)) (rK θ φ)

lemma logDist_le_log (hK : IsBody K) (hL : IsBody L) (hk : 0 < k) (rK : Round k K) (rL : Round k L) : logDist K L ≤ -Real.log k := by
  obtain ⟨i, j, -, -, h⟩ := exists_extreme (dirLip_sub hK hL).continuous
  rw [logDist, h]
  linarith [rK.log_le hK hk j i, rL.log_le hL hk i j]

variable {Φ : Set Plane → ℝ} {η : Set Plane → Measure Dir}

/-- Comparison of the values of a functional at two bodies. -/
lemma LogFunctional.abs_sub_le (H : LogFunctional Φ η) (hf : Continuous f) (hg : Continuous g) {s : ℝ} (h : ∀ θ, |f θ - g θ| ≤ s) :
    |Φ (wulff id f) - Φ (wulff id g)| ≤ s := by
  have h1 := H.wulff_le_add (isBody_wulff_id hf) (isBody_wulff_id hg) (s := s) fun θ => by linarith [(abs_le.1 (h θ)).2]
  have h2 := H.wulff_le_add (isBody_wulff_id hg) (isBody_wulff_id hf) (s := s) fun θ => by linarith [(abs_le.1 (h θ)).1]
  rw [abs_le]; constructor <;> linarith

/-- After the values of a functional are made equal, the logarithmic support functions differ by at most the full oscillation. -/
lemma LogFunctional.abs_add_le (H : LogFunctional Φ η) (hK : IsBody K) (hL : IsBody L) (θ : Dir) :
    |logSupp L θ - logSupp K θ + (Φ K - Φ L)| ≤ 2 * logDist K L := by
  obtain ⟨i, j, hi, hj, h⟩ := exists_extreme (dirLip_sub hK hL).continuous
  have h1 := H.wulff_le_add (u := id) (c := logSupp L) (c' := logSupp K) (by rwa [hL.wulff_logSupp]) (by rwa [hK.wulff_logSupp])
    (s := logSupp L i - logSupp K i) fun φ => by linarith [hi φ]
  have h2 := H.wulff_le_add (u := id) (c := logSupp K) (c' := logSupp L) (by rwa [hK.wulff_logSupp]) (by rwa [hL.wulff_logSupp])
    (s := -(logSupp L j - logSupp K j)) fun φ => by linarith [hj φ]
  rw [hK.wulff_logSupp, hL.wulff_logSupp] at h1 h2
  rw [logDist, h, abs_le]
  constructor <;> linarith [hi θ, hj θ]

/-- The midpoint deficit is at most half the oscillation. -/
lemma LogFunctional.deficit_le (H : LogFunctional Φ η) (hK : IsBody K) (hL : IsBody L) : deficit Φ K L ≤ logDist K L := by
  obtain ⟨i, j, hi, hj, h⟩ := exists_extreme (dirLip_sub hK hL).continuous
  have hm := isBody_wulff_id (continuous_interp hK.continuous_logSupp hL.continuous_logSupp (1 / 2))
  have h1 := H.wulff_le_add (u := id) (c' := logSupp K) hm (by rwa [hK.wulff_logSupp])
    (s := (logSupp L i - logSupp K i) / 2) fun φ => by unfold interp; linarith [hi φ]
  have h2 := H.wulff_le_add (u := id) (c' := logSupp L) hm (by rwa [hL.wulff_logSupp])
    (s := -(logSupp L j - logSupp K j) / 2) fun φ => by unfold interp; linarith [hj φ]
  rw [hK.wulff_logSupp] at h1; rw [hL.wulff_logSupp] at h2
  rw [logDist, h, deficit]; linarith [hi j]

lemma LogFunctional.deficit_nonneg (H : LogFunctional Φ η) (hK : IsBody K) (hL : IsBody L) : 0 ≤ deficit Φ K L := by
  have := H.concave hK hL (t := 1 / 2) (by norm_num) (by norm_num)
  unfold deficit; linarith

/-- **The functional lies below its first variation.** -/
lemma LogFunctional.le_tangent (H : LogFunctional Φ η) (hK : IsBody K) (hv : Continuous v) :
    Φ (wulff id fun θ => logSupp K θ + v θ) ≤ Φ K + ∫ θ, v θ ∂η K := by
  have hB : IsBody (wulff id fun θ => logSupp K θ + v θ) := isBody_wulff_id (hK.continuous_logSupp.add hv)
  set L := wulff id fun θ => logSupp K θ + v θ with hL
  have d := H.deriv hK hv
  have h1 : ∀ t ∈ Ioo (0 : ℝ) 1, Φ L - Φ K ≤ t⁻¹ * (Φ (wulff id fun θ => logSupp K θ + t * v θ) - Φ K) := fun t ht => by
    have h2 := H.concave hK hB ht.1.le ht.2.le
    have h3 : Φ (wulff id (interp (logSupp K) (logSupp L) t)) ≤ Φ (wulff id fun θ => logSupp K θ + t * v θ) := by
      refine H.mono (isBody_wulff_id (continuous_interp hK.continuous_logSupp hB.continuous_logSupp t))
        (isBody_wulff_id (hK.continuous_logSupp.add (hv.const_mul t))) (wulff_mono fun θ => ?_)
      have := mul_le_mul_of_nonneg_left (logSupp_wulff_le hB θ) ht.1.le
      simp only [id] at this
      unfold interp; linarith
    rw [← div_eq_inv_mul, le_div_iff₀ ht.1]; linarith
  have h4 := hasDerivAt_iff_tendsto_slope_zero.1 d
  have h5 : Tendsto (fun t : ℝ => t⁻¹ * (Φ (wulff id fun θ => logSupp K θ + t * v θ) - Φ K)) (𝓝[>] 0) (𝓝 (∫ θ, v θ ∂η K)) := by
    refine (h4.mono_left (nhdsWithin_mono _ fun x hx => (ne_of_gt hx : x ≠ 0))).congr fun t => ?_
    simp [hK.wulff_logSupp]
  have := ge_of_tendsto h5 (by filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht using h1 t ht)
  linarith

/-- Four times the midpoint deficit is at most the pairing. -/
theorem LogFunctional.four_deficit_le (H : LogFunctional Φ η) (hK : IsBody K) (hL : IsBody L) :
    4 * deficit Φ K L ≤ ∫ θ, (logSupp L θ - logSupp K θ) ∂η K - ∫ θ, (logSupp L θ - logSupp K θ) ∂η L := by
  have hw := (dirLip_sub hK hL).continuous
  have h1 := H.le_tangent hK (hw.const_mul (1 / 2))
  have h2 := H.le_tangent hL (hw.const_mul (-(1 / 2)))
  rw [integral_const_mul] at h1 h2
  have e1 : (fun θ => logSupp K θ + 1 / 2 * (logSupp L θ - logSupp K θ)) = interp (logSupp K) (logSupp L) (1 / 2) := by
    funext θ; unfold interp; ring
  have e2 : (fun θ => logSupp L θ + -(1 / 2) * (logSupp L θ - logSupp K θ)) = interp (logSupp K) (logSupp L) (1 / 2) := by
    funext θ; unfold interp; ring
  rw [e1] at h1; rw [e2] at h2
  unfold deficit; linarith

end InverseConstants
