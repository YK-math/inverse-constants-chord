module

public import InverseConstants.Functional

@[expose] public section

/-!
# Logarithmically Lipschitz functions and derivatives of integrals

Nonnegative functions that change at most by the factor `exp (M * dist x y)`. A bounded family of such functions that is
almost everywhere differentiable at a point can be differentiated under the integral.
-/

open Set Filter Topology MeasureTheory

namespace InverseConstants

/-- `f` is nonnegative and changes at most by the factor `exp (M * dist x y)` on `U`. -/
def LogLip {X : Type*} [PseudoMetricSpace X] (U : Set X) (M : ℝ) (f : X → ℝ) : Prop :=
  (∀ x ∈ U, 0 ≤ f x) ∧ ∀ x ∈ U, ∀ y ∈ U, f x ≤ Real.exp (M * dist x y) * f y

section LogLip

variable {X : Type*} [PseudoMetricSpace X] {U : Set X} {M M' : ℝ} {f g : X → ℝ}

lemma LogLip.mono (h : LogLip U M f) (hM : M ≤ M') : LogLip U M' f :=
  ⟨h.1, fun x hx y hy => (h.2 x hx y hy).trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hM dist_nonneg)) (h.1 y hy))⟩

lemma LogLip.subset {V : Set X} (h : LogLip U M f) (hV : V ⊆ U) : LogLip V M f :=
  ⟨fun x hx => h.1 x (hV hx), fun x hx y hy => h.2 x (hV hx) y (hV hy)⟩

lemma LogLip.congr (h : LogLip U M f) (e : ∀ x ∈ U, g x = f x) : LogLip U M g :=
  ⟨fun x hx => by rw [e x hx]; exact h.1 x hx, fun x hx y hy => by rw [e x hx, e y hy]; exact h.2 x hx y hy⟩

lemma LogLip.mul (h : LogLip U M f) (h' : LogLip U M' g) : LogLip U (M + M') fun x => f x * g x := by
  refine ⟨fun x hx => mul_nonneg (h.1 x hx) (h'.1 x hx), fun x hx y hy => ?_⟩
  calc f x * g x ≤ (Real.exp (M * dist x y) * f y) * (Real.exp (M' * dist x y) * g y) :=
        mul_le_mul (h.2 x hx y hy) (h'.2 x hx y hy) (h'.1 x hx) (mul_nonneg (Real.exp_pos _).le (h.1 y hy))
    _ = _ := by rw [add_mul, Real.exp_add]; ring

lemma LogLip.const_mul {a : ℝ} (ha : 0 ≤ a) (h : LogLip U M f) : LogLip U M fun x => a * f x :=
  ⟨fun x hx => mul_nonneg ha (h.1 x hx), fun x hx y hy =>
    (mul_le_mul_of_nonneg_left (h.2 x hx y hy) ha).trans (le_of_eq (by ring))⟩

lemma LogLip.add (h : LogLip U M f) (h' : LogLip U M g) : LogLip U M fun x => f x + g x :=
  ⟨fun x hx => add_nonneg (h.1 x hx) (h'.1 x hx), fun x hx y hy =>
    (add_le_add (h.2 x hx y hy) (h'.2 x hx y hy)).trans (le_of_eq (by ring))⟩

lemma LogLip.rpow {a A : ℝ} (hM : 0 ≤ M) (ha : 0 ≤ a) (haA : a ≤ A) (h : LogLip U M f) :
    LogLip U (A * M) fun x => f x ^ a := by
  refine ⟨fun x hx => Real.rpow_nonneg (h.1 x hx) _, fun x hx y hy => ?_⟩
  refine (Real.rpow_le_rpow (h.1 x hx) (h.2 x hx y hy) ha).trans ?_
  rw [Real.mul_rpow (Real.exp_pos _).le (h.1 y hy), ← Real.exp_mul]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (Real.rpow_nonneg (h.1 y hy) _)
  have := mul_nonneg hM (dist_nonneg (x := x) (y := y))
  nlinarith

lemma LogLip.inf' {κ : Type*} {s : Finset κ} (hs : s.Nonempty) {F : κ → X → ℝ} (h : ∀ k ∈ s, LogLip U M (F k)) :
    LogLip U M fun x => s.inf' hs fun k => F k x := by
  refine ⟨fun x hx => (Finset.le_inf'_iff _ _).2 fun k hk => (h k hk).1 x hx, fun x hx y hy => ?_⟩
  obtain ⟨k, hk, e⟩ := s.exists_mem_eq_inf' hs fun k => F k y
  change s.inf' hs (fun k => F k x) ≤ Real.exp (M * dist x y) * s.inf' hs fun k => F k y
  rw [e]
  exact (Finset.inf'_le _ hk).trans ((h k hk).2 x hx y hy)

lemma LogLip.abs_sub_le {D B : ℝ} (hM : 0 ≤ M) (h : LogLip U M f) (hD : ∀ x ∈ U, ∀ y ∈ U, dist x y ≤ D)
    (hB : ∀ x ∈ U, f x ≤ B) {x y : X} (hx : x ∈ U) (hy : y ∈ U) :
    |f x - f y| ≤ M * Real.exp (M * D) * B * dist x y := by
  have key : ∀ {x y : X}, x ∈ U → y ∈ U → f x - f y ≤ M * Real.exp (M * D) * B * dist x y := fun {x y} hx hy => by
    set z := M * dist x y with hz
    have hz0 : 0 ≤ z := mul_nonneg hM dist_nonneg
    have h1 : Real.exp z - 1 ≤ z * Real.exp z := by
      have h2 := Real.add_one_le_exp (-z)
      have h3 : Real.exp (-z) * Real.exp z = 1 := by rw [← Real.exp_add]; simp
      nlinarith [Real.exp_pos z]
    have h4 : Real.exp z ≤ Real.exp (M * D) := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hD x hx y hy) hM)
    have h5 := h.2 x hx y hy
    have h6 := h.1 y hy
    calc f x - f y ≤ (Real.exp z - 1) * f y := by linarith
      _ ≤ z * Real.exp z * f y := mul_le_mul_of_nonneg_right h1 h6
      _ ≤ z * Real.exp (M * D) * B := by
        have := hB y hy
        gcongr
      _ = _ := by rw [hz]; ring
  rw [abs_le]
  refine ⟨?_, key hx hy⟩
  have := key hy hx
  rw [dist_comm] at this; linarith

end LogLip

variable {ι : Type} [Fintype ι] {c : ι → ℝ}

/-- A positive `C¹` function is logarithmically Lipschitz near each point. -/
lemma exists_logLip {f : (ι → ℝ) → ℝ} (hf : ContDiff ℝ 1 f) (hc : 0 < f c) :
    ∃ M, 0 ≤ M ∧ ∀ᶠ r in 𝓝[>] (0 : ℝ), LogLip (Metric.ball c r) M f := by
  obtain ⟨K, t, ht, hK⟩ := (hf.contDiffAt.log hc.ne').exists_lipschitzOnWith
  have hp : ∀ᶠ x in 𝓝 c, 0 < f x := hf.continuous.continuousAt.eventually (eventually_gt_nhds hc)
  obtain ⟨r₀, hr₀, hsub⟩ := Metric.mem_nhds_iff.1 (inter_mem ht hp)
  refine ⟨K, K.2, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hr₀] with r hr
  have hsub' := (Metric.ball_subset_ball hr.2.le).trans hsub
  refine ⟨fun x hx => (hsub' hx).2.le, fun x hx y hy => ?_⟩
  have h1 := hK.dist_le_mul x (hsub' hx).1 y (hsub' hy).1
  rw [Real.dist_eq] at h1
  have h2 := (abs_le.1 h1).2
  have p1 : 0 < f x := (hsub' hx).2
  have p2 : 0 < f y := (hsub' hy).2
  calc f x = Real.exp (Real.log (f x)) := (Real.exp_log p1).symm
    _ ≤ Real.exp (K * dist x y + Real.log (f y)) := Real.exp_le_exp.2 (by linarith)
    _ = _ := by rw [Real.exp_add, Real.exp_log p2]

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- The derivative of a measurable family is measurable. -/
lemma aestronglyMeasurable_fderiv {F : (ι → ℝ) → α → ℝ} {r : ℝ} (hr : 0 < r)
    (hm : ∀ x ∈ Metric.ball c r, AEStronglyMeasurable (F x) μ) (hd : ∀ᵐ a ∂μ, DifferentiableAt ℝ (F · a) c) :
    AEStronglyMeasurable (fun a => fderiv ℝ (F · a) c) μ := by
  classical
  have e : (fun a => fderiv ℝ (F · a) c) = fun a => ∑ i, fderiv ℝ (F · a) c (Pi.single i 1) •
      (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ) := by
    funext a; ext z
    rw [clm_eq_sum (fderiv ℝ (F · a) c) z]
    simp [mul_comm]
  rw [e]
  refine Finset.aestronglyMeasurable_fun_sum _ fun i _ => AEStronglyMeasurable.smul_const ?_ _
  set h : ℕ → ℝ := fun n => r / 2 * (1 / ((n : ℝ) + 1)) with hh
  have hpos : ∀ n, 0 < h n := fun n => by positivity
  have hle : ∀ n, h n < r := fun n => by
    have : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [n.cast_nonneg (α := ℝ)]
    simp only [hh]; nlinarith
  have hlim : Tendsto h atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => (hpos n).ne'⟩
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (r / 2)
    rw [mul_zero] at this; exact this
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun n a => (h n)⁻¹ • (F (c + h n • Pi.single i 1) a - F c a)) (fun n => ?_) ?_
  · refine ((hm (c + h n • Pi.single i 1) ?_).sub (hm c (Metric.mem_ball_self hr))).const_smul (h n)⁻¹
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (hpos n).le]
    have h1 : ‖(Pi.single i 1 : ι → ℝ)‖ = 1 := by
      rw [Pi.norm_single (G := fun _ : ι => ℝ)]; exact norm_one
    rw [h1, mul_one]; exact hle n
  · filter_upwards [hd] with a ha
    have h1 : HasDerivAt (fun t : ℝ => F (c + t • Pi.single i 1) a) (fderiv ℝ (F · a) c (Pi.single i 1)) 0 :=
      ha.hasFDerivAt.hasLineDerivAt _
    have h2 := h1.tendsto_slope_zero.comp hlim
    simpa [Function.comp_def] using h2

/-- Differentiation under the integral for logarithmically Lipschitz families. -/
theorem differentiableAt_integral [IsFiniteMeasure μ] {F : (ι → ℝ) → α → ℝ} {r M B : ℝ} (hr : 0 < r) (hM : 0 ≤ M)
    (hB : 0 ≤ B) (hm : ∀ x ∈ Metric.ball c r, AEStronglyMeasurable (F x) μ)
    (hb : ∀ᵐ a ∂μ, ∀ x ∈ Metric.ball c r, F x a ≤ B) (hl : ∀ᵐ a ∂μ, LogLip (Metric.ball c r) M (F · a))
    (hd : ∀ᵐ a ∂μ, DifferentiableAt ℝ (F · a) c) : DifferentiableAt ℝ (fun x => ∫ a, F x a ∂μ) c := by
  set C := M * Real.exp (M * (2 * r)) * B with hC
  have hC0 : 0 ≤ C := by positivity
  have hball := Metric.ball_mem_nhds c hr
  refine (hasFDerivAt_integral_of_dominated_loc_of_lip (F' := fun a => fderiv ℝ (F · a) c) (bound := fun _ => C)
    hball (eventually_of_mem hball hm) ?_ (aestronglyMeasurable_fderiv hr hm hd) ?_ (integrable_const _)
    (hd.mono fun a ha => ha.hasFDerivAt)).2.differentiableAt
  · refine Integrable.of_bound (C := B) (hm c (Metric.mem_ball_self hr)) ?_
    filter_upwards [hb, hl] with a h1 h2
    rw [Real.norm_of_nonneg (h2.1 c (Metric.mem_ball_self hr))]
    exact h1 c (Metric.mem_ball_self hr)
  · filter_upwards [hb, hl] with a h1 h2
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    rw [Real.dist_eq, Real.coe_nnabs, abs_of_nonneg hC0]
    refine h2.abs_sub_le hM (fun x hx y hy => ?_) h1 hx hy
    have := dist_triangle_right x y c
    rw [Metric.mem_ball] at hx hy; linarith

end InverseConstants
