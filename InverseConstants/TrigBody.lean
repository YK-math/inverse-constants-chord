module

public import InverseConstants.SmoothRate

@[expose] public section

/-!
# Bodies whose logarithmic support function is a small trigonometric polynomial
-/

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace InverseConstants

/-- The frequencies `4 i + 2`. -/
def freq (i : ℕ) : ℝ := 4 * i + 2

/-- The polynomial `∑ a i cos ((4 i + 2) x)`. -/
noncomputable def trig (M : ℕ) (a : ℕ → ℝ) (x : ℝ) : ℝ := ∑ i ∈ Finset.range M, a i * Real.cos (freq i * x)

/-- Its derivative. -/
noncomputable def trig1 (M : ℕ) (a : ℕ → ℝ) (x : ℝ) : ℝ := ∑ i ∈ Finset.range M, -(a i * freq i) * Real.sin (freq i * x)

/-- Its second derivative. -/
noncomputable def trig2 (M : ℕ) (a : ℕ → ℝ) (x : ℝ) : ℝ := ∑ i ∈ Finset.range M, -(a i * freq i ^ 2) * Real.cos (freq i * x)

/-- A bound for the polynomial and its first two derivatives. -/
noncomputable def trigBd (M : ℕ) (a : ℕ → ℝ) : ℝ := 1 + ∑ i ∈ Finset.range M, |a i| * freq i ^ 2

variable {M : ℕ} {a : ℕ → ℝ} {s : ℝ}

lemma freq_ge (i : ℕ) : 2 ≤ freq i := by unfold freq; have := Nat.cast_nonneg (α := ℝ) i; linarith

lemma trigBd_pos (M : ℕ) (a : ℕ → ℝ) : 1 ≤ trigBd M a :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => by positivity)

lemma sum_le_trigBd {f : ℕ → ℝ} (h : ∀ i, |f i| ≤ |a i| * freq i ^ 2) : |∑ i ∈ Finset.range M, f i| ≤ trigBd M a := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => h i).trans ?_)
  unfold trigBd; linarith

lemma abs_trig_le (x : ℝ) : |trig M a x| ≤ trigBd M a := sum_le_trigBd fun i => by
  have := freq_ge i
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left ((Real.abs_cos_le_one _).trans (by nlinarith)) (abs_nonneg _)

lemma abs_trig1_le (x : ℝ) : |trig1 M a x| ≤ trigBd M a := sum_le_trigBd fun i => by
  have := freq_ge i
  rw [abs_mul, abs_neg, abs_mul, abs_of_nonneg (by linarith : 0 ≤ freq i), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  nlinarith [Real.abs_sin_le_one (freq i * x), abs_nonneg (Real.sin (freq i * x))]

lemma abs_trig2_le (x : ℝ) : |trig2 M a x| ≤ trigBd M a := sum_le_trigBd fun i => by
  rw [abs_mul, abs_neg, abs_mul, abs_of_nonneg (sq_nonneg (freq i)), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  nlinarith [Real.abs_cos_le_one (freq i * x), sq_nonneg (freq i)]

lemma hasDerivAt_trig (x : ℝ) : HasDerivAt (trig M a) (trig1 M a x) x := by
  unfold trig trig1
  refine HasDerivAt.fun_sum fun i _ => ?_
  exact ((((hasDerivAt_id' x).const_mul (freq i)).cos).const_mul (a i)).congr_deriv (by ring)

lemma hasDerivAt_trig1 (x : ℝ) : HasDerivAt (trig1 M a) (trig2 M a x) x := by
  unfold trig1 trig2
  refine HasDerivAt.fun_sum fun i _ => ?_
  exact ((((hasDerivAt_id' x).const_mul (freq i)).sin).const_mul (-(a i * freq i))).congr_deriv (by ring)

lemma continuous_trig : Continuous (trig M a) := by unfold trig; fun_prop
lemma continuous_trig1 : Continuous (trig1 M a) := by unfold trig1; fun_prop
lemma continuous_trig2 : Continuous (trig2 M a) := by unfold trig2; fun_prop

lemma freq_mul_add_pi (i : ℕ) (x : ℝ) : freq i * (x + Real.pi) = freq i * x + ((2 * i + 1 : ℕ) : ℝ) * (2 * Real.pi) := by
  unfold freq; push_cast; ring

lemma cos_freq_add_pi (i : ℕ) (x : ℝ) : Real.cos (freq i * (x + Real.pi)) = Real.cos (freq i * x) := by
  rw [freq_mul_add_pi]; exact Real.cos_add_nat_mul_two_pi _ _

lemma sin_freq_add_pi (i : ℕ) (x : ℝ) : Real.sin (freq i * (x + Real.pi)) = Real.sin (freq i * x) := by
  rw [freq_mul_add_pi]; exact Real.sin_add_nat_mul_two_pi _ _

lemma trig_periodic (M : ℕ) (a : ℕ → ℝ) : Function.Periodic (trig M a) Real.pi := fun x => by
  simp only [trig, cos_freq_add_pi]

lemma trig1_periodic (M : ℕ) (a : ℕ → ℝ) : Function.Periodic (trig1 M a) Real.pi := fun x => by
  simp only [trig1, sin_freq_add_pi]

lemma trig2_periodic (M : ℕ) (a : ℕ → ℝ) : Function.Periodic (trig2 M a) Real.pi := fun x => by
  simp only [trig2, cos_freq_add_pi]

/-- The polynomial on the undirected directions. -/
noncomputable def trigDir (M : ℕ) (a : ℕ → ℝ) : Dir → ℝ := (trig_periodic M a).lift

lemma trigDir_coe (x : ℝ) : trigDir M a (x : Dir) = trig M a x := rfl

lemma continuous_trigDir : Continuous (trigDir M a) := continuous_trig.quotient_lift _

/-! ### The body -/

/-- The support function `exp (s r)`. -/
noncomputable def expS (M : ℕ) (a : ℕ → ℝ) (s x : ℝ) : ℝ := Real.exp (s * trig M a x)

/-- The derivative of the support function. -/
noncomputable def expS1 (M : ℕ) (a : ℕ → ℝ) (s x : ℝ) : ℝ := Real.exp (s * trig M a x) * (s * trig1 M a x)

/-- The second derivative of the support function. -/
noncomputable def expS2 (M : ℕ) (a : ℕ → ℝ) (s x : ℝ) : ℝ :=
  Real.exp (s * trig M a x) * (s * trig2 M a x + (s * trig1 M a x) ^ 2)

lemma isSmoothSupp_expS (h0 : 0 ≤ s) (hs : s * trigBd M a < 1) :
    IsSmoothSupp (expS M a s) (expS1 M a s) (expS2 M a s) where
  d1 x := ((hasDerivAt_trig x).const_mul s).exp
  d2 x := ((((hasDerivAt_trig x).const_mul s).exp).mul ((hasDerivAt_trig1 x).const_mul s)).congr_deriv (by
    unfold expS2; ring)
  cont := by
    have := continuous_trig (M := M) (a := a)
    have := continuous_trig1 (M := M) (a := a)
    have := continuous_trig2 (M := M) (a := a)
    unfold expS2; fun_prop
  per x := by unfold expS; rw [trig_periodic]
  pos x := Real.exp_pos _
  curv x := by
    have h1 : -(s * trigBd M a) ≤ s * trig2 M a x := by
      have := mul_le_mul_of_nonneg_left (abs_le.1 (abs_trig2_le (M := M) (a := a) x)).1 h0
      linarith
    have e : expS M a s x + expS2 M a s x = Real.exp (s * trig M a x) * (1 + s * trig2 M a x + (s * trig1 M a x) ^ 2) := by
      unfold expS expS2; ring
    rw [e]
    exact mul_pos (Real.exp_pos _) (by nlinarith [sq_nonneg (s * trig1 M a x)])

/-- The body with the logarithmic support function `s r`. -/
noncomputable def trigBody (M : ℕ) (a : ℕ → ℝ) (s : ℝ) : Set Plane := wulff id fun θ => s * trigDir M a θ

lemma isBody_trigBody (s : ℝ) : IsBody (trigBody M a s) := isBody_wulff_id (continuous_trigDir.const_mul s)

lemma supp_trigBody (h0 : 0 ≤ s) (hs : s * trigBd M a < 1) (φ : ℝ) : supp (trigBody M a s) (φ : Dir) = expS M a s φ := by
  have H := isSmoothSupp_expS h0 hs
  have hB := isBody_trigBody (M := M) (a := a) s
  refine le_antisymm (hB.supp_le fun x hx => hx (φ : Dir)) ?_
  have hm : bdPt (expS M a s) (expS1 M a s) φ ∈ trigBody M a s := by
    intro ψ
    induction ψ using QuotientAddGroup.induction_on with
    | H ψ =>
      refine (proj_coe_eq _ _).trans_le ?_
      refine (abs_le'.2 ⟨?_, ?_⟩).trans_eq (show expS M a s ψ = _ from rfl)
      · rw [inner_bdPt]; linarith [H.gap_nonneg φ (ψ - φ)]
      · rw [H.neg_inner]; linarith [H.gap_nonneg φ (ψ + Real.pi - φ)]
  have h2 := hB.proj_le_supp hm (φ : Dir)
  rw [proj_coe_eq, inner_bdPt, sub_self] at h2
  have h3 : gap (expS M a s) (expS1 M a s) φ 0 = 0 := by simp [gap]
  rw [h3, sub_zero] at h2
  exact (le_abs_self _).trans h2

lemma logSupp_trigBody (h0 : 0 ≤ s) (hs : s * trigBd M a < 1) : logSupp (trigBody M a s) = fun θ => s * trigDir M a θ := by
  funext θ
  induction θ using QuotientAddGroup.induction_on with
  | H φ => rw [logSupp, supp_trigBody h0 hs, expS, Real.log_exp]; rfl

/-! ### The integrals over the normal angle -/

lemma integral_cos_even {k : ℤ} (hk : k ≠ 0) : ∫ x in (0 : ℝ)..Real.pi, Real.cos (2 * k * x) = 0 := by
  have h : (2 * (k : ℝ)) ≠ 0 := by exact_mod_cast mul_ne_zero two_ne_zero hk
  rw [intervalIntegral.integral_comp_mul_left _ h, integral_cos,
    show 2 * (k : ℝ) * Real.pi = k * (2 * Real.pi) by ring, show (k : ℝ) * (2 * Real.pi) = 0 + k * (2 * Real.pi) by ring,
    Real.sin_add_int_mul_two_pi]
  simp

lemma integral_sin_even (k : ℤ) : ∫ x in (0 : ℝ)..Real.pi, Real.sin (2 * k * x) = 0 := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  have h : (2 * (k : ℝ)) ≠ 0 := by exact_mod_cast mul_ne_zero two_ne_zero hk
  rw [intervalIntegral.integral_comp_mul_left _ h, integral_sin,
    show 2 * (k : ℝ) * Real.pi = 0 + k * (2 * Real.pi) by ring, Real.cos_add_int_mul_two_pi]
  simp

lemma integral_cos_freq (i : ℕ) : ∫ x in (0 : ℝ)..Real.pi, Real.cos (freq i * x) = 0 := by
  have := integral_cos_even (k := 2 * i + 1) (by omega)
  convert this using 4; unfold freq; push_cast; ring

lemma integral_sin_freq (i : ℕ) : ∫ x in (0 : ℝ)..Real.pi, Real.sin (freq i * x) = 0 := by
  have := integral_sin_even (2 * i + 1)
  convert this using 4; unfold freq; push_cast; ring

lemma integral_cos_mul_cos (i j : ℕ) :
    ∫ x in (0 : ℝ)..Real.pi, Real.cos (freq i * x) * Real.cos (freq j * x) = if i = j then Real.pi / 2 else 0 := by
  have e : ∀ x : ℝ, Real.cos (freq i * x) * Real.cos (freq j * x) =
      (Real.cos (2 * ((2 * i + 2 * j + 2 : ℤ) : ℝ) * x) + Real.cos (2 * ((2 * i - 2 * j : ℤ) : ℝ) * x)) / 2 := fun x => by
    rw [show 2 * ((2 * i + 2 * j + 2 : ℤ) : ℝ) * x = freq i * x + freq j * x by unfold freq; push_cast; ring,
      show 2 * ((2 * i - 2 * j : ℤ) : ℝ) * x = freq i * x - freq j * x by unfold freq; push_cast; ring, Real.cos_add, Real.cos_sub]
    ring
  simp only [e]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
    ((by fun_prop : Continuous _).intervalIntegrable _ _), integral_cos_even (by omega)]
  split_ifs with h
  · subst h; simp
  · rw [integral_cos_even (by omega)]; simp

lemma integral_cos_mul_sin (i j : ℕ) : ∫ x in (0 : ℝ)..Real.pi, Real.cos (freq i * x) * Real.sin (freq j * x) = 0 := by
  have e : ∀ x : ℝ, Real.cos (freq i * x) * Real.sin (freq j * x) =
      (Real.sin (2 * ((2 * i + 2 * j + 2 : ℤ) : ℝ) * x) - Real.sin (2 * ((2 * i - 2 * j : ℤ) : ℝ) * x)) / 2 := fun x => by
    rw [show 2 * ((2 * i + 2 * j + 2 : ℤ) : ℝ) * x = freq i * x + freq j * x by unfold freq; push_cast; ring,
      show 2 * ((2 * i - 2 * j : ℤ) : ℝ) * x = freq i * x - freq j * x by unfold freq; push_cast; ring, Real.sin_add, Real.sin_sub]
    ring
  simp only [e]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _)
    ((by fun_prop : Continuous _).intervalIntegrable _ _), integral_sin_even, integral_sin_even]
  simp

/-- The integral of a product of two trigonometric polynomials with constant terms. -/
lemma integral_trig_mul (c s : ℝ) (A B : ℕ → ℝ) :
    ∫ x in (0 : ℝ)..Real.pi, (c - trig M a x) * (1 + s * ∑ j ∈ Finset.range M, (A j * Real.cos (freq j * x) + B j * Real.sin (freq j * x))) =
      Real.pi * (c - s / 2 * ∑ i ∈ Finset.range M, a i * A i) := by
  set F : ℝ → ℝ := fun x => ∑ j ∈ Finset.range M, (A j * Real.cos (freq j * x) + B j * Real.sin (freq j * x)) with hF
  have cF : Continuous F := by unfold F; fun_prop
  have cr := continuous_trig (M := M) (a := a)
  have I : ∀ {f : ℝ → ℝ}, Continuous f → IntervalIntegrable f volume 0 Real.pi := fun h => h.intervalIntegrable _ _
  have e1 : ∫ x in (0 : ℝ)..Real.pi, trig M a x = 0 := by
    unfold trig
    rw [intervalIntegral.integral_finsetSum fun i _ => I (by fun_prop)]
    exact Finset.sum_eq_zero fun i _ => by rw [intervalIntegral.integral_const_mul, integral_cos_freq, mul_zero]
  have e2 : ∫ x in (0 : ℝ)..Real.pi, F x = 0 := by
    unfold F
    rw [intervalIntegral.integral_finsetSum fun i _ => I (by fun_prop)]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [intervalIntegral.integral_add (I (by fun_prop)) (I (by fun_prop)), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_cos_freq, integral_sin_freq]; ring
  have e3 : ∫ x in (0 : ℝ)..Real.pi, trig M a x * F x = Real.pi / 2 * ∑ i ∈ Finset.range M, a i * A i := by
    have e : ∀ x, trig M a x * F x = ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M,
        (a i * A j * (Real.cos (freq i * x) * Real.cos (freq j * x)) + a i * B j * (Real.cos (freq i * x) * Real.sin (freq j * x))) :=
      fun x => by
        rw [trig, hF, Finset.sum_mul_sum]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    simp only [e]
    rw [intervalIntegral.integral_finsetSum fun i _ => I (by fun_prop), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [intervalIntegral.integral_finsetSum fun i _ => I (by fun_prop), Finset.sum_eq_single_of_mem i hi]
    · rw [intervalIntegral.integral_add (I (by fun_prop)) (I (by fun_prop)), intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, integral_cos_mul_cos, integral_cos_mul_sin, ite_eq_left rfl]; ring
    · intro j _ hj
      rw [intervalIntegral.integral_add (I (by fun_prop)) (I (by fun_prop)), intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, integral_cos_mul_cos, integral_cos_mul_sin, ite_eq_right (Ne.symm hj)]; ring
  have e4 : ∀ x, (c - trig M a x) * (1 + s * F x) = c - trig M a x + (c * s * F x - s * (trig M a x * F x)) := fun x => by ring
  change ∫ x in (0 : ℝ)..Real.pi, (c - trig M a x) * (1 + s * F x) = _
  simp only [e4]
  rw [intervalIntegral.integral_add (I (by fun_prop)) (I (by fun_prop)), intervalIntegral.integral_sub (I (by fun_prop)) (I cr),
    intervalIntegral.integral_sub (I (by fun_prop)) (I (by fun_prop)), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, e1, e2, e3]
  simp; ring

end InverseConstants
