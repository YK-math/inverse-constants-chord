module

public import InverseConstants.DiskValue

@[expose] public section

/-!
# The Green function of the averaged disk form

The two directions in which an even velocity of least value has its extremes are at a right angle. We prove this from the coefficients:
`(m / C (2 m))` is a convex decreasing sequence, and the Cesàro sums of `∑ sin (m t)` are nonnegative on `[0, π]`.
-/

open Set Filter Topology MeasureTheory

namespace InverseConstants

/-! ### Nonnegative trigonometric sums -/

lemma abs_sin_nat_mul_le (n : ℕ) (t : ℝ) : |Real.sin (n * t)| ≤ n * |Real.sin t| := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, Real.sin_add, add_mul, one_mul]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans ih
    · rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)

lemma sum_sin (n : ℕ) (t : ℝ) : 2 * (1 - Real.cos t) * ∑ m ∈ Finset.range n, Real.sin ((m + 1) * t) =
    Real.sin t + Real.sin (n * t) - Real.sin ((n + 1) * t) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih, Nat.cast_succ, show ((n : ℝ) + 1 + 1) * t = (n + 1) * t + t by ring,
      show (n : ℝ) * t = (n + 1) * t - t by ring, Real.sin_add, Real.sin_sub]
    ring

lemma sum_sum_sin (n : ℕ) (t : ℝ) :
    2 * (1 - Real.cos t) * ∑ k ∈ Finset.range n, ∑ m ∈ Finset.range (k + 1), Real.sin ((m + 1) * t) =
      (n + 1) * Real.sin t - Real.sin ((n + 1) * t) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih, sum_sin]
    push_cast; ring

lemma sum_sum_sin_nonneg (n : ℕ) {t : ℝ} (ht : t ∈ Ioo 0 Real.pi) :
    0 ≤ ∑ k ∈ Finset.range n, ∑ m ∈ Finset.range (k + 1), Real.sin ((m + 1) * t) := by
  have hs := Real.sin_pos_of_mem_Ioo ht
  have hc : 0 < 2 * (1 - Real.cos t) := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl ht.2.le ht.1
    rw [Real.cos_zero] at this; linarith
  refine nonneg_of_mul_nonneg_right ?_ hc
  rw [sum_sum_sin]
  have h := abs_sin_nat_mul_le (n + 1) t
  rw [abs_of_pos hs] at h
  push_cast at h
  linarith [le_abs_self (Real.sin ((n + 1) * t))]

/-- The primitive of `- sin ((m + 1) t)` which vanishes at `π`. -/
noncomputable def cosDiff (m : ℕ) (y : ℝ) : ℝ := (Real.cos ((m + 1) * y) - Real.cos ((m + 1) * Real.pi)) / (m + 1)

lemma hasDerivAt_cosDiff (m : ℕ) (y : ℝ) : HasDerivAt (cosDiff m) (-Real.sin ((m + 1) * y)) y := by
  have h := ((((hasDerivAt_id' y).const_mul ((m : ℝ) + 1)).cos).sub_const (Real.cos ((m + 1) * Real.pi))).div_const ((m : ℝ) + 1)
  have hm : (m : ℝ) + 1 ≠ 0 := by positivity
  have e : -Real.sin ((m + 1) * y) * ((m + 1) * 1) / (m + 1) = -Real.sin ((m + 1) * y) := by field_simp
  rw [e] at h
  exact h

lemma sum_sum_cosDiff_nonneg (n : ℕ) {y : ℝ} (hy : y ∈ Icc 0 Real.pi) :
    0 ≤ ∑ k ∈ Finset.range n, ∑ m ∈ Finset.range (k + 1), cosDiff m y := by
  have hd : ∀ y, HasDerivAt (fun y => ∑ k ∈ Finset.range n, ∑ m ∈ Finset.range (k + 1), cosDiff m y)
      (∑ k ∈ Finset.range n, ∑ m ∈ Finset.range (k + 1), -Real.sin ((m + 1) * y)) y := fun y =>
    HasDerivAt.fun_sum fun k _ => HasDerivAt.fun_sum fun m _ => hasDerivAt_cosDiff m y
  have ha : AntitoneOn (fun y => ∑ k ∈ Finset.range n, ∑ m ∈ Finset.range (k + 1), cosDiff m y) (Icc 0 Real.pi) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) (fun y _ => (hd y).continuousAt.continuousWithinAt)
      (fun y _ => (hd y).differentiableAt.differentiableWithinAt) fun y hy => ?_
    rw [interior_Icc] at hy
    rw [(hd y).deriv]
    simp only [Finset.sum_neg_distrib]
    exact neg_nonpos.2 (sum_sum_sin_nonneg n hy)
  have h := ha hy (right_mem_Icc.2 Real.pi_pos.le) hy.2
  refine le_trans (le_of_eq ?_) h
  simp [cosDiff]

/-! ### Convex sequences -/

/-- Summation by parts, twice. -/
lemma abel_twice {a T : ℕ → ℝ} (hc : ∀ m, 0 ≤ a m - 2 * a (m + 1) + a (m + 2))
    (hR : ∀ n, 0 ≤ ∑ k ∈ Finset.range n, ∑ m ∈ Finset.range (k + 1), T m) (N : ℕ) :
    a (N + 1) * ∑ m ∈ Finset.range (N + 2), T m +
        (a N - a (N + 1)) * ∑ k ∈ Finset.range (N + 1), ∑ m ∈ Finset.range (k + 1), T m ≤
      ∑ m ∈ Finset.range (N + 2), a m * T m := by
  induction N with
  | zero => simp [Finset.sum_range_succ]; linarith
  | succ N ih =>
    have h := mul_nonneg (hc N) (hR (N + 1))
    rw [Finset.sum_range_succ (fun m => a m * T m) (N + 2), Finset.sum_range_succ T (N + 2),
      Finset.sum_range_succ (fun k => ∑ m ∈ Finset.range (k + 1), T m) (N + 1)]
    show a (N + 2) * _ + (a (N + 1) - a (N + 2)) * (_ + ∑ m ∈ Finset.range (N + 2), T m) ≤ _
    linarith

lemma abs_cosDiff_le (m : ℕ) (y : ℝ) : |cosDiff m y| ≤ 2 / (m + 1) := by
  have hm : (0 : ℝ) < m + 1 := by positivity
  rw [cosDiff, abs_div, abs_of_pos hm]
  gcongr
  refine (abs_sub _ _).trans ?_
  linarith [Real.abs_cos_le_one ((m + 1) * y), Real.abs_cos_le_one ((m + 1) * Real.pi)]

lemma tendsto_mean_cosDiff (y : ℝ) :
    Tendsto (fun N : ℕ => ((N + 2 : ℕ) : ℝ)⁻¹ * ∑ m ∈ Finset.range (N + 2), cosDiff m y) atTop (𝓝 0) := by
  have h0 : Tendsto (fun m : ℕ => cosDiff m y) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun m => abs_cosDiff_le m y) ?_
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
    simpa only [mul_one_div, mul_zero] using this
  exact (tendsto_add_atTop_iff_nat 2).2 h0.cesaro

lemma tsum_convex_nonneg {a : ℕ → ℝ} {y : ℝ} (hy : y ∈ Icc 0 Real.pi) (hc : ∀ m, 0 ≤ a m - 2 * a (m + 1) + a (m + 2))
    (ha : Antitone a) (h0 : ∀ m, 0 ≤ a m) (h1 : ∀ m : ℕ, a m ≤ ((m : ℝ) + 1)⁻¹) (hs : Summable fun m => a m * cosDiff m y) :
    0 ≤ ∑' m, a m * cosDiff m y := by
  have h2 := (tendsto_add_atTop_iff_nat 2).2 hs.hasSum.tendsto_sum_nat
  have h3 : Tendsto (fun N : ℕ => -|((N + 2 : ℕ) : ℝ)⁻¹ * ∑ m ∈ Finset.range (N + 2), cosDiff m y|) atTop (𝓝 0) := by
    simpa using (tendsto_mean_cosDiff y).abs.neg
  refine le_of_tendsto_of_tendsto' h3 h2 fun N => ?_
  refine le_trans ?_ (abel_twice hc (fun n => sum_sum_cosDiff_nonneg n hy) N)
  have e1 := mul_nonneg (sub_nonneg.2 (ha (Nat.le_succ N))) (sum_sum_cosDiff_nonneg (N + 1) hy)
  have e2 : |a (N + 1) * ∑ m ∈ Finset.range (N + 2), cosDiff m y| ≤
      |((N + 2 : ℕ) : ℝ)⁻¹ * ∑ m ∈ Finset.range (N + 2), cosDiff m y| := by
    rw [abs_mul, abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rw [abs_of_nonneg (h0 _), abs_of_nonneg (by positivity)]
    refine (h1 (N + 1)).trans (le_of_eq ?_)
    push_cast; ring
  have e3 := neg_abs_le (a (N + 1) * ∑ m ∈ Finset.range (N + 2), cosDiff m y)
  simp only [Nat.succ_eq_add_one] at e1
  linarith

/-! ### The coefficients of a law -/

/-- The averaged increments. -/
noncomputable def ExpLaw.incr (P : ExpLaw) (i : ℕ) : ℝ := ∫ q, diskIncr i q ∂P.law

lemma ExpLaw.incr_nonneg (P : ExpLaw) (i : ℕ) : 0 ≤ P.incr i :=
  integral_nonneg_of_ae (P.mem.mono fun _ hq => diskIncr_nonneg i hq)

lemma ExpLaw.incr_antitone (P : ExpLaw) : Antitone P.incr := by
  refine antitone_nat_of_succ_le fun i => ?_
  have hi := fun i => integrable_of_continuousOn P.mem (continuousOn_diskIncr i)
  refine integral_mono_ae (hi _) (hi _) (P.mem.mono fun q hq => ?_)
  have h0 := diskIncr_nonneg i hq
  have h1 := hq.1
  have h2 := hq.2
  have hi0 : (0 : ℝ) ≤ i := i.cast_nonneg
  have h3 : ((3 - q) / 2 + i) / ((1 + q) / 2 + i) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
  have e : diskIncr (i + 1) q = diskIncr i q * (((3 - q) / 2 + i) / ((1 + q) / 2 + i)) := by
    rw [diskIncr, diskIncr, Finset.prod_range_succ]; ring
  rw [e]
  exact mul_le_of_le_one_right h0 h3

lemma ExpLaw.incr_one_le (P : ExpLaw) : P.incr 1 ≤ 1 / 2 := by
  have hi := integrable_of_continuousOn P.mem (continuousOn_diskIncr 1)
  have h := integral_mono_ae hi (integrable_const (1 / 2 : ℝ)) (P.mem.mono fun q hq => ?_)
  · rw [integral_const, probReal_univ, one_smul] at h
    exact h
  · have h1 := hq.1
    have h2 := hq.2
    simp only [diskIncr, Finset.prod_range_one, Nat.cast_zero, add_zero]
    rw [mul_div_assoc', div_le_iff₀ (by linarith)]
    nlinarith [sq_nonneg (q - 7 / 4)]

/-- The averaged coefficient of the frequency `2 (m + 1)`. -/
noncomputable def ExpLaw.evenC (P : ExpLaw) (m : ℕ) : ℝ := P.diskC (2 * (m + 1))

lemma ExpLaw.evenC_eq (P : ExpLaw) (m : ℕ) :
    P.evenC m = 4 * ((m : ℝ) + 1) ^ 2 - 2 + ∑ i ∈ Finset.Ico 1 (2 * (m + 1)), P.incr i := by
  rw [evenC, P.diskC_eq]; push_cast; simp only [incr]; ring

lemma ExpLaw.evenC_succ (P : ExpLaw) (m : ℕ) :
    P.evenC (m + 1) = P.evenC m + 8 * ((m : ℝ) + 1) + 4 + (P.incr (2 * m + 2) + P.incr (2 * m + 3)) := by
  rw [P.evenC_eq, P.evenC_eq, show 2 * (m + 1 + 1) = 2 * (m + 1) + 1 + 1 by ring, Finset.sum_Ico_succ_top (by omega),
    Finset.sum_Ico_succ_top (by omega), show 2 * (m + 1) = 2 * m + 2 by ring]
  push_cast; ring

lemma ExpLaw.evenC_le (P : ExpLaw) (m : ℕ) : P.evenC m ≤ 4 * ((m : ℝ) + 1) ^ 2 - 2 + (m + 1 / 2) := by
  have h : ∑ i ∈ Finset.Ico 1 (2 * (m + 1)), P.incr i ≤ (Finset.Ico 1 (2 * (m + 1))).card • (1 / 2 : ℝ) :=
    Finset.sum_le_card_nsmul _ _ _ fun i hi => (P.incr_antitone (Finset.mem_Ico.1 hi).1).trans P.incr_one_le
  rw [Nat.card_Ico, nsmul_eq_mul, show 2 * (m + 1) - 1 = 2 * m + 1 by omega] at h
  push_cast at h
  rw [P.evenC_eq]; linarith

lemma ExpLaw.evenC_ge (P : ExpLaw) (m : ℕ) : 4 * ((m : ℝ) + 1) ^ 2 - 2 ≤ P.evenC m := by
  rw [P.evenC_eq]
  linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.Ico 1 (2 * (m + 1))) => P.incr_nonneg i]

lemma ExpLaw.sq_le_evenC (P : ExpLaw) (m : ℕ) : ((m : ℝ) + 1) ^ 2 ≤ P.evenC m := by
  have := P.evenC_ge m
  have : (0 : ℝ) ≤ m := m.cast_nonneg
  nlinarith

lemma ExpLaw.evenC_pos (P : ExpLaw) (m : ℕ) : 0 < P.evenC m := lt_of_lt_of_le (by positivity) (P.sq_le_evenC m)

lemma ExpLaw.beta_le (P : ExpLaw) (i : ℕ) (hi : 1 ≤ i) : P.incr i ≤ 1 / 2 := (P.incr_antitone hi).trans P.incr_one_le

/-- The sequence `m / C (2 m)`. -/
noncomputable def ExpLaw.ratio (P : ExpLaw) (m : ℕ) : ℝ := ((m : ℝ) + 1) / P.evenC m

lemma ExpLaw.ratio_antitone (P : ExpLaw) : Antitone P.ratio := by
  refine antitone_nat_of_succ_le fun m => ?_
  have h0 := P.evenC_pos m
  have h1 := P.evenC_le m
  have h2 := P.incr_nonneg (2 * m + 2)
  have h3 := P.incr_nonneg (2 * m + 3)
  have hm : (0 : ℝ) ≤ m := m.cast_nonneg
  rw [ratio, ratio, div_le_div_iff₀ (P.evenC_pos _) h0, P.evenC_succ]
  push_cast
  nlinarith [mul_nonneg hm h2, mul_nonneg hm h3]

lemma ExpLaw.ratio_convex (P : ExpLaw) (m : ℕ) : 0 ≤ P.ratio m - 2 * P.ratio (m + 1) + P.ratio (m + 2) := by
  have a0 := P.evenC_pos m
  have a1 := P.evenC_pos (m + 1)
  have a2 := P.evenC_pos (m + 2)
  have hA := P.evenC_le m
  have e1 := P.evenC_succ m
  have e2 := P.evenC_succ (m + 1)
  rw [show m + 1 + 1 = m + 2 by ring] at e2
  push_cast at e2
  set β := P.incr (2 * m + 2) + P.incr (2 * m + 3) with hβ
  set β' := P.incr (2 * (m + 1) + 2) + P.incr (2 * (m + 1) + 3) with hβ'
  have b0 : 0 ≤ β' := add_nonneg (P.incr_nonneg _) (P.incr_nonneg _)
  have b1 : β' ≤ β := add_le_add (P.incr_antitone (by omega)) (P.incr_antitone (by omega))
  have b2 : β ≤ 1 := by linarith [P.beta_le (2 * m + 2) (by omega), P.beta_le (2 * m + 3) (by omega)]
  have hn : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [m.cast_nonneg (α := ℝ)]
  have e : P.ratio m - 2 * P.ratio (m + 1) + P.ratio (m + 2) =
      (P.evenC (m + 1) * ((m + 1) * P.evenC (m + 2) + (m + 3) * P.evenC m) - 2 * (m + 2) * P.evenC m * P.evenC (m + 2)) /
        (P.evenC m * P.evenC (m + 1) * P.evenC (m + 2)) := by
    rw [ratio, ratio, ratio]
    push_cast
    field_simp
    ring
  rw [e]
  refine div_nonneg ?_ (by positivity)
  set n : ℝ := (m : ℝ) + 1 with hn'
  set A := P.evenC m
  set p := 8 * n + 4 + β with hp
  set r := 8 * n + 12 + β' with hr
  have f1 : P.evenC (m + 1) = A + p := by rw [e1]; ring
  have f2 : P.evenC (m + 2) = A + p + r := by rw [e2, f1, hr]; ring
  have f3 : (m : ℝ) + 3 = n + 2 := by rw [hn']; ring
  have f4 : (m : ℝ) + 2 = n + 1 := by rw [hn']; ring
  rw [f1, f2, f3, f4, show (A + p) * (n * (A + p + r) + (n + 2) * A) - 2 * (n + 1) * A * (A + p + r) =
    A * (n * p - (n + 2) * r) + n * p * (p + r) by ring]
  have g1 : -(24 * n + 26) ≤ n * p - (n + 2) * r := by rw [hp, hr]; nlinarith
  have g2 : (8 * n + 4) * (16 * n + 16) ≤ p * (p + r) := by
    refine mul_le_mul ?_ ?_ (by positivity) ?_ <;> rw [hp] <;> linarith
  have g3 : n * ((8 * n + 4) * (16 * n + 16)) ≤ n * (p * (p + r)) := mul_le_mul_of_nonneg_left g2 (by linarith)
  have g4 : A * (24 * n + 26) ≤ (4 * n ^ 2 + n - 5 / 2) * (24 * n + 26) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have g5 := mul_le_mul_of_nonneg_left g1 a0.le
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ n) (sq_nonneg n), sq_nonneg n]

lemma ExpLaw.summable_evenC (P : ExpLaw) : Summable fun m => (P.evenC m)⁻¹ :=
  Summable.of_nonneg_of_le (fun m => (inv_pos.2 (P.evenC_pos m)).le) (fun m => inv_anti₀ (by positivity) (P.sq_le_evenC m))
    summable_sq_inv

lemma ExpLaw.summable_evenC_mul (P : ExpLaw) {f : ℕ → ℝ} {B : ℝ} (hf : ∀ m, |f m| ≤ B) : Summable fun m => f m / P.evenC m := by
  refine Summable.of_norm_bounded (P.summable_evenC.mul_left B) fun m => ?_
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (P.evenC_pos m), div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (hf m) (inv_pos.2 (P.evenC_pos m)).le

/-- A series whose terms of odd index vanish. -/
lemma tsum_eq_tsum_even {f : ℕ → ℝ} (h : ∀ k, f (2 * k + 1) = 0) : ∑' m, f m = ∑' k, f (2 * k) := by
  refine ((mul_right_injective₀ (two_ne_zero (α := ℕ))).tsum_eq fun m hm => ?_).symm
  rcases Nat.even_or_odd' m with ⟨k, hk | hk⟩
  · exact ⟨k, hk.symm⟩
  · exact absurd (hk ▸ h k) hm

lemma cos_succ_mul_pi (m : ℕ) : Real.cos ((m + 1) * Real.pi) = (-1) ^ (m + 1) := by
  have h := Real.cos_nat_mul_pi (m + 1)
  push_cast at h
  exact h

lemma ExpLaw.green_right_angle (P : ExpLaw) :
    ∑' m : ℕ, (1 - Real.cos ((m + 1) * Real.pi)) / P.evenC m = 2 * ∑' m, (P.diskC (4 * m + 2))⁻¹ := by
  rw [tsum_eq_tsum_even, ← tsum_mul_left]
  · refine tsum_congr fun k => ?_
    rw [cos_succ_mul_pi, pow_succ, pow_mul, evenC, show 2 * (2 * k + 1) = 4 * k + 2 by ring, neg_one_sq, one_pow, div_eq_mul_inv]
    ring
  · intro k
    rw [cos_succ_mul_pi, show 2 * k + 1 + 1 = 2 * (k + 1) by ring, pow_mul, neg_one_sq, one_pow, sub_self, zero_div]

/-- Every multiple angle is a multiple of an angle in `[0, π]`. -/
lemma exists_angle (τ : ℝ) : ∃ y ∈ Icc 0 Real.pi, ∀ m : ℕ, Real.cos ((2 * (m + 1) : ℕ) * τ) = Real.cos ((m + 1) * y) := by
  refine ⟨Real.arccos (Real.cos (2 * τ)), ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩, fun m => ?_⟩
  have e : ∀ x : ℝ, Real.cos ((m + 1) * x) = (Polynomial.Chebyshev.T ℝ (m + 1 : ℕ)).eval (Real.cos x) := fun x => by
    have h := Polynomial.Chebyshev.T_real_cos x (m + 1 : ℕ)
    push_cast at h ⊢
    exact h.symm
  rw [e, Real.cos_arccos (Real.neg_one_le_cos _) (Real.cos_le_one _), ← e]
  congr 1; push_cast; ring

/-- **The Green function is largest at the right angle.** -/
theorem ExpLaw.green_le (P : ExpLaw) (τ : ℝ) :
    ∑' m, (1 - Real.cos ((2 * (m + 1) : ℕ) * τ)) / P.evenC m ≤ 2 * ∑' m, (P.diskC (4 * m + 2))⁻¹ := by
  rw [← P.green_right_angle]
  obtain ⟨y, hyI, hcos⟩ := exists_angle τ
  have term : ∀ m : ℕ, P.ratio m * cosDiff m y =
      (1 - Real.cos ((m + 1) * Real.pi)) / P.evenC m - (1 - Real.cos ((2 * (m + 1) : ℕ) * τ)) / P.evenC m := fun m => by
    have := (P.evenC_pos m).ne'
    have : (m : ℝ) + 1 ≠ 0 := by positivity
    rw [hcos, ratio, cosDiff]
    field_simp
    ring
  have hb : ∀ x : ℝ, |1 - Real.cos x| ≤ 2 := fun x => by
    rw [abs_of_nonneg (by linarith [Real.cos_le_one x])]; linarith [Real.neg_one_le_cos x]
  have s1 := P.summable_evenC_mul (f := fun m : ℕ => 1 - Real.cos ((m + 1) * Real.pi)) fun m => hb _
  have s2 := P.summable_evenC_mul (f := fun m : ℕ => 1 - Real.cos ((2 * (m + 1) : ℕ) * τ)) fun m => hb _
  have h := tsum_convex_nonneg hyI P.ratio_convex P.ratio_antitone (fun m => div_nonneg (by positivity) (P.evenC_pos m).le)
    (fun m => by
      rw [ratio, div_le_iff₀ (P.evenC_pos m), ← div_eq_inv_mul, le_div_iff₀ (by positivity), ← sq]
      exact P.sq_le_evenC m)
    ((s1.sub s2).congr fun m => (term m).symm)
  rw [tsum_congr term, s1.tsum_sub s2] at h
  linarith

end InverseConstants
