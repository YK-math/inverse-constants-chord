module

public import InverseConstants.NearDiskUpper

@[expose] public section

/-!
# The limit of the best constant close to the disk

The best constant is at most the value of the averaged disk form, for every ratio below one. With the lower bound close to the disk
this gives the limit, and the strict concavity of the disk value separates the best constant of a law from the average of the best
constants of its exponents.
-/

open Set Filter Topology MeasureTheory

namespace InverseConstants

variable {M : ℕ} {a : ℕ → ℝ} {s κ : ℝ}

lemma trigDir_neg (θ : Dir) : trigDir M (fun i => -a i) θ = -trigDir M a θ := by
  induction θ using QuotientAddGroup.induction_on with
  | H x => change trig M _ x = -trig M a x; simp [trig]

lemma trigBd_neg : trigBd M (fun i => -a i) = trigBd M a := by simp [trigBd]

lemma trigForm_neg (q : ℝ) : trigForm M (fun i => -a i) q = trigForm M a q := by simp [trigForm]

lemma trigBody_zero (a b : ℕ → ℝ) : trigBody M a 0 = trigBody M b 0 := by simp [trigBody]

lemma integrable_diskValue (P : ExpLaw) : Integrable (fun q => diskValue (ExpLaw.single (expProj q))) P.law :=
  ((integrable_of_continuousOn P.mem continuousOn_harm).div_const 2).congr (P.mem.mono fun _ hq => (harm_single hq).symm)

/-- The averaged form. -/
noncomputable def trigFormLaw (P : ExpLaw) (M : ℕ) (a : ℕ → ℝ) : ℝ := ∑ i ∈ Finset.range M, a i ^ 2 / 2 * P.diskC (4 * i + 2)

lemma integral_trigForm (P : ExpLaw) : Integrable (trigForm M a) P.law ∧ ∫ q, trigForm M a q ∂P.law = trigFormLaw P M a := by
  have hi : ∀ i ∈ Finset.range M, Integrable (fun q => a i ^ 2 / 2 * diskCoeff (4 * i + 2) q) P.law :=
    fun i _ => (integrable_diskCoeff P _).const_mul _
  refine ⟨integrable_finsetSum _ hi, ?_⟩
  simp only [trigForm]
  rw [integral_finsetSum _ hi]
  exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _

/-- The midpoint deficit of the test bodies. -/
theorem deficit_trig_le (P : ExpLaw) (M : ℕ) (a : ℕ → ℝ) : ∃ δ > 0, ∃ D ≥ 0, ∀ s ∈ Ioc 0 δ, s * trigBd M a ≤ 1 / 20 ∧
    deficit (logChord P.law) (trigBody M (fun i => -a i) s) (trigBody M a s) ≤ trigFormLaw P M a * s ^ 2 / 2 + D * s ^ 3 := by
  obtain ⟨δ1, h1, hB1, D1, hD1, H1⟩ := trigVal_ge M a
  obtain ⟨δ2, h2, -, D2, hD2, H2⟩ := trigVal_ge M fun i => -a i
  have hB := trigBd_pos M a
  refine ⟨min δ1 δ2, lt_min h1 h2, D1 + D2, by positivity, fun s hs => ?_⟩
  have hs1 := hs.2.trans (min_le_left _ _)
  have hs2 := hs.2.trans (min_le_right _ _)
  have hsB : s * trigBd M a ≤ 1 / 20 := (mul_le_mul_of_nonneg_right hs1 (by linarith)).trans hB1
  refine ⟨hsB, ?_⟩
  have b1 := isBody_trigBody (M := M) (a := a) s
  have b2 := isBody_trigBody (M := M) (a := fun i => -a i) s
  have key : ∀ q : Icc (1 : ℝ) 3, deficit (logChord (ExpLaw.single q).law) (trigBody M (fun i => -a i) s) (trigBody M a s) ≤
      trigForm M a q * s ^ 2 / 2 + (D1 + D2) * s ^ 3 := fun q => by
    have e : wulff id (interp (logSupp (trigBody M (fun i => -a i) s)) (logSupp (trigBody M a s)) (1 / 2)) = trigBody M a 0 := by
      rw [logSupp_trigBody hs.1.le (by rw [trigBd_neg]; linarith), logSupp_trigBody hs.1.le (by linarith), trigBody]
      congr 1; funext θ
      rw [interp, trigDir_neg]; ring
    have k1 := H1 q s ⟨hs.1.le, hs1⟩
    have k2 := H2 q s ⟨hs.1.le, hs2⟩
    rw [trigForm_neg] at k2
    simp only [trigVal] at k1 k2
    rw [trigBody_zero _ a] at k2
    rw [deficit, e]
    have : 0 ≤ (D1 + D2) * s ^ 3 := by have := hs.1; positivity
    linarith
  rw [deficit_logChord P b2 b1]
  obtain ⟨i1, e1⟩ := integral_trigForm (M := M) (a := a) P
  calc _ ≤ ∫ q, (trigForm M a q * s ^ 2 / 2 + (D1 + D2) * s ^ 3) ∂P.law := by
        refine integral_mono_ae (integrable_deficit P b2 b1) (((i1.mul_const _).div_const _).add (integrable_const _)) (P.mem.mono fun q hq => ?_)
        have := key (expProj q)
        rwa [expProj_eq hq] at this
    _ = _ := by
        rw [integral_add ((i1.mul_const _).div_const _) (integrable_const _), integral_div, integral_mul_const, e1, integral_const,
          probReal_univ, one_smul]

lemma logDist_trig (ha : ∀ i, 0 ≤ a i) (h0 : 0 ≤ s) (hs : s * trigBd M a < 1) :
    logDist (trigBody M (fun i => -a i) s) (trigBody M a s) = 2 * s * ∑ i ∈ Finset.range M, a i := by
  have hle : ∀ θ, |trigDir M a θ| ≤ ∑ i ∈ Finset.range M, a i := fun θ => by
    induction θ using QuotientAddGroup.induction_on with
    | H x =>
      change |∑ i ∈ Finset.range M, a i * Real.cos (freq i * x)| ≤ _
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [abs_mul, abs_of_nonneg (ha i)]
      exact mul_le_of_le_one_right (ha i) (Real.abs_cos_le_one _)
  have e1 : trigDir M a ((0 : ℝ) : Dir) = ∑ i ∈ Finset.range M, a i := by
    rw [trigDir_coe]; simp [trig]
  have e2 : trigDir M a ((Real.pi / 2 : ℝ) : Dir) = -∑ i ∈ Finset.range M, a i := by
    rw [trigDir_coe, trig, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show freq i * (Real.pi / 2) = Real.pi + (i : ℝ) * (2 * Real.pi) by unfold freq; ring, Real.cos_add_nat_mul_two_pi, Real.cos_pi]
    ring
  rw [logDist, logSupp_trigBody h0 hs, logSupp_trigBody h0 (by rwa [trigBd_neg]),
    halfOsc_eq_of (i := ((0 : ℝ) : Dir)) (j := ((Real.pi / 2 : ℝ) : Dir))]
  · simp only [trigDir_neg, e1, e2]; ring
  · intro θ
    simp only [trigDir_neg, e1]
    have := mul_le_mul_of_nonneg_left (abs_le.1 (hle θ)).2 h0
    linarith
  · intro θ
    simp only [trigDir_neg, e2]
    have := mul_le_mul_of_nonneg_left (abs_le.1 (hle θ)).1 h0
    linarith

lemma round_trig (h0 : 0 ≤ s) (hs : s * trigBd M a < 1) (hκ : 0 ≤ κ)
    (h : κ * Real.exp (s * trigBd M a) ≤ Real.exp (-(s * trigBd M a))) : Round κ (trigBody M a s) := by
  intro θ φ
  induction θ using QuotientAddGroup.induction_on with
  | H x =>
    induction φ using QuotientAddGroup.induction_on with
    | H y =>
      have h1 := abs_le.1 (abs_trig_le (M := M) (a := a) x)
      have h2 := abs_le.1 (abs_trig_le (M := M) (a := a) y)
      change κ * supp (trigBody M a s) (x : Dir) ≤ supp (trigBody M a s) (y : Dir)
      rw [supp_trigBody h0 hs, supp_trigBody h0 hs, expS, expS]
      refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h1.2 h0)) hκ).trans (h.trans (Real.exp_le_exp.2 ?_))
      have := mul_le_mul_of_nonneg_left h2.1 h0
      linarith

section BrunnMinkowski

variable (hBM : ∀ q ∈ Icc (1 : ℝ) 3, LogBrunnMinkowski q)
include hBM

/-- The best constant is bounded by the Rayleigh quotients of the averaged disk form. -/
lemma bestConst_mul_sq_le (P : ExpLaw) (hκ : 0 ≤ κ) (hκ1 : κ < 1) (ha : ∀ i, 0 ≤ a i) (hS : 0 < ∑ i ∈ Finset.range M, a i) :
    bestConst P κ * (∑ i ∈ Finset.range M, a i) ^ 2 ≤ trigFormLaw P M a := by
  obtain ⟨δ, hδ, D, hD, H⟩ := deficit_trig_le P M a
  set S := ∑ i ∈ Finset.range M, a i with hSdef
  have t1 : Tendsto (fun s : ℝ => trigFormLaw P M a + 2 * D * s) (𝓝[>] 0) (𝓝 (trigFormLaw P M a)) := by
    have : Tendsto (fun s : ℝ => trigFormLaw P M a + 2 * D * s) (𝓝 0) (𝓝 (trigFormLaw P M a + 2 * D * 0)) :=
      (by fun_prop : Continuous fun s : ℝ => trigFormLaw P M a + 2 * D * s).tendsto 0
    rw [mul_zero, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have t2 : ∀ᶠ s : ℝ in 𝓝[>] 0, κ * Real.exp (s * trigBd M a) < Real.exp (-(s * trigBd M a)) := by
    refine nhdsWithin_le_nhds (ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) ?_)
    simpa using hκ1
  refine ge_of_tendsto t1 ?_
  filter_upwards [t2, Ioc_mem_nhdsGT hδ] with s h1 hs
  obtain ⟨hB, hd⟩ := H s hs
  have h0 := hs.1
  have hd1 := logDist_trig ha h0.le (by linarith : s * trigBd M a < 1)
  have hA : Admissible κ (trigBody M (fun i => -a i) s) (trigBody M a s) :=
    ⟨isBody_trigBody s, isBody_trigBody s, round_trig h0.le (by rw [trigBd_neg]; linarith) hκ (by rw [trigBd_neg]; exact h1.le),
      round_trig h0.le (by linarith) hκ h1.le, by rw [hd1]; positivity⟩
  have h2 := bestConst_mul_le hBM P hκ hκ1 hA
  rw [hd1] at h2
  have h3 : (4 * s ^ 2) * (bestConst P κ * S ^ 2) ≤ (4 * s ^ 2) * (trigFormLaw P M a + 2 * D * s) := by
    have := h2.trans (mul_le_mul_of_nonneg_left hd (by norm_num : (0 : ℝ) ≤ 8))
    linarith
  exact le_of_mul_le_mul_left h3 (by positivity)

/-- **The upper bound.** The best constant is at most the value of the averaged disk form. -/
theorem bestConst_le_diskValue (P : ExpLaw) (hκ : 0 ≤ κ) (hκ1 : κ < 1) : bestConst P κ ≤ diskValue P := by
  have hP := P.isDiskSeq
  have hpos : ∀ i, 0 < (P.diskC (4 * i + 2))⁻¹ := fun i => inv_pos.2 (hP.pos i)
  have t : Tendsto (fun M => (2 * ∑ i ∈ Finset.range M, (P.diskC (4 * i + 2))⁻¹)⁻¹) atTop (𝓝 (diskValue P)) := by
    have := (hP.summable.hasSum.tendsto_sum_nat.const_mul 2).inv₀ (mul_pos two_pos hP.sum_pos).ne'
    exact this
  refine ge_of_tendsto t ?_
  filter_upwards [eventually_ge_atTop 1] with M hM
  have hS : 0 < ∑ i ∈ Finset.range M, (P.diskC (4 * i + 2))⁻¹ :=
    Finset.sum_pos (fun i _ => hpos i) (Finset.nonempty_range_iff.2 (by omega))
  have h := bestConst_mul_sq_le (M := M) (a := fun i => (P.diskC (4 * i + 2))⁻¹) hBM P hκ hκ1 (fun i => (hpos i).le) hS
  have e : trigFormLaw P M (fun i => (P.diskC (4 * i + 2))⁻¹) = (∑ i ∈ Finset.range M, (P.diskC (4 * i + 2))⁻¹) / 2 := by
    rw [trigFormLaw, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : P.diskC (4 * i + 2) ≠ 0 := (hP.pos i).ne'
    field_simp
  rw [e] at h
  set S := ∑ i ∈ Finset.range M, (P.diskC (4 * i + 2))⁻¹
  rw [← one_div, le_div_iff₀ (by positivity)]
  have : S * (bestConst P κ * (2 * S)) ≤ S * 1 := by linarith
  exact le_of_mul_le_mul_left this hS

/-- **The limit close to the disk.** -/
theorem tendsto_bestConst (P : ExpLaw) : Tendsto (bestConst P) (𝓝[<] 1) (𝓝 (diskValue P)) := by
  refine tendsto_order.2 ⟨fun m hm => eventually_bestConst_ge hBM P hm, fun m hm => ?_⟩
  filter_upwards [Ico_mem_nhdsLT (zero_lt_one' ℝ)] with κ hκ
  exact (bestConst_le_diskValue hBM P hκ.1 hκ.2).trans_lt hm

/-- **The strict gap close to the disk.** For a law which does not agree with a single exponent between the end points, the best constant
is larger than the average of the best constants of the exponents, by an amount which does not vanish close to the disk. -/
theorem eventually_gap (P : ExpLaw) (h : ∀ q : Icc (1 : ℝ) 3, P.law.restrict (Ioo 1 3) ≠ (ExpLaw.single q).law.restrict (Ioo 1 3)) :
    ∃ g > 0, ∀ᶠ κ in 𝓝[<] (1 : ℝ), ∫ q, bestConst (ExpLaw.single (expProj q)) κ ∂P.law + g ≤ bestConst P κ := by
  have hg := diskValue_gap_strict P h
  set A := ∫ q, diskValue (ExpLaw.single (expProj q)) ∂P.law with hA
  refine ⟨(diskValue P - A) / 2, by linarith, ?_⟩
  filter_upwards [eventually_bestConst_ge hBM P (show (diskValue P + A) / 2 < diskValue P by linarith), Ico_mem_nhdsLT (zero_lt_one' ℝ)] with κ h1 hκ
  have h2 : ∫ q, bestConst (ExpLaw.single (expProj q)) κ ∂P.law ≤ A :=
    integral_mono (integrable_bestConst hBM P hκ.1 hκ.2) (integrable_diskValue P) fun q => bestConst_le_diskValue hBM _ hκ.1 hκ.2
  linarith

end BrunnMinkowski

end InverseConstants
