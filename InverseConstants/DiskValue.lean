module

public import InverseConstants.LawSeparation

@[expose] public section

/-!
# The value of the disk form is strictly concave in the law of the exponent

`diskValue P` is `(2 ∑ 1 / C)⁻¹`, where `C` runs over the coefficients of the frequencies `2, 6, 10, …`. It is the least value of the
averaged disk form on the velocities of half oscillation one between two directions at a right angle. We show that it is strictly
concave in the law, up to the way in which the mass of the end points is divided, and that it is larger than the average of the values
of the single exponents, except for laws which are identified with a single exponent.

That `diskValue P` is the limit of `bestConst P κ` for `κ → 1` is not proved here.
-/

open Set Filter Topology MeasureTheory

namespace InverseConstants

/-! ### Sequences of coefficients -/

/-- The bounds satisfied by the coefficients of the frequencies `4 m + 2`. -/
def IsDiskSeq (A : ℕ → ℝ) : Prop :=
  ∀ m : ℕ, (4 * m + 2 : ℝ) ^ 2 - 2 ≤ A m ∧ A m ≤ (4 * m + 2 : ℝ) ^ 2 + 2 * (4 * m + 2)

/-- The harmonic sum `(∑ 1 / A)⁻¹`. -/
noncomputable def harm (A : ℕ → ℝ) : ℝ := (∑' m, (A m)⁻¹)⁻¹

lemma summable_sq_inv : Summable fun m : ℕ => (((m : ℝ) + 1) ^ 2)⁻¹ := by
  have := (summable_nat_add_iff 1).2 (Real.summable_nat_pow_inv.2 (by norm_num : 1 < 2))
  simpa using this

variable {A B W a : ℕ → ℝ} {t : ℝ}

namespace IsDiskSeq

lemma le (h : IsDiskSeq A) (m : ℕ) : ((m : ℝ) + 1) ^ 2 ≤ A m := by
  have := (h m).1
  have : (0 : ℝ) ≤ m := m.cast_nonneg
  nlinarith

lemma ge (h : IsDiskSeq A) (m : ℕ) : A m ≤ 24 * ((m : ℝ) + 1) ^ 2 := by
  have := (h m).2
  have : (0 : ℝ) ≤ m := m.cast_nonneg
  nlinarith

lemma pos (h : IsDiskSeq A) (m : ℕ) : 0 < A m := lt_of_lt_of_le (by positivity) (h.le m)

lemma inv_le (h : IsDiskSeq A) (m : ℕ) : (A m)⁻¹ ≤ (((m : ℝ) + 1) ^ 2)⁻¹ := inv_anti₀ (by positivity) (h.le m)

lemma summable (h : IsDiskSeq A) : Summable fun m => (A m)⁻¹ :=
  Summable.of_nonneg_of_le (fun m => (inv_pos.2 (h.pos m)).le) h.inv_le summable_sq_inv

lemma sum_pos (h : IsDiskSeq A) : 0 < ∑' m, (A m)⁻¹ :=
  h.summable.tsum_pos (fun m => (inv_pos.2 (h.pos m)).le) 0 (inv_pos.2 (h.pos 0))

lemma harm_pos (h : IsDiskSeq A) : 0 < harm A := inv_pos.2 h.sum_pos

lemma hasSum_min (h : IsDiskSeq A) : HasSum (fun m => harm A / A m) 1 := by
  have := h.summable.hasSum.mul_left (harm A)
  rwa [harm, inv_mul_cancel₀ h.sum_pos.ne'] at this

lemma hasSum_energy_min (h : IsDiskSeq A) : HasSum (fun m => A m * (harm A / A m) ^ 2) (harm A) := by
  have := h.hasSum_min.mul_left (harm A)
  rw [mul_one] at this
  convert this using 1
  funext m
  have := (h.pos m).ne'
  field_simp

/-- The identity which shows that `harm A` is the least energy. -/
lemma hasSum_defect (h : IsDiskSeq A) (ha : HasSum a 1) {E : ℝ} (hE : HasSum (fun m => A m * a m ^ 2) E) :
    HasSum (fun m => A m * (a m - harm A / A m) ^ 2) (E - harm A) := by
  have := (hE.sub (ha.mul_left (2 * harm A))).add h.hasSum_energy_min
  rw [show E - 2 * harm A * 1 + harm A = E - harm A by ring] at this
  convert this using 1
  funext m
  have := (h.pos m).ne'
  field_simp
  ring

lemma harm_le (h : IsDiskSeq A) (ha : HasSum a 1) {E : ℝ} (hE : HasSum (fun m => A m * a m ^ 2) E) : harm A ≤ E :=
  sub_nonneg.1 ((h.hasSum_defect ha hE).nonneg fun m => mul_nonneg (h.pos m).le (sq_nonneg _))

lemma eq_of_harm_eq (h : IsDiskSeq A) (ha : HasSum a 1) (hE : HasSum (fun m => A m * a m ^ 2) (harm A)) (m : ℕ) :
    a m = harm A / A m := by
  have h1 := h.hasSum_defect ha hE
  rw [sub_self] at h1
  have h2 := (hasSum_zero_iff_of_nonneg fun m => mul_nonneg (h.pos m).le (sq_nonneg _)).1 h1
  have h3 := congrFun h2 m
  simp only [Pi.zero_apply, mul_eq_zero, (h.pos m).ne', false_or, pow_eq_zero_iff, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true] at h3
  exact sub_eq_zero.1 h3

/-- Proportional sequences of coefficients are equal. -/
lemma eq_of_proportional (h : IsDiskSeq A) (hW : IsDiskSeq W) {k : ℝ} (hk : ∀ m, A m = k * W m) : A = W := by
  have k0 : 0 < k := by
    have h1 := h.pos 0
    rw [hk 0] at h1
    exact pos_of_mul_pos_left h1 (hW.pos 0).le
  have key : ∀ m : ℕ, |k - 1| * (4 * m + 2) ≤ 2 * (k + 1) := by
    intro m
    have hm : (0 : ℝ) ≤ m := m.cast_nonneg
    obtain ⟨a1, a2⟩ := h m
    obtain ⟨b1, b2⟩ := hW m
    rw [hk m] at a1 a2
    have c1 := mul_le_mul_of_nonneg_left b1 k0.le
    have c2 := mul_le_mul_of_nonneg_left b2 k0.le
    set j : ℝ := 4 * m + 2
    have hj : 2 ≤ j := by simp only [j]; linarith
    refine le_of_mul_le_mul_right ?_ (by linarith : 0 < j)
    rcases abs_cases (k - 1) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> nlinarith
  have k1 : k = 1 := by
    by_contra hne
    have hp : 0 < |k - 1| := abs_pos.2 (sub_ne_zero.2 hne)
    obtain ⟨m, hm⟩ := exists_nat_gt (2 * (k + 1) / |k - 1|)
    rw [div_lt_iff₀ hp] at hm
    have : (0 : ℝ) ≤ m := m.cast_nonneg
    nlinarith [key m]
  funext m; rw [hk m, k1, one_mul]

lemma eq_of_energy (h : IsDiskSeq A) (hW : IsDiskSeq W) (hE : HasSum (fun m => A m * (harm W / W m) ^ 2) (harm A)) : A = W := by
  refine h.eq_of_proportional hW (k := harm A / harm W) fun m => ?_
  have h1 := h.eq_of_harm_eq hW.hasSum_min hE m
  have := (h.pos m).ne'
  have := (hW.pos m).ne'
  have := hW.harm_pos.ne'
  field_simp at h1 ⊢
  linarith

lemma summable_energy (h : IsDiskSeq A) (hW : IsDiskSeq W) : Summable fun m => A m * (harm W / W m) ^ 2 := by
  refine Summable.of_nonneg_of_le (fun m => mul_nonneg (h.pos m).le (sq_nonneg _)) (fun m => energy_term_le h hW m)
    (summable_sq_inv.mul_left (24 * harm W ^ 2))
where
  energy_term_le (h : IsDiskSeq A) (hW : IsDiskSeq W) (m : ℕ) :
      A m * (harm W / W m) ^ 2 ≤ 24 * harm W ^ 2 * (((m : ℝ) + 1) ^ 2)⁻¹ := by
    have h1 := h.ge m
    have h2 := hW.inv_le m
    have h3 := (inv_pos.2 (hW.pos m)).le
    have h4 : (W m)⁻¹ ^ 2 ≤ (((m : ℝ) + 1) ^ 2)⁻¹ ^ 2 := pow_le_pow_left₀ h3 h2 2
    calc A m * (harm W / W m) ^ 2 = harm W ^ 2 * (A m * (W m)⁻¹ ^ 2) := by rw [div_eq_mul_inv]; ring
      _ ≤ harm W ^ 2 * ((24 * ((m : ℝ) + 1) ^ 2) * (((m : ℝ) + 1) ^ 2)⁻¹ ^ 2) := by gcongr
      _ = _ := by field_simp

/-- Strict concavity of the harmonic sum on the sequences of coefficients. -/
lemma harm_strict (hA : IsDiskSeq A) (hB : IsDiskSeq B) (hW : IsDiskSeq W) (h0 : 0 < t) (h1 : t < 1)
    (e : ∀ m, W m = (1 - t) * A m + t * B m) (hne : A ≠ B) : (1 - t) * harm A + t * harm B < harm W := by
  have eA := (hA.summable_energy hW).hasSum
  have eB := (hB.summable_energy hW).hasSum
  set EA := ∑' m, A m * (harm W / W m) ^ 2
  set EB := ∑' m, B m * (harm W / W m) ^ 2
  have hs : harm W = (1 - t) * EA + t * EB := by
    refine hW.hasSum_energy_min.unique ?_
    convert (eA.mul_left (1 - t)).add (eB.mul_left t) using 1
    funext m
    nth_rw 1 [e m]
    ring
  have lA := hA.harm_le hW.hasSum_min eA
  have lB := hB.harm_le hW.hasSum_min eB
  rw [hs]
  by_contra hc
  push Not at hc
  have qA : EA = harm A := by nlinarith
  have qB : EB = harm B := by nlinarith
  rw [qA] at eA
  rw [qB] at eB
  exact hne ((hA.eq_of_energy hW eA).trans (hB.eq_of_energy hW eB).symm)

end IsDiskSeq

/-! ### The coefficients of a law -/

lemma isDiskSeq_diskCoeff {q : ℝ} (hq : q ∈ Icc (1 : ℝ) 3) : IsDiskSeq fun m => diskCoeff (4 * m + 2) q := by
  intro m
  have h1 : 0 ≤ ∑ i ∈ Finset.Ico 1 (4 * m + 2), diskIncr i q := Finset.sum_nonneg fun i _ => diskIncr_nonneg i hq
  have h2 : ∑ i ∈ Finset.Ico 1 (4 * m + 2), diskIncr i q ≤ (Finset.Ico 1 (4 * m + 2)).card • (2 : ℝ) :=
    Finset.sum_le_card_nsmul _ _ _ fun i _ => diskIncr_le i hq
  rw [Nat.card_Ico, nsmul_eq_mul, show 4 * m + 2 - 1 = 4 * m + 1 by omega] at h2
  simp only [diskCoeff]
  push_cast at h2 ⊢
  constructor <;> linarith

lemma integrable_diskCoeff (P : ExpLaw) (j : ℕ) : Integrable (diskCoeff j) P.law :=
  integrable_of_continuousOn P.mem (continuousOn_diskCoeff j)

lemma ExpLaw.isDiskSeq (P : ExpLaw) : IsDiskSeq fun m => P.diskC (4 * m + 2) := by
  intro m
  have c : ∀ r : ℝ, ∫ _, r ∂P.law = r := fun r => by simp
  constructor
  · rw [← c ((4 * m + 2 : ℝ) ^ 2 - 2)]
    exact integral_mono_ae (integrable_const _) (integrable_diskCoeff P _) (P.mem.mono fun q hq => (isDiskSeq_diskCoeff hq m).1)
  · rw [← c ((4 * m + 2 : ℝ) ^ 2 + 2 * (4 * m + 2))]
    exact integral_mono_ae (integrable_diskCoeff P _) (integrable_const _) (P.mem.mono fun q hq => (isDiskSeq_diskCoeff hq m).2)

lemma ExpLaw.diskC_single (q : Icc (1 : ℝ) 3) (j : ℕ) : (ExpLaw.single q).diskC j = diskCoeff j q := integral_dirac _ _

lemma ExpLaw.diskC_mix (P Q : ExpLaw) (t : Icc (0 : ℝ) 1) (j : ℕ) :
    (P.mix Q t).diskC j = (1 - t) * P.diskC j + t * Q.diskC j := by
  rw [ExpLaw.diskC, ExpLaw.mix, integral_add_measure ((integrable_diskCoeff P j).smul_measure ENNReal.ofReal_ne_top)
      ((integrable_diskCoeff Q j).smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal (by linarith [t.2.2]), ENNReal.toReal_ofReal t.2.1, smul_eq_mul, smul_eq_mul, ExpLaw.diskC, ExpLaw.diskC]

/-- The value of the averaged disk form. -/
noncomputable def diskValue (P : ExpLaw) : ℝ := (2 * ∑' m : ℕ, (P.diskC (4 * m + 2))⁻¹)⁻¹

lemma diskValue_eq (P : ExpLaw) : diskValue P = harm (fun m => P.diskC (4 * m + 2)) / 2 := by
  rw [diskValue, harm, mul_inv]; ring

lemma diskValue_pos (P : ExpLaw) : 0 < diskValue P := by
  rw [diskValue_eq]; exact half_pos P.isDiskSeq.harm_pos

/-- **Strict concavity.** The value of the disk form is strictly concave on the laws of the exponent, where laws which agree between the
end points are identified. -/
theorem diskValue_strict (P Q : ExpLaw) (hPQ : P.law.restrict (Ioo 1 3) ≠ Q.law.restrict (Ioo 1 3)) (t : Icc (0 : ℝ) 1)
    (h0 : 0 < (t : ℝ)) (h1 : (t : ℝ) < 1) :
    (1 - t) * diskValue P + t * diskValue Q < diskValue (P.mix Q t) := by
  have := P.isDiskSeq.harm_strict Q.isDiskSeq (P.mix Q t).isDiskSeq h0 h1 (fun m => P.diskC_mix Q t _)
    fun h => hPQ ((lawSeparation P Q).1 fun m => congrFun h m)
  rw [diskValue_eq, diskValue_eq, diskValue_eq]
  linarith

/-- Laws which agree between the end points have the same value. -/
theorem diskValue_congr {P Q : ExpLaw} (hPQ : P.law.restrict (Ioo 1 3) = Q.law.restrict (Ioo 1 3)) : diskValue P = diskValue Q := by
  rw [diskValue, diskValue, tsum_congr fun m => by rw [(lawSeparation P Q).2 hPQ m]]

/-! ### The average of the single exponents -/

lemma expProj_coe {q : ℝ} (hq : q ∈ Icc (1 : ℝ) 3) : (expProj q : ℝ) = q := by
  rw [expProj, projIcc_of_mem _ hq]

lemma harm_single {q : ℝ} (hq : q ∈ Icc (1 : ℝ) 3) :
    diskValue (ExpLaw.single (expProj q)) = harm (fun m => diskCoeff (4 * m + 2) q) / 2 := by
  rw [diskValue_eq]
  simp only [ExpLaw.diskC_single, expProj_coe hq]

lemma continuousOn_harm : ContinuousOn (fun q => harm fun m => diskCoeff (4 * m + 2) q) (Icc 1 3) := by
  refine ContinuousOn.inv₀ (continuousOn_tsum (u := fun m : ℕ => (((m : ℝ) + 1) ^ 2)⁻¹) (fun m => ?_) summable_sq_inv ?_)
    fun q hq => (isDiskSeq_diskCoeff hq).sum_pos.ne'
  · exact (continuousOn_diskCoeff _).inv₀ fun q hq => ((isDiskSeq_diskCoeff hq).pos m).ne'
  · intro m q hq
    rw [Real.norm_of_nonneg (inv_pos.2 ((isDiskSeq_diskCoeff hq).pos m)).le]
    exact (isDiskSeq_diskCoeff hq).inv_le m

/-- **The gap.** The value of a law is at least the average of the values of the single exponents. Equality holds exactly for the laws
which are identified with a single exponent. -/
theorem diskValue_gap (P : ExpLaw) :
    ∫ q, diskValue (ExpLaw.single (expProj q)) ∂P.law ≤ diskValue P ∧
      (∫ q, diskValue (ExpLaw.single (expProj q)) ∂P.law = diskValue P ↔
        ∃ q : Icc (1 : ℝ) 3, P.law.restrict (Ioo 1 3) = (ExpLaw.single q).law.restrict (Ioo 1 3)) := by
  set C : ℕ → ℝ := fun m => P.diskC (4 * m + 2) with hC
  have hP : IsDiskSeq C := P.isDiskSeq
  set H : ℝ → ℝ := fun q => harm fun m => diskCoeff (4 * m + 2) q with hH
  set F : ℝ → ℝ := fun q => ∑' m, diskCoeff (4 * m + 2) q * (harm C / C m) ^ 2 with hF
  have hFi : Integrable F P.law := by
    refine integrable_of_continuousOn P.mem (continuousOn_tsum (fun m => (continuousOn_diskCoeff _).mul continuousOn_const)
      (summable_sq_inv.mul_left (24 * harm C ^ 2)) fun m q hq => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg ((isDiskSeq_diskCoeff hq).pos m).le (sq_nonneg _))]
    exact IsDiskSeq.summable_energy.energy_term_le (isDiskSeq_diskCoeff hq) hP m
  have hHi : Integrable H P.law := integrable_of_continuousOn P.mem continuousOn_harm
  have hFv : ∫ q, F q ∂P.law = harm C := by
    have i1 : ∀ m : ℕ, ∫ q, diskCoeff (4 * m + 2) q * (harm C / C m) ^ 2 ∂P.law = C m * (harm C / C m) ^ 2 := fun m =>
      integral_mul_const _ _
    have h1 := hasSum_integral_of_summable_integral_norm (μ := P.law)
      (F := fun (m : ℕ) q => diskCoeff (4 * m + 2) q * (harm C / C m) ^ 2) (fun m => (integrable_diskCoeff P _).mul_const _) (by
        refine hP.hasSum_energy_min.summable.congr fun m => ?_
        rw [← i1 m]
        exact integral_congr_ae (P.mem.mono fun q hq =>
          (Real.norm_of_nonneg (mul_nonneg ((isDiskSeq_diskCoeff hq).pos m).le (sq_nonneg _))).symm))
    simp only [i1] at h1
    exact h1.unique hP.hasSum_energy_min
  have hle : ∀ᵐ q ∂P.law, H q ≤ F q := P.mem.mono fun q hq =>
    (isDiskSeq_diskCoeff hq).harm_le hP.hasSum_min ((isDiskSeq_diskCoeff hq).summable_energy hP).hasSum
  have hI : ∫ q, diskValue (ExpLaw.single (expProj q)) ∂P.law = (∫ q, H q ∂P.law) / 2 := by
    rw [← integral_div]
    exact integral_congr_ae (P.mem.mono fun q hq => harm_single hq)
  have hV : diskValue P = harm C / 2 := diskValue_eq P
  have hmono := integral_mono_ae hHi hFi hle
  rw [hFv] at hmono
  refine ⟨by rw [hI, hV]; linarith, fun h => ?_, ?_⟩
  · rw [hI, hV] at h
    have h0 : ∫ q, (F q - H q) ∂P.law = 0 := by rw [integral_sub hFi hHi, hFv]; linarith
    have h1 := (integral_eq_zero_iff_of_nonneg_ae (hle.mono fun q hq => sub_nonneg.2 hq) (hFi.sub hHi)).1 h0
    obtain ⟨q, hq, hqm⟩ := (h1.and P.mem).exists
    have hs := isDiskSeq_diskCoeff hqm
    have hE := (hs.summable_energy hP).hasSum
    have e : (∑' m, diskCoeff (4 * m + 2) q * (harm C / C m) ^ 2) = harm fun m => diskCoeff (4 * m + 2) q := sub_eq_zero.1 hq
    rw [e] at hE
    have := hs.eq_of_energy hP hE
    refine ⟨⟨q, hqm⟩, (lawSeparation P _).1 fun m => ?_⟩
    rw [ExpLaw.diskC_single]
    exact (congrFun this m).symm
  · rintro ⟨q₀, h⟩
    have h1 : ∀ᵐ q ∂P.law, q ∈ Ioo (1 : ℝ) 3 → q = q₀ := by
      refine ae_imp_of_ae_restrict ?_
      rw [h]
      exact ae_restrict_of_ae ((ae_dirac_iff (measurableSet_singleton (q₀ : ℝ))).2 rfl)
    have h2 : P.law (Ioo 1 3) = Measure.dirac (q₀ : ℝ) (Ioo 1 3) := by
      have := congrArg (fun μ : Measure ℝ => μ univ) h
      simpa [ExpLaw.single] using this
    have h3 : ∀ᵐ q ∂P.law, ∀ m : ℕ, diskCoeff (4 * m + 2) q = diskCoeff (4 * m + 2) q₀ := by
      have ends : ∀ q ∈ Icc (1 : ℝ) 3, q ∉ Ioo (1 : ℝ) 3 → q = 1 ∨ q = 3 := by
        intro q hq hn
        by_contra hc
        push Not at hc
        exact hn ⟨lt_of_le_of_ne hq.1 (Ne.symm hc.1), lt_of_le_of_ne hq.2 hc.2⟩
      by_cases hq : (q₀ : ℝ) ∈ Ioo (1 : ℝ) 3
      · rw [Measure.dirac_apply_of_mem hq] at h2
        have h4 : ∀ᵐ q ∂P.law, q ∈ Ioo (1 : ℝ) 3 := (prob_compl_eq_zero_iff measurableSet_Ioo).2 h2
        filter_upwards [h1, h4] with q a b m
        rw [a b]
      · rw [Measure.dirac_apply' _ measurableSet_Ioo, indicator_of_notMem hq] at h2
        have h4 : ∀ᵐ q ∂P.law, q ∉ Ioo (1 : ℝ) 3 := measure_eq_zero_iff_ae_notMem.1 h2
        filter_upwards [P.mem, h4] with q a b m
        rw [diskCoeff_end _ (ends q a b), diskCoeff_end _ (ends q₀ q₀.2 hq)]
    have h4 : C = fun m => diskCoeff (4 * m + 2) q₀ := by
      funext m
      rw [hC]
      simp only [ExpLaw.diskC]
      rw [integral_congr_ae (h3.mono fun q hq => hq m)]
      simp
    rw [hI, hV, integral_congr_ae (g := fun _ => harm C) (h3.mono fun q hq => by simp only [hH, hq, h4])]
    simp

/-- A law which is not identified with a single exponent has a value strictly larger than the average. -/
theorem diskValue_gap_strict (P : ExpLaw)
    (h : ∀ q : Icc (1 : ℝ) 3, P.law.restrict (Ioo 1 3) ≠ (ExpLaw.single q).law.restrict (Ioo 1 3)) :
    ∫ q, diskValue (ExpLaw.single (expProj q)) ∂P.law < diskValue P :=
  lt_of_le_of_ne (diskValue_gap P).1 fun e => by
    obtain ⟨q, hq⟩ := (diskValue_gap P).2.1 e
    exact h q hq

end InverseConstants
