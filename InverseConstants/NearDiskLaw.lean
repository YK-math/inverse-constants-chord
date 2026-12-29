module

public import InverseConstants.NearDisk
public import InverseConstants.Law
public import InverseConstants.DiskLower

@[expose] public section

/-!
# The lower bound for the best constant close to the disk

The comparison with the disk form holds for all exponents with the same interpolation of the velocity. By Fatou's lemma it passes to
the average over a law of the exponent, and the disk value bounds the averaged disk form from below.
-/

open Set Filter Topology MeasureTheory ENNReal

namespace InverseConstants

/-! ### Absorbing the energy -/

lemma HasRate.energy_le {Z : C(Dir, ℝ)} {w : ℝ → ℝ} (h : HasRate Z w) {q : ℝ} (hq : q ∈ Icc (1 : ℝ) 3) :
    energy w ≤ 2 * dirForm q Z w := by
  refine le_of_tendsto' h.hasSum fun F => ?_
  have hF : (0 : ℤ) ∉ F.erase 0 := by simp
  rw [← Finset.sum_erase F (a := 0) (by simp)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.sum_le_dirForm hq hF) zero_le_two)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun n hn => ?_
  obtain ⟨m, hm, e⟩ := (ExpLaw.single ⟨q, hq⟩).diskC_two_mul (Finset.ne_of_mem_erase hn)
  rw [ExpLaw.diskC_single] at e
  have h1 := (ExpLaw.single ⟨q, hq⟩).evenC_ge m
  rw [← e] at h1
  have h2 : (n : ℝ) ^ 2 = ((m : ℝ) + 1) ^ 2 := by
    have : ((n.natAbs : ℕ) : ℝ) ^ 2 = (n : ℝ) ^ 2 := by rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]
    rw [← this, hm]; push_cast; ring
  have h3 : (0 : ℝ) ≤ m := m.cast_nonneg
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  change _ ≤ 2 * diskCoeff (2 * n.natAbs) q
  rw [h2]
  have h1 : 4 * ((m : ℝ) + 1) ^ 2 - 2 ≤ diskCoeff (2 * n.natAbs) q := h1
  nlinarith

/-! ### The average over the exponents -/

section Average

variable {ι : Type} [Fintype ι] {u : ι → Dir} {c : ι → ℝ}

/-- The midpoint deficit on a polygon. -/
noncomputable def midDef (Φ : Set Plane → ℝ) (u : ι → Dir) (c z : ι → ℝ) (t : ℝ) : ℝ :=
  8 * (Φ (wulff u fun i => c i + t / 2 * z i) - (Φ (wulff u c) + Φ (wulff u fun i => c i + t * z i)) / 2) / t ^ 2

lemma LogFunctional.midDef_nonneg {Φ : Set Plane → ℝ} {η : Set Plane → Measure Dir} (H : LogFunctional Φ η)
    (hP : IsPolygon u c) (z : ι → ℝ) (t : ℝ) : 0 ≤ midDef Φ u c z t := by
  have h1 := isBody_all hP.bounded fun i => c i + t * z i
  have h2 := isBody_all hP.bounded fun i => c i + t / 2 * z i
  have hc := H.concave hP.isBody h1 (t := 1 / 2) (by norm_num) (by norm_num)
  have hs := wulff_interp_subset hP.isBody h1 (t := 1 / 2) (by norm_num) (by norm_num)
  have hm := H.mono (isBody_wulff_id (continuous_interp hP.isBody.continuous_logSupp
    h1.continuous_logSupp _)) h2 (hs.trans (wulff_mono fun i => le_of_eq (by simp; ring)))
  have : 0 ≤ Φ (wulff u fun i => c i + t / 2 * z i) - (Φ (wulff u c) + Φ (wulff u fun i => c i + t * z i)) / 2 := by
    linarith
  unfold midDef; positivity

lemma measurable_logChord_single {K : Set Plane} (hK : IsBody K) :
    Measurable fun q : ℝ => logChord (ExpLaw.single (expProj q)).law K := by
  simp only [logChord_single]
  have h : Continuous fun q : Icc (1 : ℝ) 3 => Real.log (chordInt q K) / ((q : ℝ) + 1) :=
    ((continuous_chordInt hK).log fun q => (hK.chordInt_pos q.2).ne').div (by fun_prop) fun q => by linarith [q.2.1]
  exact (h.comp continuous_expProj).measurable

lemma logChord_eq_single (P : ExpLaw) {K : Set Plane} (hK : IsBody K) :
    Integrable (fun q => logChord (ExpLaw.single (expProj q)).law K) P.law ∧
      logChord P.law K = ∫ q, logChord (ExpLaw.single (expProj q)).law K ∂P.law := by
  have e : (fun q => logChord (ExpLaw.single (expProj q)).law K) =ᵐ[P.law] fun q => Real.log (chordInt q K) / (q + 1) :=
    P.mem.mono fun q hq => by simp only [logChord_single, expProj_eq hq]
  exact ⟨(integrable_logChord P.mem hK).congr e.symm, (integral_congr_ae e).symm⟩

lemma midDef_law (P : ExpLaw) (hP : IsPolygon u c) (z : ι → ℝ) (t : ℝ) :
    Integrable (fun q => midDef (logChord (ExpLaw.single (expProj q)).law) u c z t) P.law ∧
      midDef (logChord P.law) u c z t = ∫ q, midDef (logChord (ExpLaw.single (expProj q)).law) u c z t ∂P.law := by
  obtain ⟨i1, e1⟩ := logChord_eq_single P (isBody_all hP.bounded fun i => c i + t * z i)
  obtain ⟨i2, e2⟩ := logChord_eq_single P (isBody_all hP.bounded fun i => c i + t / 2 * z i)
  obtain ⟨i3, e3⟩ := logChord_eq_single P hP.isBody
  have i4 : Integrable (fun q => (logChord (ExpLaw.single (expProj q)).law (wulff u c) +
      logChord (ExpLaw.single (expProj q)).law (wulff u fun i => c i + t * z i)) / 2) P.law := (i3.add i1).div_const 2
  refine ⟨((i2.sub i4).const_mul 8).div_const _, ?_⟩
  simp only [midDef]
  rw [integral_div, integral_const_mul, integral_sub i2 i4, integral_div, integral_add i3 i1, ← e1, ← e2, ← e3]

/-- The second variation of the average is at least the average of the second variations. -/
lemma curv_law_ge (hBM : ∀ q ∈ Icc (1 : ℝ) 3, LogBrunnMinkowski q) (P : ExpLaw) (hP : IsPolygon u c) (z : ι → ℝ) :
    Integrable (fun q => curv (logChord (ExpLaw.single (expProj q)).law) u c z) P.law ∧
      ∫ q, curv (logChord (ExpLaw.single (expProj q)).law) u c z ∂P.law ≤ curv (logChord P.law) u c z := by
  obtain ⟨t, ht⟩ := exists_seq_tendsto (𝓝[≠] (0 : ℝ))
  have hs := fun q : ℝ => logFunctional_logChord (ExpLaw.single (expProj q)) hBM
  have H := logFunctional_logChord P hBM
  have l1 : ∀ q : ℝ, Tendsto (fun n => midDef (logChord (ExpLaw.single (expProj q)).law) u c z (t n)) atTop
      (𝓝 (curv (logChord (ExpLaw.single (expProj q)).law) u c z)) := fun q => ((hs q).tendsto_curv hP z).comp ht
  have l2 : Tendsto (fun n => midDef (logChord P.law) u c z (t n)) atTop (𝓝 (curv (logChord P.law) u c z)) :=
    (H.tendsto_curv hP z).comp ht
  have hm : ∀ n, Measurable fun q : ℝ => midDef (logChord (ExpLaw.single (expProj q)).law) u c z (t n) := fun n => by
    have m1 := measurable_logChord_single (isBody_all hP.bounded fun i => c i + t n * z i)
    have m2 := measurable_logChord_single (isBody_all hP.bounded fun i => c i + t n / 2 * z i)
    have m3 := measurable_logChord_single hP.isBody
    unfold midDef
    exact ((m2.sub ((m3.add m1).div_const 2)).const_mul 8).div_const _
  have hcm : Measurable fun q : ℝ => curv (logChord (ExpLaw.single (expProj q)).law) u c z :=
    measurable_of_tendsto_metrizable hm (tendsto_pi_nhds.2 l1)
  have key : ∫⁻ q, ENNReal.ofReal (curv (logChord (ExpLaw.single (expProj q)).law) u c z) ∂P.law ≤
      ENNReal.ofReal (curv (logChord P.law) u c z) := by
    calc _ = ∫⁻ q, liminf (fun n => ENNReal.ofReal (midDef (logChord (ExpLaw.single (expProj q)).law) u c z (t n))) atTop ∂P.law :=
          lintegral_congr fun q => ((ENNReal.tendsto_ofReal (l1 q)).liminf_eq).symm
      _ ≤ liminf (fun n => ∫⁻ q, ENNReal.ofReal (midDef (logChord (ExpLaw.single (expProj q)).law) u c z (t n)) ∂P.law) atTop :=
          lintegral_liminf_le fun n => (hm n).ennreal_ofReal
      _ = liminf (fun n => ENNReal.ofReal (midDef (logChord P.law) u c z (t n))) atTop := by
          congr 1; funext n
          obtain ⟨i, e⟩ := midDef_law P hP z (t n)
          rw [e, ofReal_integral_eq_lintegral_ofReal i (ae_of_all _ fun q => (hs q).midDef_nonneg hP z _)]
      _ = _ := (ENNReal.tendsto_ofReal l2).liminf_eq
  have h0 : ∀ q : ℝ, 0 ≤ curv (logChord (ExpLaw.single (expProj q)).law) u c z := fun q => (hs q).curv_nonneg hP z
  have hi : Integrable (fun q => curv (logChord (ExpLaw.single (expProj q)).law) u c z) P.law := by
    refine ⟨hcm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ h0)]
    exact key.trans_lt ofReal_lt_top
  refine ⟨hi, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ h0)] at key
  exact (ENNReal.ofReal_le_ofReal_iff (H.curv_nonneg hP z)).1 key

/-- The second variation does not change under dilations. -/
lemma LogFunctional.curv_add {Φ : Set Plane → ℝ} {η : Set Plane → Measure Dir} (H : LogFunctional Φ η)
    (hP : IsPolygon u c) (z : ι → ℝ) (s : ℝ) : curv Φ u (fun i => c i + s) z = curv Φ u c z := by
  have e : (fun t : ℝ => Φ (wulff u fun i => c i + s + t * z i)) = fun t => s + Φ (wulff u fun i => c i + t * z i) := by
    funext t
    rw [add_comm s, ← H.dilate (isBody_all hP.bounded _), smul_wulff]
    congr 2; funext i; ring
  rw [curv, curv, e, iteratedDeriv_const_add two_pos]

end Average

/-! ### The lower bound -/

section Lower

variable {κ η : ℝ}

lemma closedBall_subset {K : Set Plane} (hK : IsBody K) {r : ℝ} (h : ∀ θ, r ≤ supp K θ) : Metric.closedBall 0 r ⊆ K := fun x hx => by
  rw [← hK.wulff_logSupp]
  intro θ
  rw [hK.exp_logSupp]
  exact (proj_le_norm _ _).trans ((by simpa using hx : ‖x‖ ≤ r).trans (h θ))

lemma subset_closedBall {K : Set Plane} (hK : IsBody K) {r : ℝ} (h : ∀ θ, supp K θ ≤ r) : K ⊆ Metric.closedBall 0 r := fun x hx => by
  obtain ⟨θ, hθ⟩ := exists_proj_eq_norm x
  simpa [← hθ] using (hK.proj_le_supp hx θ).trans (h θ)

/-- The second variation of a polygon close to a disk is almost at least the disk value. -/
lemma curv_ge_near {ι : Type} [Fintype ι] {u : ι → Dir} {c z : ι → ℝ} (hBM : ∀ q ∈ Icc (1 : ℝ) 3, LogBrunnMinkowski q)
    (P : ExpLaw) (hη : 0 < η) (hη2 : η ≤ 1 / 400) (hκ2 : 1 / 2 ≤ κ) (hκ1 : κ ≤ 1) (hκ : 1 - κ ^ 2 < η ^ 12)
    (hP : IsPolygon u c) (hr : StrictRound κ (wulff u c)) (hz : halfOsc z = 1) :
    (1 - 200 * η) * diskValue P ≤ (1 + 3 * η) * curv (logChord P.law) u c z := by
  classical
  have hne : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp [halfOsc] at hz
  -- the normalization
  have hK := hP.isBody
  obtain ⟨θ, -, hθ, -, -⟩ := exists_extreme hK.continuous_supp
  set s := -logSupp (wulff u c) θ with hs
  have hP' : IsPolygon u fun i => c i + s := by
    refine ⟨(isBody_all hP.bounded _).compact.isBounded, fun i => ?_⟩
    obtain ⟨x, h1, h2⟩ := hP.edge i
    refine ⟨Real.exp s • x, fun j hj => ?_, ?_⟩ <;>
      rw [proj_smul, abs_of_pos (Real.exp_pos _), Real.exp_add, mul_comm (Real.exp (c _))]
    · exact mul_le_mul_of_nonneg_left (h1 j hj) (Real.exp_pos _).le
    · exact mul_lt_mul_of_pos_left h2 (Real.exp_pos _)
  have hK' := hP'.isBody
  have es : Real.exp s = (supp (wulff u c) θ)⁻¹ := by rw [hs, Real.exp_neg, hK.exp_logSupp]
  have hlow : Metric.closedBall 0 κ ⊆ wulff u fun i => c i + s := fun x hx => by
    rw [← smul_wulff, mem_smul_set_iff_inv_smul_mem₀ (Real.exp_pos s).ne', es, inv_inv]
    refine closedBall_subset hK (r := supp (wulff u c) θ * κ) (fun φ => ?_) ?_
    · rw [mul_comm]; exact (hr θ φ).le
    · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (hK.supp_pos θ).le]
      exact mul_le_mul_of_nonneg_left (by simpa using hx) (hK.supp_pos θ).le
  have hup : (wulff u fun i => c i + s) ⊆ Metric.closedBall 0 1 := by
    rw [← smul_wulff]
    rintro _ ⟨x, hx, rfl⟩
    have := subset_closedBall hK hθ hx
    rw [mem_closedBall_zero_iff] at this ⊢
    simp only [norm_smul, Real.norm_of_nonneg (Real.exp_pos s).le]
    rw [es, inv_mul_le_iff₀ (hK.supp_pos θ), mul_one]; exact this
  -- all exponents
  have hR := hasRate_interp (u := u) (z := z)
  obtain ⟨hi, hle⟩ := curv_law_ge hBM P hP' z
  have h1 : ∀ᵐ q ∂P.law, dirForm q (interpC u z) (slopeR u z) ≤
      (1 + 3 * η) / (1 - 200 * η) * curv (logChord (ExpLaw.single (expProj q)).law) u (fun i => c i + s) z := by
    filter_upwards [P.mem] with q hq
    have h2 := near_disk hBM (expProj q) hP' hη (by linarith) hκ2 hκ1 hκ hlow hup z
    rw [expProj_eq hq] at h2
    have h3 := mul_le_mul_of_nonneg_left (hR.energy_le hq) hη.le
    rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
    linarith
  obtain ⟨i, hi1⟩ := Finite.exists_max z
  obtain ⟨j, hj1⟩ := Finite.exists_min z
  obtain ⟨a, ha⟩ := QuotientAddGroup.mk_surjective (u i)
  obtain ⟨b, hb⟩ := QuotientAddGroup.mk_surjective (u j)
  have ha : (a : Dir) = u i := ha
  have hb : (b : Dir) = u j := hb
  have h4 := hR.diskValue_le P (hi.const_mul ((1 + 3 * η) / (1 - 200 * η))) h1 a b
  rw [halfOsc_eq_of hi1 hj1] at hz
  rw [ha, hb, interpC_apply hP.injective, interpC_apply hP.injective, hz, one_pow, mul_one, integral_const_mul,
    div_mul_eq_mul_div, le_div_iff₀ (by linarith)] at h4
  have h5 := mul_le_mul_of_nonneg_left hle (by linarith : 0 ≤ 1 + 3 * η)
  rw [(logFunctional_logChord P hBM).curv_add hP] at h5
  linarith

/-- The best constant close to the disk is almost at least the disk value. -/
theorem bestConst_ge_near (hBM : ∀ q ∈ Icc (1 : ℝ) 3, LogBrunnMinkowski q)
    (P : ExpLaw) (hη : 0 < η) (hη2 : η ≤ 1 / 400) (hκ2 : 1 / 2 ≤ κ) (hκ1 : κ < 1) (hκ : 1 - κ ^ 2 < η ^ 12) :
    (1 - 200 * η) * diskValue P ≤ (1 + 3 * η) * bestConst P κ := by
  have h0 : 0 ≤ κ := by linarith
  have h1 : 0 < 1 + 3 * η := by linarith
  rw [(threeInfima P hBM h0 hκ1).2.2, ← div_le_iff₀' h1]
  refine le_csInf (nonempty_polygonValues h0 hκ1) ?_
  rintro _ ⟨ι, _, u, c, z, hP, hr, hz, rfl⟩
  rw [div_le_iff₀' h1]
  exact curv_ge_near hBM P hη hη2 hκ2 hκ1.le hκ hP hr hz

/-- **The lower limit at the disk.** -/
theorem eventually_bestConst_ge (hBM : ∀ q ∈ Icc (1 : ℝ) 3, LogBrunnMinkowski q) (P : ExpLaw) {m : ℝ} (hm : m < diskValue P) :
    ∀ᶠ κ in 𝓝[<] (1 : ℝ), m < bestConst P κ := by
  have l : Tendsto (fun η : ℝ => (1 - 200 * η) * diskValue P / (1 + 3 * η)) (𝓝[>] 0) (𝓝 (diskValue P)) := by
    have : ContinuousAt (fun η : ℝ => (1 - 200 * η) * diskValue P / (1 + 3 * η)) 0 :=
      ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
    have := this.tendsto
    simp only [mul_zero, sub_zero, one_mul, add_zero, div_one] at this
    exact this.mono_left nhdsWithin_le_nhds
  obtain ⟨η, h1, hη2, hη⟩ := ((l.eventually_const_lt hm).and
    ((eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 400))).and self_mem_nhdsWithin)).exists
  have hη : 0 < η := hη
  have hc : ∀ᶠ κ in 𝓝 (1 : ℝ), 1 - κ ^ 2 < η ^ 12 := by
    have : ContinuousAt (fun κ : ℝ => 1 - κ ^ 2) 1 := by fun_prop
    exact this.eventually_lt continuousAt_const (by norm_num; positivity)
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds hc, eventually_nhdsWithin_of_eventually_nhds
    (eventually_ge_nhds (by norm_num : (1 / 2 : ℝ) < 1)), self_mem_nhdsWithin] with κ h2 h3 h4
  refine h1.trans_le ?_
  rw [div_le_iff₀' (by linarith)]
  exact bestConst_ge_near hBM P hη hη2 h3 h4 h2

end Lower

end InverseConstants
