module

public import InverseConstants.WeightSum

@[expose] public section

/-!
# The second variation for a polygon close to a disk

The second variation at a polygon between two concentric disks is, up to a relative error that tends to zero, at least the disk
form of the interpolation of the velocity.
-/

open Set Filter Topology MeasureTheory AddCircle
open scoped ENNReal

namespace InverseConstants

variable {Z : C(Dir, ℝ)} {w : ℝ → ℝ}

lemma hasSum_vari (Z : C(Dir, ℝ)) : HasSum (fun n : ℤ => if n = 0 then 0 else ‖coef Z n‖ ^ 2) (vari Z) := by
  have h1 := (hasSum_coef_sq Z).sub (hasSum_ite_eq (0 : ℤ) (mean Z ^ 2))
  refine h1.congr_fun fun n => ?_
  by_cases hn : n = 0
  · subst hn
    simp [coef_zero, sq_abs]
  · simp [hn]

lemma vari_nonneg (Z : C(Dir, ℝ)) : 0 ≤ vari Z :=
  (hasSum_vari Z).nonneg fun n => by split_ifs <;> positivity

lemma HasRate.vari_le (h : HasRate Z w) : vari Z ≤ energy w := by
  refine hasSum_le (fun n => ?_) (hasSum_vari Z) h.hasSum
  split_ifs with hn
  · positivity
  · have : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
      have : (1 : ℤ) ≤ n ^ 2 := by have := sq_pos_of_ne_zero hn; omega
      exact_mod_cast this
    nlinarith [sq_nonneg ‖coef Z n‖]

lemma vari_eq (Z : C(Dir, ℝ)) : Real.pi * vari Z = ∫ φ in Ioc 0 Real.pi, (Z (φ : Dir) - mean Z) ^ 2 := by
  rw [← pi_mul_mean fun x => (Z x - mean Z) ^ 2]
  congr 1
  have i1 : Integrable (fun x => Z x ^ 2) (haarAddCircle : Measure Dir) :=
    (Z.continuous.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have i2 : Integrable Z (haarAddCircle : Measure Dir) :=
    Z.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have e : ∀ x, (Z x - mean Z) ^ 2 = Z x ^ 2 - 2 * mean Z * Z x + mean Z ^ 2 := fun x => by ring
  simp only [vari]
  conv_rhs => rw [mean]
  simp only [e]
  have i3 : Integrable (fun x => Z x ^ 2 - 2 * mean Z * Z x) (haarAddCircle : Measure Dir) := i1.sub (i2.const_mul _)
  rw [integral_add i3 (integrable_const _), integral_sub i1 (i2.const_mul _), integral_const_mul]
  change _ = mean (fun x => Z x ^ 2) - 2 * mean Z * mean Z + _
  simp; ring

/-- The kernel term is at most twice the energy times the normalization. -/
lemma HasRate.kernel_int_le (h : HasRate Z w) {q : ℝ} (hq : 1 ≤ q) :
    ∫ t in (0 : ℝ)..(2 * Real.pi), circDist t ^ (q - 3) * diffSq Z t ≤ 2 * circInt q 1 * energy w := by
  have hp := Real.pi_pos
  have i1 := h.intervalIntegrable hq
  have i2 : IntervalIntegrable (fun t => circDist t ^ (q - 1) * energy w) volume 0 (2 * Real.pi) :=
    (intervalIntegrable_circDist (r := q - 1) (by linarith)).mul_const (energy w)
  have pw : ∀ t ∈ Ioo 0 (2 * Real.pi), circDist t ^ (q - 1) = circDist t ^ (q - 3) * circDist t ^ 2 := fun t ht => by
    have hc := circDist_pos ht
    rw [← Real.rpow_natCast, ← Real.rpow_add hc]; congr 1; push_cast; ring
  have e : 2 * circInt q 1 * energy w = ∫ t in (0 : ℝ)..(2 * Real.pi), circDist t ^ (q - 1) * energy w := by
    rw [intervalIntegral.integral_mul_const]; congr 1
    rw [circInt, ← intervalIntegral.integral_const_mul]
    simp only [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi), integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    simp only [pw t ht, circDist_sq, Nat.cast_one, one_mul]; ring
  rw [e]
  refine intervalIntegral.integral_mono_on_of_le_Ioo (by positivity) i1 i2 fun t ht => ?_
  rw [pw t ht, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.diffSq_le t) (Real.rpow_nonneg (circDist_pos ht).le _)

/-- The left side of the last step. -/
lemma near_disk_left {q η t en j k : ℝ} (hq : 1 ≤ q) (hq3 : q ≤ 3) (hη : 0 < η) (hη2 : η ≤ 1 / 3) (ht1 : t ≤ 1)
    (ht : 1 - t ≤ η / 27) {x : ℝ} (hx : x ≤ η / 27) (hen : 0 ≤ en) (hj : 0 ≤ j) (hje : j ≤ en) (hk0 : 0 ≤ k) (hk : k ≤ 18 * en) :
    en + (q - 1) * j - 43 * η * en ≤ t * ((q - 1) * (1 - η) * (j - η * k) + (1 - 2 * x - 2 * η) * en) := by
  have q0 : 0 ≤ q - 1 := by linarith
  have b1 : t * ((q - 1) * (1 - η) * (j - η * k) + (1 - 2 * x - 2 * η) * en) =
      t * (1 - η) * ((q - 1) * j) - t * (1 - η) * (q - 1) * (η * k) + t * (1 - 2 * x - 2 * η) * en := by ring
  have b2 : (1 - 2 * η) ≤ t * (1 - η) := by nlinarith
  have c1 : t * (1 - η) ≤ 1 := by nlinarith
  have c0 : 0 ≤ t * (1 - η) := by linarith
  have c2 : t * (1 - η) * (q - 1) ≤ 2 := by nlinarith
  have c3 : t * (1 - η) * (q - 1) * (η * k) ≤ 2 * (η * k) := mul_le_mul_of_nonneg_right c2 (by positivity)
  have c4 : η * k ≤ η * (18 * en) := mul_le_mul_of_nonneg_left hk hη.le
  have c5 : 1 - 3 * η ≤ t * (1 - 2 * x - 2 * η) := by nlinarith
  have c6 := mul_le_mul_of_nonneg_right c5 hen
  have c7 := mul_le_mul_of_nonneg_right b2 (mul_nonneg q0 hj)
  have c8 : (q - 1) * j ≤ 2 * en := mul_le_mul (by linarith) hje hj (by linarith)
  have c9 := mul_le_mul_of_nonneg_left c8 hη.le
  rw [b1]
  linarith

/-- The right side of the last step. -/
lemma near_disk_right {q η y en V E curv' : ℝ} (hq : 1 ≤ q) (hq3 : q ≤ 3) (hη : 0 < η) (hη2 : η ≤ 1 / 3) {x : ℝ} (hx : x ≤ η / 27)
    (hy0 : 0 ≤ y) (hy : y ≤ η / 9) (hen : 0 ≤ en) (hV : 0 ≤ V) (hVe : V ≤ en) (hE : 0 ≤ E) (hE5 : E ≤ 5 * en) (hc : 0 ≤ curv') :
    (1 + 3 * x + 2 * η) * (curv' + (q + 1) * ((1 + 2 * y) * V + 4 * y * E)) ≤ (1 + 3 * η) * curv' + (q + 1) * V + 50 * η * en := by
  have he := mul_nonneg hη.le hen
  have d1 : (1 + 2 * y) * V ≤ V + η * en := by
    have : 2 * y * V ≤ 2 * (η / 9) * en := mul_le_mul (by linarith) hVe hV (by positivity)
    linarith
  have d2 : 4 * y * E ≤ 3 * η * en := by
    have : 4 * y * E ≤ 4 * (η / 9) * (5 * en) := mul_le_mul (by linarith) hE5 hE (by positivity)
    linarith
  have d3 : 0 ≤ (1 + 2 * y) * V + 4 * y * E := by positivity
  have q1 : 0 ≤ q + 1 := by linarith
  have d4 : (q + 1) * ((1 + 2 * y) * V + 4 * y * E) ≤ (q + 1) * V + 16 * η * en := by
    have h1 := mul_le_mul_of_nonneg_left (add_le_add d1 d2) q1
    have h2 : (q + 1) * (4 * (η * en)) ≤ 4 * (4 * (η * en)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  have d5 : (q + 1) * V ≤ 4 * en := mul_le_mul (by linarith) hVe hV (by norm_num)
  have d6 : 0 ≤ (q + 1) * ((1 + 2 * y) * V + 4 * y * E) := mul_nonneg q1 d3
  generalize (q + 1) * ((1 + 2 * y) * V + 4 * y * E) = G at *
  generalize (q + 1) * V = v at *
  have r1 : (1 + 3 * x + 2 * η) * (curv' + G) ≤ (1 + 3 * η) * (curv' + G) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have r2 : η * G ≤ η * (4 * en + 16 * η * en) := mul_le_mul_of_nonneg_left (by linarith) hη.le
  have r3 : η * (η * en) ≤ 1 / 3 * (η * en) := mul_le_mul_of_nonneg_right hη2 he
  linarith

/-- The last step of the comparison. -/
lemma near_disk_arith {q η κ en V j E K I curv' : ℝ} (hq : 1 ≤ q) (hq3 : q ≤ 3) (hη : 0 < η) (hη2 : η ≤ 1 / 3) (hκ1 : κ ^ 2 ≤ 1)
    (hκ : 1 - κ ^ 2 ≤ η ^ 12) (hen : 0 ≤ en) (hV : 0 ≤ V) (hVe : V ≤ en) (hj : 0 ≤ j) (hje : j ≤ en) (hE : 0 ≤ E) (hE5 : E ≤ 5 * en)
    (hK : 0 ≤ K) (hK35 : K ≤ 35 * en) (hI : 2 ≤ I) (hc : 0 ≤ curv')
    (h : κ ^ 2 * ((q - 1) * (1 - η) * (I * j - η * K) + (1 - 2 * η ^ 10 - 2 * η) * I * en) ≤
      (1 + 3 * η ^ 10 + 2 * η) * I * (curv' + (q + 1) * ((1 + 2 * η ^ 3) * V + 4 * η ^ 3 * E))) :
    en - (q + 1) * V + (q - 1) * j - 100 * η * en ≤ (1 + 3 * η) * curv' := by
  have hI0 : 0 < I := by linarith
  have p2 : η ^ 2 ≤ 1 / 9 := by nlinarith
  have p3 : η ^ 3 ≤ η / 9 := by nlinarith
  have p30 : 0 ≤ η ^ 3 := by positivity
  have p10 : η ^ 10 ≤ η / 27 := by
    have h7 : η ^ 7 ≤ (1 / 3) ^ 7 := pow_le_pow_left₀ hη.le hη2 7
    have : η ^ 10 = η ^ 7 * η ^ 3 := by ring
    nlinarith
  have p12 : η ^ 12 ≤ η / 27 := by
    have : η ^ 12 = η ^ 10 * η ^ 2 := by ring
    have : 0 ≤ η ^ 10 := by positivity
    nlinarith
  have hKI : K / I ≤ 18 * en := by rw [div_le_iff₀ hI0]; nlinarith
  have hKI0 : 0 ≤ K / I := by positivity
  have h' : κ ^ 2 * ((q - 1) * (1 - η) * (j - η * (K / I)) + (1 - 2 * η ^ 10 - 2 * η) * en) ≤
      (1 + 3 * η ^ 10 + 2 * η) * (curv' + (q + 1) * ((1 + 2 * η ^ 3) * V + 4 * η ^ 3 * E)) := by
    refine le_of_mul_le_mul_right ?_ hI0
    calc _ = κ ^ 2 * ((q - 1) * (1 - η) * (I * j - η * K) + (1 - 2 * η ^ 10 - 2 * η) * I * en) := by field_simp
      _ ≤ _ := h
      _ = _ := by ring
  have l := near_disk_left hq hq3 hη hη2 hκ1 (hκ.trans p12) p10 hen hj hje hKI0 hKI
  have r := near_disk_right hq hq3 hη hη2 p10 p30 p3 hen hV hVe hE hE5 hc
  have := (l.trans h').trans r
  linarith [mul_nonneg hη.le hen]

section Polygon

variable {ι : Type} [Fintype ι] [Nonempty ι] {u : ι → Dir} {α : ι → ℝ} {c z : ι → ℝ} {κ η : ℝ}

omit [Nonempty ι] in
/-- The variance is at most the mean square of the distance from any number. -/
lemma sum_sum_sqDiff_le {p : ι → ℝ} (hp : ∑ i, p i = 1) (z : ι → ℝ) (m : ℝ) :
    ∑ i, ∑ j, p i * p j * sqDiff z i j ≤ 2 * ∑ i, p i * (z i - m) ^ 2 := by
  have e : ∑ i, ∑ j, p i * p j * sqDiff z i j = 2 * ∑ i, p i * (z i - m) ^ 2 - 2 * (∑ i, p i * (z i - m)) ^ 2 := by
    have h1 : ∀ i j, p i * p j * sqDiff z i j = p i * (z i - m) ^ 2 * p j + p i * (p j * (z j - m) ^ 2) -
        2 * (p i * (z i - m)) * (p j * (z j - m)) := fun i j => by unfold sqDiff; ring
    simp only [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hp]
    ring
  rw [e]; nlinarith [sq_nonneg (∑ i, p i * (z i - m))]

/-- Close to the disk the second variation is, up to a small relative error, at least the disk form of the interpolation. -/
theorem near_disk [DecidableEq ι] (hBM : ∀ q ∈ Icc (1 : ℝ) 3, LogBrunnMinkowski q) (q : Icc (1 : ℝ) 3) (hP : IsPolygon u c)
    (hη : 0 < η) (hη2 : η ≤ 1 / 3) (hκ2 : 1 / 2 ≤ κ) (hκ1 : κ ≤ 1) (hκ : 1 - κ ^ 2 < η ^ 12)
    (hlow : Metric.closedBall 0 κ ⊆ wulff u c) (hup : wulff u c ⊆ Metric.closedBall 0 1) (z : ι → ℝ) :
    dirForm q (interpC u z) (slopeR u z) - 100 * η * energy (slopeR u z) ≤
      (1 + 3 * η) * curv (logChord (ExpLaw.single q).law) u c z := by
  have hq := q.2.1
  have hq3 := q.2.2
  have hu := hP.injective
  have hp0 := Real.pi_pos
  choose α hα using fun k => QuotientAddGroup.mk_surjective (u k)
  have hα : ∀ k, (α k : Dir) = u k := hα
  choose b hb hb1 hb0 using fun i => exists_bump hu i
  have H := logFunctional_logChord (ExpLaw.single q) hBM
  have hbd := hP.bounded
  have hR := hasRate_interp (u := u) (z := z)
  set Z := interpC u z with hZ
  set w := slopeR u z with hw
  set Φ := logChord (ExpLaw.single q).law with hΦ
  set I := circInt q 1 with hI
  have hI2 : 2 ≤ I := two_le_circInt hq
  set en := energy w with hen
  have en0 : 0 ≤ en := energy_nonneg w
  set E := Real.pi ^ 2 / 2 * en with hE
  have E0 : 0 ≤ E := by positivity
  have hpi := Real.pi_lt_d2
  have hpi3 := Real.pi_gt_three
  have E5 : E ≤ 5 * en := mul_le_mul_of_nonneg_right (by nlinarith) en0
  set N := ((q : ℝ) + 1) * chordInt q (wulff u c) with hN
  have hN0 : 0 < N := mul_pos (by linarith) ((isBody_all hbd c).chordInt_pos q.2)
  set p : ι → ℝ := weight Φ u c with hpdef
  have hp1 : ∑ i, p i = 1 := by
    have h1 := (H.fderiv_one hP).self_of_nhds
    rw [clm_eq_sum] at h1
    simpa [hpdef, weight] using h1
  have hrate : ∀ i, rateSum q u b i c = N * p i := fun i => rateSum_eq q hbd hb hb1 hb0 i c
  -- the lower bound for the derivatives
  have hd := fun i => hasDerivAt_rateSum q hBM hP hb hb1 hb0 i (sqDiff z i)
  have k1 := le_sum_growth (z := z) hP hα hq hq3 hη hη2 hκ2 hκ1 hκ hlow hup hb hb1 hb0 hd
  have k2 := sum_le_curv q hBM hP hb hb1 hb0 z fun i W' h => (h.unique (hd i)).ge
  have k3 := k1.trans k2
  -- the upper bounds for the weights
  set U := (1 + 3 * η ^ 10 + 2 * η) * I with hU
  have U0 : 0 ≤ U := by positivity
  have n1 : N ≤ 2 * q * U * Real.pi := by
    have := sum_weight_le (f := fun _ => 1) (F := fun _ => 1) hP hα hq hq3 hη hη2 hκ2 hκ hlow hup hb hb1 hb0 (fun _ => zero_le_one)
      continuous_const (fun _ => rfl) (fun _ _ _ => le_rfl) fun _ => zero_le_one
    simp only [hrate, mul_one, ← Finset.mul_sum, hp1] at this
    simpa [hp0.le] using this
  set m := mean Z with hm
  have n2 : N * ∑ i, p i * (z i - m) ^ 2 ≤ 2 * q * U * (Real.pi * ((1 + 2 * η ^ 3) * vari Z + 4 * η ^ 3 * E)) := by
    have hZc := continuous_dir Z
    have := sum_weight_le (f := fun i => (z i - m) ^ 2) (F := fun φ => (1 + 2 * η ^ 3) * (Z (φ : Dir) - m) ^ 2 + 4 * η ^ 3 * E)
      hP hα hq hq3 hη hη2 hκ2 hκ hlow hup hb hb1 hb0 (fun _ => sq_nonneg _) (by fun_prop) (fun φ => by simp only [coe_add_pi])
      (fun i φ h => ?_) (fun φ => by positivity)
    · have iZ : IntegrableOn (fun φ : ℝ => (1 + 2 * η ^ 3) * (Z (φ : Dir) - m) ^ 2) (Ioc 0 Real.pi) :=
        ((by fun_prop : Continuous fun φ : ℝ => (1 + 2 * η ^ 3) * (Z (φ : Dir) - m) ^ 2).continuousOn.integrableOn_Icc
          (a := 0) (b := Real.pi)).mono_set Ioc_subset_Icc_self
      rw [integral_add iZ (integrable_const _), integral_const_mul, ← vari_eq] at this
      simp only [hrate, mul_assoc, ← Finset.mul_sum] at this ⊢
      refine this.trans (le_of_eq ?_)
      have e0 : ∫ _ in Ioc 0 Real.pi, 4 * (η ^ 3 * E) = Real.pi * (4 * (η ^ 3 * E)) := by
        simp [hp0.le]
      rw [e0]; ring
    · have h1 : (z i - Z (φ : Dir)) ^ 2 ≤ E * (4 * η ^ 6) := by
        have := sq_interpC_sub_le (u := u) (z := z) (α i) φ
        rw [hα, interpC_apply hu] at this
        exact this.trans (mul_le_mul_of_nonneg_left h E0)
      have h3 : η ^ 3 ≤ 1 / 27 := by
        have := pow_le_pow_left₀ hη.le hη2 3
        norm_num at this ⊢; exact this
      have y0 : 0 < η ^ 3 := by positivity
      have e6 : η ^ 6 = η ^ 3 * η ^ 3 := by ring
      rw [e6] at h1
      generalize η ^ 3 = y at *
      generalize Z (φ : Dir) = ζ at *
      have h4 : (z i - m) ^ 2 = (ζ - m) ^ 2 + 2 * (ζ - m) * (z i - ζ) + (z i - ζ) ^ 2 := by ring
      have h5 : 2 * (ζ - m) * (z i - ζ) ≤ 2 * y * (ζ - m) ^ 2 + 2 * y * E := by
        have a1 : 0 ≤ (2 * y * (ζ - m) - (z i - ζ)) ^ 2 := sq_nonneg _
        have a2 : 2 * y * (2 * (ζ - m) * (z i - ζ)) ≤ 2 * y * (2 * y * (ζ - m) ^ 2 + 2 * y * E) := by nlinarith
        exact le_of_mul_le_mul_left a2 (by positivity)
      have h6 : E * (4 * (y * y)) ≤ 2 * y * E := by nlinarith [mul_nonneg y0.le E0]
      rw [h4]; linarith
  have n3 := sum_sum_sqDiff_le hp1 z m
  have c0 : 0 ≤ curv Φ u c z := H.curv_nonneg hP z
  have q1 : (0 : ℝ) < q := by linarith
  -- everything together
  set J := ∫ t in (0 : ℝ)..(2 * Real.pi), circDist t ^ ((q : ℝ) - 3) * diffSq Z t with hJ
  have J0 : 0 ≤ J := intervalIntegral.integral_nonneg_of_ae_restrict (by positivity) (by
    refine (ae_restrict_mem measurableSet_Icc).mono fun t ht => ?_
    have : 0 ≤ circDist t := mul_nonneg two_pos.le (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1]) (by linarith [ht.2]))
    exact mul_nonneg (Real.rpow_nonneg this _) (diffSq_nonneg _ _))
  have J1 : J ≤ 2 * I * en := hR.kernel_int_le hq
  have t1 : N * (2 * curv Φ u c z + (q + 1) * ∑ i, ∑ j, p i * p j * sqDiff z i j) ≤
      4 * q * Real.pi * (U * (curv Φ u c z + (q + 1) * ((1 + 2 * η ^ 3) * vari Z + 4 * η ^ 3 * E))) := by
    have u1 := mul_le_mul_of_nonneg_right n1 (by positivity : 0 ≤ 2 * curv Φ u c z)
    have u2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left n3 hN0.le) (by linarith : 0 ≤ (q : ℝ) + 1)
    have u3 := mul_le_mul_of_nonneg_left n2 (by linarith : 0 ≤ 2 * ((q : ℝ) + 1))
    linarith
  have t2 := k3.trans t1
  have es : sqErr η w / (4 * η ^ 2) = Real.pi ^ 2 * en * η := by unfold sqErr; field_simp; ring
  rw [es] at t2
  have t3 : κ ^ 2 * (((q : ℝ) - 1) * (1 - η) * (I * (J / (2 * I)) - η * ((Real.pi + Real.pi ^ 3) * en)) +
      (1 - 2 * η ^ 10 - 2 * η) * I * en) ≤ U * (curv Φ u c z + (q + 1) * ((1 + 2 * η ^ 3) * vari Z + 4 * η ^ 3 * E)) := by
    refine le_of_mul_le_mul_left (le_trans (le_of_eq ?_) t2) (by positivity : 0 < 4 * q * Real.pi)
    have : I * (J / (2 * I)) = J / 2 := by field_simp
    rw [this]; ring
  have fin := near_disk_arith (K := (Real.pi + Real.pi ^ 3) * en) hq hq3 hη hη2 (pow_le_one₀ (by linarith) hκ1) hκ.le en0 (vari_nonneg Z) hR.vari_le
    (by positivity : 0 ≤ J / (2 * I)) (by rw [div_le_iff₀ (by linarith)]; linarith) E0 E5 (by positivity)
    (mul_le_mul_of_nonneg_right (by
      have : Real.pi ^ 3 ≤ 3.15 ^ 3 := pow_le_pow_left₀ hp0.le hpi.le 3
      norm_num at this ⊢; linarith) en0) hI2 c0 t3
  refine le_trans (le_of_eq ?_) fin
  rw [dirForm, ← hI, ← hen, ← hJ]; ring

end Polygon

end InverseConstants
