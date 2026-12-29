module

public import InverseConstants.OneExponentUpper

@[expose] public section

/-!
# The upper bound for a law of the exponent: conclusion
-/

open Set Filter Topology MeasureTheory
open scoped ENNReal Pointwise

namespace InverseConstants

variable {K L : Set Plane} {q r R s t κ : ℝ}

/-- The average of `(q - 1) (3 - q)` over a law of the exponent. -/
noncomputable def endDefect (P : ExpLaw) : ℝ := ∫ q, (q - 1) * (3 - q) ∂P.law

lemma integrable_endDefect (P : ExpLaw) : Integrable (fun q : ℝ => (q - 1) * (3 - q)) P.law :=
  integrable_of_continuousOn P.mem (by fun_prop)

lemma endDefect_nonneg (P : ExpLaw) : 0 ≤ endDefect P :=
  integral_nonneg_of_ae (P.mem.mono fun _ hq => mul_nonneg (sub_nonneg.2 hq.1) (sub_nonneg.2 hq.2))

lemma endDefect_single (q : Icc (1 : ℝ) 3) : endDefect (ExpLaw.single q) = ((q : ℝ) - 1) * (3 - q) := integral_dirac _ _

lemma diskValue_le (P : ExpLaw) : diskValue P ≤ 4 := by
  have hP := P.isDiskSeq
  have h0 : ∀ i, 0 ≤ (P.diskC (4 * i + 2))⁻¹ := fun i => (inv_pos.2 (hP.pos i)).le
  have h1 := hP.summable.le_tsum 0 fun i _ => h0 i
  have h2 : P.diskC (4 * 0 + 2) ≤ 8 := by have := (hP 0).2; norm_num at this ⊢; exact this
  have h3 : (8 : ℝ)⁻¹ ≤ (P.diskC (4 * 0 + 2))⁻¹ := inv_anti₀ (hP.pos 0) h2
  rw [diskValue]
  calc _ ≤ ((4 : ℝ)⁻¹)⁻¹ := inv_anti₀ (by norm_num) (by linarith)
    _ = 4 := by norm_num

/-- The deficit of the two stretched images. -/
lemma exists_deficit_stretched_le : ∃ C, 0 ≤ C ∧ ∀ (q : Icc (1 : ℝ) 3) (t : ℝ), 0 < t → t ≤ 1 / 40 →
    deficit (logChord (ExpLaw.single q).law) (stretched t (cutSquare (2 - 8 * t))) (stretched (-t) (cutSquare (2 - 8 * t))) ≤
      C * t ^ 2 * (t + ((q : ℝ) - 1) * (3 - q)) := by
  obtain ⟨C, hC, h⟩ := exists_stretch_second (r := 1) (R := 2) one_pos one_le_two
  refine ⟨16 / Real.pi * (15360 * Real.pi + C), by have := Real.pi_pos; positivity, fun q t ht ht1 => ?_⟩
  have hpi := Real.pi_pos
  set s := 2 - 8 * t with hs
  have hs1 : 1 ≤ s := by rw [hs]; linarith
  have hs0 : 0 < s := by linarith
  have hM := isBody_cutSquare hs0
  have hK := isBody_stretched hM t
  have hL := isBody_stretched hM (-t)
  have hB : Metric.closedBall 0 1 ⊆ cutSquare s := closedBall_subset_cutSquare hs1 (by rw [hs]; nlinarith)
  have hq0 : (0 : ℝ) < q := by linarith [q.2.1]
  have ht2 : |t| ≤ 1 / 2 := by rw [abs_of_pos ht]; linarith
  set I := chordInt q (stretched t (cutSquare s)) with hI
  have hIL : chordInt q (stretched (-t) (cutSquare s)) = I := chordInt_stretched_neg hs0 t q.2.1
  have h1 := h (cutSquare s) q t hM hB (fun x hx => cutSquare_norm_le hx) q.2.1 q.2.2 ht2
  rw [hIL] at h1
  obtain ⟨b1, b2⟩ := cutBound_bounds ht.le (by linarith) hs
  set W := wulff id (interp (logSupp (stretched t (cutSquare s))) (logSupp (stretched (-t) (cutSquare s))) (1 / 2)) with hW
  have hWb : IsBody W := isBody_interp hK hL _
  have hM' := isBody_cutSquare (hs0.trans_le b1)
  have h2 : chordInt q W ≤ chordInt q (cutSquare (cutBound s t)) :=
    chordInt_mono hWb.measurableSet hM'.measurableSet (midpoint_subset hs1 ht.le) hq0 two_pos.le fun x hx => cutSquare_norm_le hx
  have h3 := hM.chordInt_sub_le hM' (cutSquare_mono b1) q.2 (R := 2) (by norm_num) fun x hx => cutSquare_norm_le hx
  have h4 := volume_cutSquare_sub_le b1 (by rw [hs]; linarith) hs0
  have h5 : 4 * (2 - s) * (cutBound s t - s) ≤ 320 * t ^ 3 := by
    have : 4 * (2 - s) = 32 * t := by rw [hs]; ring
    rw [this]
    calc 32 * t * (cutBound s t - s) ≤ 32 * t * (10 * t ^ 2) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by ring
  have h6 : chordInt q W ≤ chordInt q (cutSquare s) + 15360 * Real.pi * t ^ 3 := by
    have : 3 * (2 * (2 : ℝ)) ^ 2 * Real.pi * ((volume (cutSquare (cutBound s t))).toReal - (volume (cutSquare s)).toReal) ≤
        3 * (2 * (2 : ℝ)) ^ 2 * Real.pi * (320 * t ^ 3) := mul_le_mul_of_nonneg_left (h4.trans h5) (by positivity)
    nlinarith
  set lam := ((q : ℝ) - 1) * (3 - q) with hlam
  have hlam0 : 0 ≤ lam := mul_nonneg (sub_nonneg.2 q.2.1) (sub_nonneg.2 q.2.2)
  have h7 : chordInt q W - I ≤ (15360 * Real.pi + C) * t ^ 2 * (t + lam) := by
    have a1 : 0 ≤ C * t ^ 3 := by positivity
    have a2 : 0 ≤ Real.pi * t ^ 2 * lam := by positivity
    have a3 : 0 ≤ C * lam * t ^ 2 := by positivity
    nlinarith
  have h8 : Real.pi / 16 ≤ I := by
    have hb : Metric.closedBall 0 (2 * (1 / 4 : ℝ)) ⊆ stretched t (cutSquare s) := by
      refine Subset.trans (Metric.closedBall_subset_closedBall ?_) (closedBall_subset_stretched hB t)
      rw [abs_of_pos ht]; linarith [Real.add_one_le_exp (-t)]
    have a := le_chordInt hK.measurableSet hq0 (R := 4) (by norm_num) (fun x hx => ?_) (by norm_num) hb
    · refine le_trans ?_ a
      have : (1 / 8 : ℝ) ≤ (2 * (1 / 4)) ^ (q : ℝ) := by
        calc (1 / 8 : ℝ) = (2 * (1 / 4)) ^ (3 : ℝ) := by norm_num
          _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) q.2.2
      nlinarith
    · have a1 := norm_stretch_le t (stretch (-t) x)
      rw [stretch_stretch_neg, abs_of_pos ht] at a1
      have a2 := cutSquare_norm_le hx
      have a3 : Real.exp t ≤ 2 := by
        have := exp_two_abs_sub_one_le ht2
        rw [abs_of_pos ht] at this
        have : Real.exp t ≤ Real.exp (2 * t) := Real.exp_le_exp.2 (by linarith)
        linarith
      nlinarith [norm_nonneg (stretch (-t) x), Real.exp_pos t]
  have hI0 : 0 < I := by linarith [div_pos hpi (by norm_num : (0 : ℝ) < 16)]
  have hW0 : 0 < chordInt q W := hWb.chordInt_pos q.2
  have hr0 : 0 ≤ (15360 * Real.pi + C) * t ^ 2 * (t + lam) := by positivity
  have h9 : Real.log (chordInt q W) - Real.log I ≤ 16 / Real.pi * ((15360 * Real.pi + C) * t ^ 2 * (t + lam)) := by
    rw [← Real.log_div hW0.ne' hI0.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos hW0 hI0)).trans ?_
    rw [div_sub_one hI0.ne', div_le_iff₀ hI0]
    refine h7.trans ?_
    have : 1 ≤ 16 / Real.pi * I := by rw [div_mul_eq_mul_div, le_div_iff₀ hpi]; linarith
    calc _ ≤ (15360 * Real.pi + C) * t ^ 2 * (t + lam) * (16 / Real.pi * I) := le_mul_of_one_le_right hr0 this
      _ = _ := by ring
  rw [deficit, logChord_single, logChord_single, logChord_single, ← hW, ← hI, hIL]
  have e : Real.log (chordInt q W) / ((q : ℝ) + 1) - (Real.log I / ((q : ℝ) + 1) + Real.log I / ((q : ℝ) + 1)) / 2 =
      (Real.log (chordInt q W) - Real.log I) / ((q : ℝ) + 1) := by ring
  rw [e, div_le_iff₀ (by linarith)]
  have h10 : 0 ≤ 16 / Real.pi * ((15360 * Real.pi + C) * t ^ 2 * (t + lam)) := by positivity
  calc _ ≤ 16 / Real.pi * ((15360 * Real.pi + C) * t ^ 2 * (t + lam)) := h9
    _ ≤ 16 / Real.pi * ((15360 * Real.pi + C) * t ^ 2 * (t + lam)) * ((q : ℝ) + 1) := le_mul_of_one_le_right h10 (by linarith)
    _ = _ := by ring

section BrunnMinkowski

variable (hBM : ∀ q ∈ Icc (1 : ℝ) 3, LogBrunnMinkowski q)
include hBM

lemma exists_bestConst_near_le : ∃ C, 0 ≤ C ∧ ∀ (P : ExpLaw) (t κ : ℝ), 0 < t → t ≤ 1 / 40 → 0 ≤ κ → κ < 1 → κ ≤ 1 / √2 + t →
    bestConst P κ ≤ C * (t + endDefect P) := by
  obtain ⟨C, hC, h⟩ := exists_deficit_stretched_le
  refine ⟨2 * C, by positivity, fun P t κ ht ht1 hκ hκ1 hκt => ?_⟩
  have hs1 : 1 ≤ 2 - 8 * t := by linarith
  have hM := isBody_cutSquare (by linarith : 0 < 2 - 8 * t)
  have hK := isBody_stretched hM t
  have hL := isBody_stretched hM (-t)
  have hd := le_logDist_stretched hs1 t
  have hA : Admissible κ (stretched t (cutSquare (2 - 8 * t))) (stretched (-t) (cutSquare (2 - 8 * t))) :=
    ⟨hK, hL, round_stretched ht ht1 rfl (abs_of_pos ht) hκ hκt,
      round_stretched ht ht1 rfl (by rw [abs_neg, abs_of_pos ht]) hκ hκt, by linarith⟩
  have h1 := bestConst_mul_le hBM P hκ hκ1 hA
  rw [deficit_logChord P hK hL] at h1
  have h2 : ∫ q, deficit (logChord (ExpLaw.single (expProj q)).law) (stretched t (cutSquare (2 - 8 * t)))
      (stretched (-t) (cutSquare (2 - 8 * t))) ∂P.law ≤ ∫ q, C * t ^ 2 * (t + (q - 1) * (3 - q)) ∂P.law :=
    integral_mono_ae (integrable_deficit P hK hL) (((integrable_const _).add (integrable_endDefect P)).const_mul _)
      (P.mem.mono fun q hq => by
        have := h (expProj q) t ht ht1
        rwa [expProj_eq hq] at this)
  have h3 : ∫ q, C * t ^ 2 * (t + (q - 1) * (3 - q)) ∂P.law = C * t ^ 2 * (t + endDefect P) := by
    rw [integral_const_mul, integral_add (integrable_const _) (integrable_endDefect P)]
    simp [endDefect]
  rw [h3] at h2
  have h4 : bestConst P κ * (2 * t) ^ 2 ≤ bestConst P κ * logDist (stretched t (cutSquare (2 - 8 * t)))
      (stretched (-t) (cutSquare (2 - 8 * t))) ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hd 2) (bestConst_nonneg hBM P hκ hκ1)
  have h5 : bestConst P κ * (4 * t ^ 2) ≤ 2 * C * (t + endDefect P) * (4 * t ^ 2) := by linarith
  exact le_of_mul_le_mul_right h5 (by positivity)

/-- **The upper bound.** The best constant of a law of the exponent is at most a multiple of `(κ - 1 / √2)₊ + ∫ (q - 1) (3 - q) dν`, with
one constant for all laws and all ratios. -/
theorem exists_bestConst_le : ∃ C, 0 < C ∧ ∀ (P : ExpLaw) (κ : ℝ), 0 ≤ κ → κ < 1 →
    bestConst P κ ≤ C * (max (κ - 1 / √2) 0 + endDefect P) := by
  obtain ⟨C, hC, h⟩ := exists_bestConst_near_le hBM
  refine ⟨C + 160, by positivity, fun P κ hκ hκ1 => ?_⟩
  have hd := endDefect_nonneg P
  rcases le_or_gt κ (1 / √2) with h1 | h1
  · rw [max_eq_right (by linarith), zero_add]
    have h2 : bestConst P κ ≤ C * endDefect P := by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      set t := min (1 / 40) (ε / (C + 1)) with ht
      have ht0 : 0 < t := by positivity
      have h3 := h P t κ ht0 (min_le_left _ _) hκ hκ1 (by linarith)
      have h4 : C * t ≤ ε := by
        have : t ≤ ε / (C + 1) := min_le_right _ _
        rw [le_div_iff₀ (by positivity)] at this
        nlinarith
      linarith
    nlinarith
  · rw [max_eq_left (by linarith)]
    rcases le_total (κ - 1 / √2) (1 / 40) with h2 | h2
    · have := h P (κ - 1 / √2) κ (by linarith) h2 hκ hκ1 (by linarith)
      nlinarith
    · have := (bestConst_le_diskValue hBM P hκ hκ1).trans (diskValue_le P)
      nlinarith [mul_nonneg hC (by linarith : 0 ≤ κ - 1 / √2), mul_nonneg hC hd]

end BrunnMinkowski

end InverseConstants
