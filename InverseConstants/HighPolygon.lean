/-
Copyright (c) 2026 YK-math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: YK-math
-/
module

public import InverseConstants.FormMap
public import InverseConstants.LargeScaleCurv
public import InverseConstants.DegreeLower

@[expose] public section

/-!
# The second variation at exponents close to three

For a polygon whose area functional has a small second variation the second variation of the logarithmic chord integral of
exponent `3 - β` is at least `β` times the value of the rectangles, up to a small multiple of `β`.
-/

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace InverseConstants

variable {ι : Type} {α c y z : ι → ℝ} {i j : ι} {u : ι → Dir} {K A : Set Plane} {q s k κ β : ℝ}

lemma coef_first (h : Real.sin (α i - α j) ≠ 0) : coefP α c i j i = 1 ∧ coefQ α c i j i = 0 := by
  have := Real.exp_ne_zero (c i)
  simp only [coefP, coefQ, sub_self, Real.sin_zero, zero_mul, zero_div, and_true]
  field_simp

lemma coef_second (h : Real.sin (α i - α j) ≠ 0) : coefP α c i j j = 0 ∧ coefQ α c i j j = 1 := by
  have := Real.exp_ne_zero (c j)
  simp only [coefP, coefQ, sub_self, Real.sin_zero, zero_mul, zero_div, true_and]
  field_simp

lemma coef_swap (k : ι) :
    coefP α c j i k = coefQ α c i j k ∧ coefQ α c j i k = coefP α c i j k := by
  have e1 : Real.sin (α j - α i) = -Real.sin (α i - α j) := by rw [← Real.sin_neg, neg_sub]
  have e2 : Real.sin (α k - α i) = -Real.sin (α i - α k) := by rw [← Real.sin_neg, neg_sub]
  have e3 : Real.sin (α j - α k) = -Real.sin (α k - α j) := by rw [← Real.sin_neg, neg_sub]
  simp only [coefP, coefQ]
  constructor
  · rw [e1, e2, neg_mul, neg_mul, neg_div_neg_eq]
  · rw [e1, e3, neg_mul, neg_mul, neg_div_neg_eq]

/-- The forms of a polygon near a parallelogram. -/
lemma near_of_parallel (h : Real.sin (α i - α j) ≠ 0) (h2 : z i - z j = 2) (hi : ∀ k, z k ≤ z i) (hj : ∀ k, z j ≤ z k)
    (hs : 0 < s) (hs1 : 8 * s ≤ 1)
    (H : ∀ k, |coefP α c i j k| + |coefQ α c i j k| ≤ 1 + 8 * s ∧
      |z k - (z i + z j) / 2 - (|coefP α c i j k| - |coefQ α c i j k|)| ≤ 14 * s) :
    Near (coefP α c i j) (coefQ α c i j) (fun k => z k - (z i + z j) / 2) s where
  pos := hs
  small := hs1
  sum_le k := (H k).1
  vel k := (H k).2
  vel_le k := by have := hi k; have := hj k; rw [abs_le]; constructor <;> linarith
  first := ⟨i, (coef_first h).1, (coef_first h).2, by linarith⟩
  second := ⟨j, (coef_second h).1, (coef_second h).2, by linarith⟩

lemma edge_sq (h : Real.sin (α i - α j) ≠ 0) (hc : c j ≤ c i) :
    0 < edgeA α c i j ∧ 1 + edgeB α i j ^ 2 ≤ edgeA α c i j ^ 2 := by
  have hs := abs_pos.2 h
  have hi := Real.exp_pos (c i)
  have hj := Real.exp_pos (c j)
  refine ⟨by unfold edgeA; positivity, ?_⟩
  have hs2 : 0 < Real.sin (α i - α j) ^ 2 := by positivity
  have e1 : 1 + edgeB α i j ^ 2 = 1 / Real.sin (α i - α j) ^ 2 := by
    rw [edgeB, div_pow, neg_sq, sq_abs]
    field_simp
    linarith [Real.sin_sq_add_cos_sq (α i - α j)]
  have e2 : edgeA α c i j ^ 2 = (Real.exp (c i) / Real.exp (c j)) ^ 2 / Real.sin (α i - α j) ^ 2 := by
    rw [edgeA, div_pow, mul_pow, sq_abs, div_pow, div_div]
  rw [e1, e2]
  have : 1 ≤ Real.exp (c i) / Real.exp (c j) := by rw [le_div_iff₀ hj, one_mul]; exact Real.exp_le_exp.2 hc
  gcongr
  nlinarith

/-- The norm of the coordinates of two edges is comparable to the standard norm. -/
lemma frm_edge {a b M : ℝ} (ha : 0 < a) (h : 1 + b ^ 2 ≤ a ^ 2) (hM : 2 * a ≤ M) : Frm a b 1 (1 / 2) M where
  ha := ha
  hc := one_pos
  hm := by norm_num
  lo v := by
    rw [nrm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    simp only [Real.norm_eq_abs, sq_abs, qf]
    set x := v 0
    set w := v 1
    have key : a ^ 2 * (x ^ 2 + w ^ 2) ≤ (a ^ 2 + b ^ 2 + 1) * ((a * x + b * w) ^ 2 + (1 * w) ^ 2) := by
      nlinarith [sq_nonneg (a ^ 2 * x + a * b * w), sq_nonneg (a * b * x + (b ^ 2 + 1) * w)]
    have h0 : 0 ≤ (a * x + b * w) ^ 2 + (1 * w) ^ 2 := by positivity
    have h1 : a ^ 2 * (x ^ 2 + w ^ 2) ≤ a ^ 2 * (2 * ((a * x + b * w) ^ 2 + (1 * w) ^ 2)) := by nlinarith
    have h2 := le_of_mul_le_mul_left h1 (by positivity)
    linarith
  up v := by
    rw [nrm]
    refine Real.sqrt_le_iff.2 ⟨mul_nonneg (by linarith) (norm_nonneg _), ?_⟩
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, mul_pow, Real.sq_sqrt (by positivity)]
    simp only [Real.norm_eq_abs, sq_abs, qf]
    set x := v 0
    set w := v 1
    have h0 : 0 ≤ x ^ 2 + w ^ 2 := by positivity
    have h1 : (a * x + b * w) ^ 2 ≤ (a ^ 2 + b ^ 2) * (x ^ 2 + w ^ 2) := by nlinarith [sq_nonneg (a * w - b * x)]
    have h2 : (2 * a) ^ 2 ≤ M ^ 2 := by gcongr
    have h3 : a ^ 2 + b ^ 2 + 1 ≤ M ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h3 h0]

/-- The largest side ratio allowed by the ratio `κ` near the parallelograms. -/
noncomputable def sideBound (κ s : ℝ) : ℝ := √(κ⁻¹ ^ 2 * Real.exp (16 * s) - 1)

/-- The side ratio is controlled by the ratio of the support numbers. -/
lemma edgeA_le (hα : ∀ k, (α k : Dir) = u k) (h : Real.sin (α i - α j) ≠ 0) (hc : c j ≤ c i) (hK : IsBody (wulff u c))
    (hκ : 0 < κ) (hr : Round κ (wulff u c))
    (H : ∀ k, |coefP α c i j k| + |coefQ α c i j k| ≤ 1 + 8 * s) : edgeA α c i j ≤ sideBound κ s := by
  obtain ⟨ha, -⟩ := edge_sq h hc
  set a := edgeA α c i j with hae
  set b := edgeB α i j with hbe
  obtain ⟨σ, hσ, hσb⟩ : ∃ σ : ℝ, σ ^ 2 = 1 ∧ 0 ≤ b * σ := by
    rcases le_total 0 b with hb | hb
    · exact ⟨1, by norm_num, by linarith⟩
    · exact ⟨-1, by norm_num, by linarith⟩
  have hσ1 : |σ| = 1 := by rw [← sq_eq_sq₀ (abs_nonneg _) zero_le_one, sq_abs, hσ]; norm_num
  set r := Real.exp (-(8 * s)) with hre
  have hr0 : 0 < r := Real.exp_pos _
  have hE := Real.exp_pos (c j)
  have hsurj : Function.Surjective (formMap α c i j) := by
    have hu : IsUnit (formMap α c i j) := (LinearMap.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 (det_formMap h))
    exact ((Module.End.isUnit_iff _).1 hu).2
  obtain ⟨x, hx⟩ := hsurj !₂[r, r * σ]
  have hxK : x ∈ wulff u c := by
    have e := wulff_eq_preimage (c := c) (y := fun _ => 0) hα h 0
    simp only [mul_zero, add_zero, Real.exp_zero] at e
    rw [e]
    intro k
    rw [hx]
    change |coefP α c i j k * r + coefQ α c i j k * (r * σ)| ≤ 1
    calc _ ≤ |coefP α c i j k * r| + |coefQ α c i j k * (r * σ)| := abs_add_le _ _
      _ = (|coefP α c i j k| + |coefQ α c i j k|) * r := by rw [abs_mul, abs_mul, abs_mul, hσ1, abs_of_pos hr0]; ring
      _ ≤ (1 + 8 * s) * r := mul_le_mul_of_nonneg_right (H k) hr0.le
      _ ≤ Real.exp (8 * s) * r := by gcongr; linarith [Real.add_one_le_exp (8 * s)]
      _ = 1 := by rw [hre, ← Real.exp_add]; simp
  have hn : Real.exp (c j) * (r * √(a ^ 2 + 1)) ≤ ‖x‖ := by
    rw [norm_eq_nrm (c := c) h x, hx, ← hae, ← hbe]
    refine mul_le_mul_of_nonneg_left ?_ hE.le
    rw [nrm]
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    change _ ≤ (a * r + b * (r * σ)) ^ 2 + (1 * (r * σ)) ^ 2
    have e : (a * r + b * (r * σ)) ^ 2 + (1 * (r * σ)) ^ 2 = r ^ 2 * (a ^ 2 + 2 * a * (b * σ) + (b * σ) ^ 2 + σ ^ 2) := by ring
    rw [e, hσ]
    have : 0 ≤ 2 * a * (b * σ) := by positivity
    exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (b * σ)]) (by positivity)
  obtain ⟨θ, hθ⟩ := exists_proj_eq_norm x
  have h1 := hK.proj_le_supp hxK θ
  rw [hθ] at h1
  have h2 := (hr θ (u j)).trans (supp_wulff_le hK j)
  have h3 : κ * (Real.exp (c j) * (r * √(a ^ 2 + 1))) ≤ Real.exp (c j) := (mul_le_mul_of_nonneg_left (hn.trans h1) hκ.le).trans h2
  have h4 : κ * r * √(a ^ 2 + 1) ≤ 1 := by
    refine le_of_mul_le_mul_left ?_ hE
    linarith
  have h5 : √(a ^ 2 + 1) ≤ κ⁻¹ * Real.exp (8 * s) := by
    have hg : κ⁻¹ * Real.exp (8 * s) * (κ * r) = 1 := by
      rw [show κ⁻¹ * Real.exp (8 * s) * (κ * r) = (κ⁻¹ * κ) * (Real.exp (8 * s) * r) by ring, inv_mul_cancel₀ hκ.ne', hre, ← Real.exp_add]; simp
    refine le_of_mul_le_mul_left ?_ (mul_pos hκ hr0)
    rw [mul_comm (κ * r) (κ⁻¹ * _), hg]; exact h4
  have h6 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h5 2
  rw [Real.sq_sqrt (by positivity), mul_pow, ← Real.exp_natCast_mul] at h6
  refine Real.le_sqrt_of_sq_le ?_
  have : ((2 : ℕ) : ℝ) * (8 * s) = 16 * s := by push_cast; ring
  rw [this] at h6
  linarith

lemma sideBound_le (hk : 0 < k) (hkκ : k ≤ κ) (hs : 64 * s ≤ 5) : sideBound κ s ≤ 2 / k := by
  have hκ := hk.trans_le hkκ
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have h1 : Real.exp (16 * s) ≤ 4 := by
    have : Real.exp (16 * s) ≤ Real.exp (5 / 4) := Real.exp_le_exp.2 (by linarith)
    have h2 : Real.exp (5 / 4) ^ 4 ≤ 4 ^ 4 := by
      rw [← Real.exp_natCast_mul, show ((4 : ℕ) : ℝ) * (5 / 4) = (5 : ℕ) * 1 by norm_num, Real.exp_natCast_mul]
      calc _ ≤ (2.7182818286 : ℝ) ^ 5 := by gcongr; exact Real.exp_one_lt_d9.le
        _ ≤ _ := by norm_num
    exact this.trans (le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) h2)
  have h2 : κ⁻¹ ≤ k⁻¹ := by gcongr
  calc _ ≤ κ⁻¹ ^ 2 * Real.exp (16 * s) := by linarith
    _ ≤ k⁻¹ ^ 2 * 4 := by gcongr
    _ = _ := by rw [div_pow]; field_simp; norm_num

lemma norm_le_four {p q y : ι → ℝ} (H : Near p q y s) {t : ℝ} (ht : |t| ≤ 1 / 2) :
    ∀ x ∈ pcell p q fun k => Real.exp (t * y k), ‖x‖ ≤ 4 := fun x hx => by
  obtain ⟨i, h1, h2, h3⟩ := H.first
  obtain ⟨j, g1, g2, g3⟩ := H.second
  have a1 := hx i
  have a2 := hx j
  simp only [h1, h2, h3, g1, g2, g3, one_mul, zero_mul, add_zero, zero_add, mul_one] at a1 a2
  have e : ∀ r : ℝ, r ≤ 1 / 2 → Real.exp r ≤ 2 := fun r hr => by
    refine (Real.exp_le_exp.2 hr).trans (le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) ?_)
    rw [← Real.exp_natCast_mul, show ((2 : ℕ) : ℝ) * (1 / 2) = 1 by norm_num]
    linarith [Real.exp_one_lt_d9]
  have b1 := a1.trans (e t ((le_abs_self t).trans ht))
  have b2 := a2.trans (e (t * -1) (by rw [mul_neg_one]; exact (neg_le_abs t).trans ht))
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
  simp only [Real.norm_eq_abs]
  nlinarith [abs_nonneg (x 0), abs_nonneg (x 1)]

variable [Fintype ι]

/-- The second variation as the limit of the symmetric differences in the coordinates of two edges. -/
lemma tendsto_cell {Φ : Set Plane → ℝ} {η : Set Plane → Measure Dir} (L : LogFunctional Φ η) (hP : IsPolygon u c)
    (z : ι → ℝ) (a : ℝ) {F : Set Plane → ℝ} {w C : ℝ}
    (hF : ∀ t : ℝ, |t| ≤ 1 / 2 → w * Φ (wulff u fun k => c k + t * (z k - a)) =
      C + F (pcell (coefP α c i j) (coefQ α c i j) fun k => Real.exp (t * (z k - a)))) :
    Tendsto (fun t : ℝ => (F (pcell (coefP α c i j) (coefQ α c i j) fun k => Real.exp (t * (z k - a))) +
        F (pcell (coefP α c i j) (coefQ α c i j) fun k => Real.exp (-t * (z k - a))) -
        2 * F (pcell (coefP α c i j) (coefQ α c i j) fun _ => 1)) / t ^ 2) (𝓝[>] 0) (𝓝 (-(w * curv Φ u c z))) := by
  have h1 := (L.tendsto_curv_symm hP fun k => z k - a).const_mul (-w)
  rw [L.curv_sub_const hP, neg_mul] at h1
  refine h1.congr' ?_
  have hm : Ioo (0 : ℝ) (1 / 2) ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT (by norm_num)
  filter_upwards [hm] with t ht
  have e1 := hF t (by rw [abs_of_pos ht.1]; exact ht.2.le)
  have e2 := hF (-t) (by rw [abs_neg, abs_of_pos ht.1]; exact ht.2.le)
  have e0 := hF 0 (by norm_num)
  simp only [zero_mul, add_zero, Real.exp_zero] at e0
  simp only [neg_mul, ← sub_eq_add_neg] at e2 ⊢
  rw [← mul_neg, ← neg_div, ← mul_div_assoc]
  congr 1
  linear_combination e1 + e2 - 2 * e0

variable [DecidableEq ι]

/-- The second variation in the coordinates of two edges, for the right order of the edges. -/
lemma exists_high_aux (hBM : ∀ q ∈ Icc (1 : ℝ) 3, LogBrunnMinkowski q) (hk : 0 < k) (hk1 : k ≤ 1) :
    ∃ C, 0 ≤ C ∧ ∀ {ι : Type} [Fintype ι] {α c z : ι → ℝ} {i j : ι} {u : ι → Dir} {s κ β : ℝ} (q : Icc (1 : ℝ) 3),
      (q : ℝ) = 3 - β → IsPolygon u c → (∀ k, (α k : Dir) = u k) → Real.sin (α i - α j) ≠ 0 → c j ≤ c i →
      Round κ (wulff u c) → k ≤ κ → Near (coefP α c i j) (coefQ α c i j) (fun k => z k - (z i + z j) / 2) s →
      64 * s ≤ 5 → 0 < β → β ≤ 1 / 2 → 2 * curv areaFun u c z ≤ s →
      β * (dPlus (sideBound κ s) - C * (s + β)) ≤ curv (logChord (ExpLaw.single q).law) u c z := by
  have hD : 1 ≤ 16 * (4 / k) := by
    have : 1 ≤ 4 / k := by rw [le_div_iff₀ hk]; linarith
    linarith
  obtain ⟨C, hC, h⟩ := exists_energy_second (m := 1 / 2) (M := 4 / k) (D := 16 * (4 / k)) (by norm_num)
    (by rw [le_div_iff₀ hk]; linarith) hD le_rfl
  refine ⟨C / 4, by positivity, ?_⟩
  intro ι _ α c z i j u s κ β q hq hP hα hij hc hr hkκ N hs hβ hβ1 hA
  classical
  have hκ := hk.trans_le hkκ
  have L := logFunctional_logChord (ExpLaw.single q) hBM
  have LA := logFunctional_logChord (ExpLaw.single expOne) hBM
  obtain ⟨ha, hab⟩ := edge_sq (c := c) hij hc
  have hle := edgeA_le hα hij hc hP.isBody hκ hr N.sum_le
  have F : Frm (edgeA α c i j) (edgeB α i j) 1 (1 / 2) (4 / k) := frm_edge ha hab (by
    have := hle.trans (sideBound_le hk hkκ hs)
    calc _ ≤ 2 * (2 / k) := by linarith
      _ = _ := by ring)
  have hJ := formJac_pos (c := c) hij
  have mc : ∀ t : ℝ, MeasurableSet (pcell (coefP α c i j) (coefQ α c i j) fun k => Real.exp (t * (z k - (z i + z j) / 2))) :=
    fun t => (isClosed_cell _ _ _).measurableSet
  have l1 := tendsto_cell L hP z ((z i + z j) / 2) (w := 4 - β)
    (C := Real.log ((3 - β) * (2 - β) / 2 * (Real.exp (c j) ^ (-β) * formJac α c i j ^ 2)))
    (F := fun A => Real.log (cellEnergy β (16 * (4 / k)) (edgeA α c i j) (edgeB α i j) 1 A)) fun t ht => by
      have hB := isBody_all hP.bounded fun k => c k + t * (z k - (z i + z j) / 2)
      have e := chordInt_formMap hij F hD le_rfl hβ hβ1 hB (mc t) (norm_le_four N ht)
        (wulff_eq_preimage (y := fun k => z k - (z i + z j) / 2) hα hij t)
      have p := hB.chordInt_pos q.2
      have c0 : 0 < (3 - β) * (2 - β) / 2 * (Real.exp (c j) ^ (-β) * formJac α c i j ^ 2) := by
        have : 0 < 3 - β := by linarith
        have : 0 < 2 - β := by linarith
        positivity
      rw [logChord_single, hq]
      rw [hq] at p
      rw [e] at p ⊢
      rw [Real.log_mul c0.ne' (pos_of_mul_pos_right p c0.le).ne']
      have : 4 - β ≠ 0 := by linarith
      rw [show 3 - β + 1 = 4 - β by ring, mul_div_cancel₀ _ this]
  have l2 := tendsto_cell LA hP z ((z i + z j) / 2) (w := 2)
    (C := Real.log (Real.pi * formJac α c i j)) (F := fun A => Real.log (volume.real A)) fun t ht => by
      have hB := isBody_all hP.bounded fun k => c k + t * (z k - (z i + z j) / 2)
      have p := hB.chordInt_pos (q := 1) (by norm_num)
      have e : chordInt 1 (wulff u fun k => c k + t * (z k - (z i + z j) / 2)) = Real.pi * formJac α c i j *
          volume.real (pcell (coefP α c i j) (coefQ α c i j) fun k => Real.exp (t * (z k - (z i + z j) / 2))) := by
        rw [hB.chordInt_one, mul_assoc, ← volume_formMap hij (mc t),
          ← wulff_eq_preimage (y := fun k => z k - (z i + z j) / 2) hα hij t]; rfl
      have c0 : 0 < Real.pi * formJac α c i j := mul_pos Real.pi_pos hJ
      have o : (expOne : ℝ) = 1 := rfl
      rw [logChord_single, o]
      rw [e] at p ⊢
      rw [Real.log_mul c0.ne' (pos_of_mul_pos_right p c0.le).ne']; ring
  have h0 := L.curv_nonneg hP z
  have h0' := LA.curv_nonneg hP z
  have R := h inferInstance N hs F hβ hβ1 (by simpa using hab) (by simpa using hle) l1 l2 (by linarith) hA
  nlinarith

omit [DecidableEq ι] in
/-- **The second variation at exponents close to three.** -/
theorem exists_high_polygon (hBM : ∀ q ∈ Icc (1 : ℝ) 3, LogBrunnMinkowski q) (hk : 0 < k) (hk1 : k ≤ 1) :
    ∃ C, 0 ≤ C ∧ ∀ {ι : Type} [Fintype ι] {c z : ι → ℝ} {u : ι → Dir} {s κ β : ℝ} (q : Icc (1 : ℝ) 3),
      (q : ℝ) = 3 - β → IsPolygon u c → Round κ (wulff u c) → k ≤ κ → halfOsc z = 1 → 0 < s →
      √(2 * curv areaFun u c z) ≤ s → 64 * s ≤ 5 → 0 < β → β ≤ 1 / 2 →
      β * (dPlus (sideBound κ s) - C * (s + β)) ≤ curv (logChord (ExpLaw.single q).law) u c z := by
  classical
  obtain ⟨C, hC, h⟩ := exists_high_aux hBM hk hk1
  refine ⟨C, hC, ?_⟩
  intro ι _ c z u s κ β q hq hP hr hkκ hz hs hsA hs1 hβ hβ1
  choose α hα using fun k => QuotientAddGroup.mk_surjective (u k)
  have hα' : ∀ k, (α k : Dir) = u k := hα
  have LA := logFunctional_logChord (ExpLaw.single expOne) hBM
  have L := logFunctional_logChord (ExpLaw.single q) hBM
  have h0' := LA.curv_nonneg hP z
  have hA : 2 * curv areaFun u c z ≤ s := by
    have := (Real.sqrt_le_left hs.le).1 hsA
    nlinarith
  obtain ⟨i, j, hij, h2, hi, hj, H⟩ := exists_parallel hBM hP hα' hz hsA (by linarith)
  rcases le_total (c j) (c i) with hc | hc
  · exact h q hq hP hα' hij hc hr hkκ (near_of_parallel hij h2 hi hj hs (by linarith) fun k => (H k).2) hs1 hβ hβ1 hA
  · have hji : Real.sin (α j - α i) ≠ 0 := by rw [← neg_sub, Real.sin_neg]; exact neg_ne_zero.2 hij
    have en : ∀ {Φ : Set Plane → ℝ} {η : Set Plane → Measure Dir}, LogFunctional Φ η →
        curv Φ u c (fun k => -z k) = curv Φ u c z := fun L => by
      rw [L.curv_eq hP, L.curv_eq hP, show (fun k => -z k) = -z from rfl, Matrix.mulVec_neg, neg_dotProduct_neg]
    have N := near_of_parallel (z := fun k => -z k) (c := c) hji (by linarith) (fun k => neg_le_neg (hj k)) (fun k => neg_le_neg (hi k)) hs
      (by linarith) fun k => by
        obtain ⟨-, a1, a2⟩ := H k
        rw [(coef_swap (i := i) (j := j) k).1, (coef_swap (i := i) (j := j) k).2]
        refine ⟨by linarith, ?_⟩
        rw [← abs_neg]
        convert a2 using 2; ring
    have := h q hq hP hα' hji hc hr hkκ N hs1 hβ hβ1 (by rw [en LA]; exact hA)
    rwa [en L] at this

end InverseConstants
