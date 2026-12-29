module

public import InverseConstants.CutSquare
public import InverseConstants.NearDiskLimit

@[expose] public section

/-!
# The upper bound for a law of the exponent

The best constant is at most a multiple of `(κ - 1 / √2)₊ + ∫ (q - 1) (3 - q) dν`. Close to the critical ratio the pairs are the two
stretched images of the square with cut corners.
-/

open Set Filter Topology MeasureTheory
open scoped ENNReal Pointwise

namespace InverseConstants

variable {K L : Set Plane} {q r R s s' t κ : ℝ}

lemma mem_stretched {x : Plane} : x ∈ stretched t K ↔ stretch (-t) x ∈ K := Iff.rfl

lemma stretched_cutSquare_coord {x : Plane} (hx : x ∈ stretched t (cutSquare s)) :
    |x 0| ≤ Real.exp t ∧ |x 1| ≤ Real.exp (-t) := by
  obtain ⟨h1, h2, -, -⟩ := hx
  rw [stretch_zero_apply, abs_mul, abs_of_pos (Real.exp_pos _)] at h1
  rw [stretch_one_apply, neg_neg, abs_mul, abs_of_pos (Real.exp_pos _)] at h2
  have e : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
  have p1 := Real.exp_pos t
  have p2 := Real.exp_pos (-t)
  constructor
  · calc |x 0| = Real.exp t * (Real.exp (-t) * |x 0|) := by rw [← mul_assoc, e, one_mul]
      _ ≤ Real.exp t * 1 := mul_le_mul_of_nonneg_left h1 p1.le
      _ = _ := mul_one _
  · calc |x 1| = Real.exp (-t) * (Real.exp t * |x 1|) := by rw [← mul_assoc, mul_comm (Real.exp (-t)), e, one_mul]
      _ ≤ Real.exp (-t) * 1 := mul_le_mul_of_nonneg_left h2 p2.le
      _ = _ := mul_one _

lemma supp_stretched_zero (hs : 1 ≤ s) (t : ℝ) : supp (stretched t (cutSquare s)) ((0 : ℝ) : Dir) = Real.exp t := by
  have hK := isBody_stretched (isBody_cutSquare (by linarith : 0 < s)) t
  refine le_antisymm (hK.supp_le fun x hx => ?_) ?_
  · rw [proj_coe]; simpa using (stretched_cutSquare_coord hx).1
  · have hx : (!₂[Real.exp t, 0] : Plane) ∈ stretched t (cutSquare s) := by
      have e : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [e, hs]
    refine le_trans ?_ (hK.proj_le_supp hx _)
    rw [proj_coe]; simp

lemma supp_stretched_half (hs : 1 ≤ s) (t : ℝ) :
    supp (stretched t (cutSquare s)) ((Real.pi / 2 : ℝ) : Dir) = Real.exp (-t) := by
  have hK := isBody_stretched (isBody_cutSquare (by linarith : 0 < s)) t
  refine le_antisymm (hK.supp_le fun x hx => ?_) ?_
  · rw [proj_coe]; simpa using (stretched_cutSquare_coord hx).2
  · have hx : (!₂[0, Real.exp (-t)] : Plane) ∈ stretched t (cutSquare s) := by
      have e : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [e, hs]
    refine le_trans ?_ (hK.proj_le_supp hx _)
    rw [proj_coe]; simp

/-- The bound of `|x ± y|` on both stretched images. -/
noncomputable def cutBound (s t : ℝ) : ℝ := Real.exp (-t) * s + (Real.exp t - Real.exp (-t))

lemma cutBound_bounds (ht : 0 ≤ t) (ht1 : t ≤ 1 / 2) (hs : s = 2 - 8 * t) : s ≤ cutBound s t ∧ cutBound s t ≤ s + 10 * t ^ 2 := by
  have h1 : 1 - Real.exp (-t) ≤ t := by linarith [Real.add_one_le_exp (-t)]
  have h2 : 0 ≤ 1 - Real.exp (-t) := by have := Real.exp_le_one_iff.2 (neg_nonpos.2 ht); linarith
  have h3 := cosh_sub_one_le (t := t / 2) (by rw [abs_of_nonneg (by linarith)]; linarith)
  have h4 := Real.one_le_cosh (2 * (t / 2))
  rw [show 2 * (t / 2) = t by ring, Real.cosh_eq] at h3 h4
  have e : cutBound s t - s = (1 - Real.exp (-t)) * (8 * t) + (Real.exp t + Real.exp (-t) - 2) := by
    rw [cutBound, hs]; ring
  have h5 : (1 - Real.exp (-t)) * (8 * t) ≤ t * (8 * t) := mul_le_mul_of_nonneg_right h1 (by linarith)
  have h6 : 0 ≤ (1 - Real.exp (-t)) * (8 * t) := mul_nonneg h2 (by linarith)
  constructor
  · linarith
  · nlinarith

lemma stretched_diag (ht : 0 ≤ t) {τ : ℝ} (hτ : τ = t ∨ τ = -t) {x : Plane} (hx : x ∈ stretched τ (cutSquare s)) :
    |x 0 + x 1| ≤ cutBound s t ∧ |x 0 - x 1| ≤ cutBound s t := by
  obtain ⟨h1, h2, h3, h4⟩ := hx
  have e0 : x 0 = Real.exp τ * stretch (-τ) x 0 := by
    rw [stretch_zero_apply, ← mul_assoc, ← Real.exp_add]; simp
  have e1 : x 1 = Real.exp (-τ) * stretch (-τ) x 1 := by
    rw [stretch_one_apply, ← mul_assoc, ← Real.exp_add]; simp
  set a := stretch (-τ) x 0
  set b := stretch (-τ) x 1
  have p := Real.exp_pos (-t)
  have p' : 0 ≤ Real.exp t - Real.exp (-t) := sub_nonneg.2 (Real.exp_le_exp.2 (by linarith))
  have key : ∀ u v : ℝ, |u| ≤ s → |v| ≤ 1 → |Real.exp (-t) * u + (Real.exp t - Real.exp (-t)) * v| ≤ cutBound s t := fun u v hu hv => by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos p, abs_of_nonneg p', cutBound]
    exact add_le_add (mul_le_mul_of_nonneg_left hu p.le) (mul_le_of_le_one_right p' hv)
  rcases hτ with rfl | rfl
  · constructor
    · have := key _ _ h3 h1; rw [e0, e1]; convert this using 2; ring
    · have := key _ _ h4 h1; rw [e0, e1]; convert this using 2; ring
  · rw [neg_neg] at e1
    constructor
    · have := key _ _ h3 h2; rw [e0, e1]; convert this using 2; ring
    · have := key _ (-b) h4 (by rwa [abs_neg]); rw [e0, e1]; convert this using 2; ring

/-- The midpoint of the two stretched images is contained in a slightly larger square with cut corners. -/
lemma midpoint_subset (hs : 1 ≤ s) (ht : 0 ≤ t) :
    wulff id (interp (logSupp (stretched t (cutSquare s))) (logSupp (stretched (-t) (cutSquare s))) (1 / 2)) ⊆
      cutSquare (cutBound s t) := fun x hx => by
  have hs0 : 0 < s := by linarith
  have hK := isBody_stretched (isBody_cutSquare hs0) t
  have hL := isBody_stretched (isBody_cutSquare hs0) (-t)
  have h0 := hx ((0 : ℝ) : Dir)
  have h1 := hx ((Real.pi / 2 : ℝ) : Dir)
  have h2 := hx ((Real.pi / 4 : ℝ) : Dir)
  have h3 := hx ((-(Real.pi / 4) : ℝ) : Dir)
  have hb0 : 0 < cutBound s t := by
    have : 0 ≤ Real.exp t - Real.exp (-t) := sub_nonneg.2 (Real.exp_le_exp.2 (by linarith))
    have := Real.exp_pos (-t)
    rw [cutBound]; positivity
  set c := √2 / 2 with hc
  have hc0 : 0 < c := by positivity
  have c1 : Real.cos (Real.pi / 4) = c := Real.cos_pi_div_four
  have c2 : Real.sin (Real.pi / 4) = c := Real.sin_pi_div_four
  have c3 : Real.cos (-(Real.pi / 4)) = c := by rw [Real.cos_neg, c1]
  have c4 : Real.sin (-(Real.pi / 4)) = -c := by rw [Real.sin_neg, c2]
  have pp : ∀ x : Plane, proj ((Real.pi / 4 : ℝ) : Dir) x = c * |x 0 + x 1| := fun x => by
    rw [proj_coe, c1, c2, ← add_mul, abs_mul, abs_of_pos hc0, mul_comm]
  have pm : ∀ x : Plane, proj ((-(Real.pi / 4) : ℝ) : Dir) x = c * |x 0 - x 1| := fun x => by
    rw [proj_coe, c3, c4, mul_neg, ← sub_eq_add_neg, ← sub_mul, abs_mul, abs_of_pos hc0, mul_comm]
  have mid : ∀ θ : Dir, supp (stretched t (cutSquare s)) θ ≤ c * cutBound s t → supp (stretched (-t) (cutSquare s)) θ ≤ c * cutBound s t →
      Real.exp (interp (logSupp (stretched t (cutSquare s))) (logSupp (stretched (-t) (cutSquare s))) (1 / 2) θ) ≤ c * cutBound s t :=
    fun θ a b => by
      rw [← Real.exp_log (mul_pos hc0 hb0)]
      refine Real.exp_le_exp.2 ?_
      have a' : logSupp (stretched t (cutSquare s)) θ ≤ Real.log (c * cutBound s t) := Real.log_le_log (hK.supp_pos θ) a
      have b' : logSupp (stretched (-t) (cutSquare s)) θ ≤ Real.log (c * cutBound s t) := Real.log_le_log (hL.supp_pos θ) b
      rw [interp]; linarith
  simp only [id_eq] at h0 h1 h2 h3
  rw [interp, logSupp, logSupp, supp_stretched_zero hs, supp_stretched_zero hs, Real.log_exp, Real.log_exp, proj_coe] at h0
  rw [interp, logSupp, logSupp, supp_stretched_half hs, supp_stretched_half hs, Real.log_exp, Real.log_exp, proj_coe] at h1
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine le_trans (by simp) (h0.trans (le_of_eq ?_)); rw [Real.exp_eq_one_iff]; ring
  · refine le_trans (by simp) (h1.trans (le_of_eq ?_)); rw [Real.exp_eq_one_iff]; ring
  · refine le_of_mul_le_mul_left ((pp x).symm.le.trans (h2.trans (mid _ (hK.supp_le fun y hy => ?_) (hL.supp_le fun y hy => ?_)))) hc0
    · rw [pp]; exact mul_le_mul_of_nonneg_left (stretched_diag ht (Or.inl rfl) hy).1 hc0.le
    · rw [pp]; exact mul_le_mul_of_nonneg_left (stretched_diag ht (Or.inr rfl) hy).1 hc0.le
  · refine le_of_mul_le_mul_left ((pm x).symm.le.trans (h3.trans (mid _ (hK.supp_le fun y hy => ?_) (hL.supp_le fun y hy => ?_)))) hc0
    · rw [pm]; exact mul_le_mul_of_nonneg_left (stretched_diag ht (Or.inl rfl) hy).2 hc0.le
    · rw [pm]; exact mul_le_mul_of_nonneg_left (stretched_diag ht (Or.inr rfl) hy).2 hc0.le

lemma closedBall_subset_stretched (h : Metric.closedBall 0 1 ⊆ K) (t : ℝ) :
    Metric.closedBall 0 (Real.exp (-|t|)) ⊆ stretched t K := fun x hx => h (by
  rw [mem_closedBall_zero_iff] at hx ⊢
  have := norm_stretch_le (-t) x
  rw [abs_neg] at this
  refine this.trans ((mul_le_mul_of_nonneg_left hx (Real.exp_pos _).le).trans (le_of_eq ?_))
  rw [← Real.exp_add]; simp)

lemma norm_sq_le_stretched {m : ℝ} (h : ∀ x ∈ K, ‖x‖ ^ 2 ≤ m) {x : Plane} (hx : x ∈ stretched t K) :
    ‖x‖ ^ 2 ≤ Real.exp (2 * |t|) * m := by
  have h1 := norm_stretch_le t (stretch (-t) x)
  rw [stretch_stretch_neg] at h1
  calc ‖x‖ ^ 2 ≤ (Real.exp |t| * ‖stretch (-t) x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ = Real.exp (2 * |t|) * ‖stretch (-t) x‖ ^ 2 := by rw [mul_pow, ← Real.exp_natCast_mul]; push_cast; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (h _ hx) (Real.exp_pos _).le

/-- The roundness of the two stretched images. -/
lemma round_stretched (ht : 0 < t) (ht1 : t ≤ 1 / 40) (hs : s = 2 - 8 * t) {τ : ℝ} (hτ : |τ| = t) (hκ : 0 ≤ κ) (hκt : κ ≤ 1 / √2 + t) :
    Round κ (stretched τ (cutSquare s)) := fun θ φ => by
  have hs1 : 1 ≤ s := by linarith
  have hM := isBody_cutSquare (by linarith : 0 < s)
  have hK := isBody_stretched hM τ
  have hb := closedBall_subset_stretched (closedBall_subset_cutSquare hs1 (by nlinarith)) τ
  have h1 := hK.le_supp (Real.exp_pos _).le hb φ
  refine le_trans ?_ h1
  obtain ⟨x, hx, e⟩ := hK.exists_supp_eq θ
  have h2 := norm_sq_le_stretched (fun x hx => cutSquare_sq_le hx) hx
  rw [hτ] at h2 ⊢
  have h3 : κ * supp (stretched τ (cutSquare s)) θ ≤ κ * ‖x‖ := by
    rw [← e]; exact mul_le_mul_of_nonneg_left (proj_le_norm _ _) hκ
  refine h3.trans (abs_le_of_sq_le_sq' ?_ (Real.exp_pos _).le).2
  have hsq : √2 * √2 = 2 := Real.mul_self_sqrt two_pos.le
  have hq : (1 / √2 + t) ^ 2 ≤ 1 / 2 + 1.42 * t + t ^ 2 := by
    have h : 1 / √2 = √2 / 2 := by field_simp; nlinarith
    have : √2 ≤ 1.42 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    rw [h]; nlinarith
  have h4 : κ ^ 2 ≤ 1 / 2 + 1.42 * t + t ^ 2 := (pow_le_pow_left₀ hκ hκt 2).trans hq
  have h5 : Real.exp (2 * t) * Real.exp (2 * t) * (1 - 4 * t) ≤ 1 := by
    have := Real.add_one_le_exp (-(4 * t))
    have e : Real.exp (2 * t) * Real.exp (2 * t) * Real.exp (-(4 * t)) = 1 := by
      rw [← Real.exp_add, ← Real.exp_add, Real.exp_eq_one_iff]; ring
    rw [← e]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h6 : (1 / 2 + 1.42 * t + t ^ 2) * (1 + (s - 1) ^ 2) ≤ 1 - 4 * t := by
    rw [hs]
    have a2 : t ^ 2 ≤ 1 / 40 * t := by nlinarith
    have a3 : t ^ 3 ≤ 1 / 1600 * t := by nlinarith
    have a4 : t ^ 4 ≤ 1 / 64000 * t := by nlinarith
    nlinarith
  have p := Real.exp_pos (2 * t)
  have h7 : Real.exp (-t) ^ 2 * Real.exp (2 * t) = 1 := by
    rw [← Real.exp_natCast_mul, ← Real.exp_add, Real.exp_eq_one_iff]; push_cast; ring
  have h8 : (κ * ‖x‖) ^ 2 * Real.exp (2 * t) ≤ 1 := by
    calc (κ * ‖x‖) ^ 2 * Real.exp (2 * t) = κ ^ 2 * ‖x‖ ^ 2 * Real.exp (2 * t) := by ring
      _ ≤ (1 / 2 + 1.42 * t + t ^ 2) * (Real.exp (2 * t) * (1 + (s - 1) ^ 2)) * Real.exp (2 * t) :=
          mul_le_mul_of_nonneg_right (mul_le_mul h4 h2 (sq_nonneg _) (by positivity)) p.le
      _ = Real.exp (2 * t) * Real.exp (2 * t) * ((1 / 2 + 1.42 * t + t ^ 2) * (1 + (s - 1) ^ 2)) := by ring
      _ ≤ Real.exp (2 * t) * Real.exp (2 * t) * (1 - 4 * t) := mul_le_mul_of_nonneg_left h6 (by positivity)
      _ ≤ 1 := h5
  exact le_of_mul_le_mul_right (h8.trans h7.symm.le) p

lemma le_logDist_stretched (hs : 1 ≤ s) (t : ℝ) :
    2 * t ≤ logDist (stretched t (cutSquare s)) (stretched (-t) (cutSquare s)) := by
  have hK := isBody_stretched (isBody_cutSquare (by linarith : 0 < s)) t
  have hL := isBody_stretched (isBody_cutSquare (by linarith : 0 < s)) (-t)
  have h := le_halfOsc_dir (hL.continuous_logSupp.sub hK.continuous_logSupp) ((Real.pi / 2 : ℝ) : Dir) ((0 : ℝ) : Dir)
  simp only [Pi.sub_apply] at h
  simp only [logSupp, supp_stretched_zero hs, supp_stretched_half hs, Real.log_exp] at h
  refine le_trans (le_of_eq ?_) h
  ring

/-- The exchange of the two coordinates. -/
noncomputable def swapIso : Plane ≃ₗᵢ[ℝ] Plane := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap 0 1)

lemma swapIso_zero (x : Plane) : swapIso x 0 = x 1 := by
  simp [swapIso, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft', Equiv.symm_swap]

lemma swapIso_one (x : Plane) : swapIso x 1 = x 0 := by
  simp [swapIso, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft', Equiv.symm_swap]

lemma swap_stretched (s t : ℝ) : swapIso ⁻¹' stretched t (cutSquare s) = stretched (-t) (cutSquare s) := by
  ext x
  rw [mem_preimage, mem_stretched, mem_stretched, neg_neg]
  simp only [cutSquare, mem_ofPred_eq, stretch_zero_apply, stretch_one_apply, swapIso_zero, swapIso_one, neg_neg]
  rw [add_comm (Real.exp (-t) * x 1), abs_sub_comm (Real.exp (-t) * x 1)]
  tauto

lemma chordInt_stretched_neg (hs : 0 < s) (t : ℝ) (hq : 1 ≤ q) :
    chordInt q (stretched (-t) (cutSquare s)) = chordInt q (stretched t (cutSquare s)) := by
  have hK := isBody_stretched (isBody_cutSquare hs)
  rw [← swap_stretched]
  exact (hK t).chordInt_isometry swapIso hq (by rw [swap_stretched]; exact hK (-t))

end InverseConstants
