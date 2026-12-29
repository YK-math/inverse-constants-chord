/-
Copyright (c) 2026 YK-math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: YK-math
-/
module

public import InverseConstants.SqNet
public import InverseConstants.RayMain
public import InverseConstants.RayVar

/-!
# The quadratic gain for the polygons close to a square

The function of the translation which is used in the lower bound for the second variation, and lower bounds for its integrals
along the rays.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal Pointwise

namespace InverseConstants

variable {ι : Type} [Fintype ι] {u : ι → Dir} {α c z : ι → ℝ} {σ δ η μ r r₀ ρ h ω e l : ℝ} {d w : Plane}

lemma two_point_le {X Y a t ε : ℝ} (hX : 0 ≤ X) (hε : 0 < ε) (hε1 : ε ≤ 1) (ha : 0 ≤ a) (hXY : X ≤ ε * Y) :
    4 * a ^ 2 * (1 - ε) * X ≤ X * max (a - t) 0 ^ 2 + Y * max (a + t) 0 ^ 2 := by
  have hY : 0 ≤ Y := by by_contra hn; push Not at hn; nlinarith
  have hXY' : X ≤ Y := hXY.trans (mul_le_of_le_one_left hY hε1)
  rcases le_total t (-a) with h1 | h1
  · rw [max_eq_left (by linarith : (0 : ℝ) ≤ a - t)]
    have a1 : (2 * a) ^ 2 ≤ (a - t) ^ 2 := by apply pow_le_pow_left₀ <;> linarith
    have a2 := mul_le_mul_of_nonneg_left a1 hX
    have a3 : 0 ≤ Y * max (a + t) 0 ^ 2 := by positivity
    have a4 : 0 ≤ a ^ 2 * ε * X := by positivity
    nlinarith
  rcases le_total a t with h2 | h2
  · rw [max_eq_left (by linarith : (0 : ℝ) ≤ a + t)]
    have a1 : (2 * a) ^ 2 ≤ (a + t) ^ 2 := by apply pow_le_pow_left₀ <;> linarith
    have a2 := mul_le_mul_of_nonneg_left a1 hY
    have a3 : 0 ≤ X * max (a - t) 0 ^ 2 := by positivity
    have a4 : 0 ≤ a ^ 2 * ε * X := by positivity
    have a5 : a ^ 2 * X ≤ a ^ 2 * Y := by gcongr
    nlinarith
  · rw [max_eq_left (by linarith : (0 : ℝ) ≤ a + t), max_eq_left (by linarith : (0 : ℝ) ≤ a - t)]
    have a1 : X * (a + t) ^ 2 ≤ ε * Y * (a + t) ^ 2 := by gcongr
    have a2 : 0 ≤ X * (2 * a * ε - (a + t)) ^ 2 := by positivity
    have a3 : 0 ≤ X * (a + t) ^ 2 := by positivity
    refine le_of_mul_le_mul_left ?_ hε
    nlinarith

/-- The integral along a ray of a function of the translation. -/
noncomputable def rayAvg (e : ℝ) (g : Plane → ℝ) (w : Plane) : ℝ := ∫ x, Real.exp (e * x) * g (Real.exp x • w)

lemma integrable_rayAvg {K : Set Plane} (hK : IsBody K) {g : Plane → ℝ} {C : ℝ} (gm : Measurable g) (g0 : ∀ d, 0 ≤ g d)
    (gC : ∀ d, g d ≤ C * covR K d) (he : 0 < e) (hw : w ≠ 0) : Integrable fun x => Real.exp (e * x) * g (Real.exp x • w) := by
  refine ((hK.integrable_rayDens he hw).const_mul C).mono' (Measurable.aestronglyMeasurable (Measurable.mul (by fun_prop) (gm.comp (by fun_prop))))
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (g0 _)), rayDens]
  nlinarith [mul_le_mul_of_nonneg_left (gC (Real.exp x • w)) (Real.exp_pos (e * x)).le]

/-- The cone of translations. -/
def cone (a r₀ ω : ℝ) : Set Plane := {d | 0 < d 1 ∧ d 1 ≤ a ∧ |d 0 - r₀ * d 1| ≤ ω * d 1}

lemma measurableSet_cone (a r₀ ω : ℝ) : MeasurableSet (cone a r₀ ω) := by
  have e : cone a r₀ ω = {d : Plane | 0 < d 1} ∩ ({d : Plane | d 1 ≤ a} ∩ {d : Plane | |d 0 - r₀ * d 1| ≤ ω * d 1}) := rfl
  rw [e]
  exact (measurableSet_lt (by fun_prop) (by fun_prop)).inter ((measurableSet_le (by fun_prop) (by fun_prop)).inter
    (measurableSet_le (Continuous.measurable (by fun_prop)) (by fun_prop)))

lemma mem_cone {a x : ℝ} : Real.exp x • rayP r ∈ cone a r₀ ω ↔ Real.exp x ≤ a ∧ |r - r₀| ≤ ω := by
  have e := Real.exp_pos x
  have a1 : (Real.exp x • rayP r) 1 = Real.exp x := by simp [rayP]
  have a0 : (Real.exp x • rayP r) 0 = Real.exp x * r := by simp [rayP]
  rw [cone, mem_ofPred_eq, a1, a0, show Real.exp x * r - r₀ * Real.exp x = Real.exp x * (r - r₀) by ring, abs_mul, abs_of_pos e, mul_comm ω,
    mul_le_mul_iff_right₀ e]
  exact ⟨fun h => h.2, fun h => ⟨e, h⟩⟩

lemma exists_of_mem_cone {a : ℝ} (h : d ∈ cone a r₀ ω) : ∃ h' r, 0 < h' ∧ 2 * h' ≤ a ∧ |r - r₀| ≤ ω ∧ d = (2 * h') • rayP r := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨d 1 / 2, d 0 / d 1, by linarith, by linarith, ?_, ?_⟩
  · rw [show d 0 / d 1 - r₀ = (d 0 - r₀ * d 1) / d 1 by field_simp, abs_div, abs_of_pos h1, div_le_iff₀ h1]; exact h3
  · ext i; fin_cases i <;> simp [rayP] <;> field_simp

lemma vSum_smul {s : ℝ} (hs : 0 ≤ s) : vSum α u c δ d (s • w) = s * vSum α u c δ d w := by
  unfold vSum
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [proj_smul, abs_of_nonneg hs]; ring

lemma hSum_smul {s : ℝ} (hs : 0 ≤ s) : hSum α u c δ d (s • w) = s * hSum α u c δ d w := by
  unfold hSum
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [proj_smul, abs_of_nonneg hs]; ring

lemma vSum_nonneg : 0 ≤ vSum α u c δ d w := Finset.sum_nonneg fun k _ => mul_nonneg (edgeLen_nonneg k) (proj_nonneg _ _)
lemma hSum_nonneg : 0 ≤ hSum α u c δ d w := Finset.sum_nonneg fun k _ => mul_nonneg (edgeLen_nonneg k) (proj_nonneg _ _)

open Classical in
lemma IsNet.measurable_vSum (H : IsNet α u c) : Measurable fun d => if CutOpen u c d then vSum α u c δ d d else 0 := by
  have e : (fun d => if CutOpen u c d then vSum α u c δ d d else 0) = {d | CutOpen u c d}.piecewise (fun d => vSum α u c δ d d) fun _ => 0 := by
    funext d
    by_cases h : CutOpen u c d
    · rw [piecewise_eq_of_mem _ _ _ h, ite_eq_left h]
    · rw [piecewise_eq_of_notMem _ _ _ h, ite_eq_right h]
  rw [e]
  refine ContinuousOn.measurable_piecewise ?_ continuousOn_const isOpen_cutOpen.measurableSet
  intro d hd
  refine ContinuousAt.continuousWithinAt ?_
  have h1 : ContinuousAt (fun d => cutC u c d) d := continuousAt_pi.2 fun i => by
    unfold cutC
    exact ContinuousAt.log (continuousAt_const.sub ((continuous_proj_right _).continuousAt.div_const _)) (sub_pos.2 (hd i)).ne'
  exact tendsto_finsetSum _ fun i _ => Tendsto.mul (((H.congr (cutC u c d)).continuousAt_edgeLen i).tendsto.comp h1) (continuous_proj_right _).continuousAt

namespace SqNet

variable (S : SqNet α u c z σ μ)

include S

lemma abs_le_half (hd : d ∈ wulff u c) : |d 0| ≤ 1 / 2 ∧ |d 1| ≤ 1 / 2 := by
  constructor
  · obtain ⟨i, h1, h2⟩ := S.vert
    have c1 : |Real.cos (α i)| = 1 := by
      have := Real.sin_sq_add_cos_sq (α i); rw [h2] at this
      rw [← Real.sqrt_sq_eq_abs, show Real.cos (α i) ^ 2 = 1 by linarith, Real.sqrt_one]
    have e1 : Real.exp (c i) = 1 / 2 := by
      have := abs_cos_eq α c i; rw [c1, h1] at this; linarith
    have := hd i
    rwa [proj_ang S.net, h2, zero_mul, add_zero, abs_mul, c1, one_mul, e1] at this
  · obtain ⟨i, h1, h2⟩ := S.hor
    have c1 : |Real.sin (α i)| = 1 := by
      have := Real.sin_sq_add_cos_sq (α i); rw [h2] at this
      rw [← Real.sqrt_sq_eq_abs, show Real.sin (α i) ^ 2 = 1 by linarith, Real.sqrt_one]
    have e1 : Real.exp (c i) = 1 / 2 := by
      have := abs_sin_eq α c i; rw [c1, h1] at this; linarith
    have := hd i
    rwa [proj_ang S.net, h2, zero_mul, zero_add, abs_mul, c1, one_mul, e1] at this

lemma norm_le (hd : d ∈ wulff u c) : ‖d‖ ≤ 1 := by
  obtain ⟨h0, h1⟩ := S.abs_le_half hd
  have a0 := sq_le_sq' (abs_le.1 h0).1 (abs_le.1 h0).2
  have a1 := sq_le_sq' (abs_le.1 h1).1 (abs_le.1 h1).2
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  exact Real.sqrt_le_one.2 (by linarith)

lemma vSum_le (hδ : 0 ≤ δ) (hδ8 : δ ≤ 1 / 8) (ho : CutOpen u c d) : vSum α u c δ d (rayP r) ≤ 4 * (|r| + 2 * δ) := by
  have b := (sum_len_bound (S.net.congr (cutC u c d)) fun x hx => S.norm_le (cutC_wulff_subset ho hx)).2
  have a1 : vSum α u c δ d (rayP r) ≤ ∑ k ∈ vSides α c δ, edgeLen α u (cutC u c d) k * (|r| + 2 * δ) :=
    Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (by
      rw [rayP, S.proj_v hδ8 hk, mul_one]
      have := abs_add_le r (Real.sin (α k) / Real.cos (α k))
      have := S.slope_v hδ8 hk
      exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)).trans (by linarith)) (edgeLen_nonneg k)
  refine a1.trans ?_
  rw [← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_right (le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ => edgeLen_nonneg k) b) (by positivity)

/-- The quadratic form is bounded from below by the weights of the two families of sides. -/
lemma sum_ge (hδ8 : δ ≤ 1 / 8) (ρ : ℝ) :
    vSum α u c δ d d * max (1 - 2 * (δ + σ) - (ρ - μ)) 0 ^ 2 + hSum α u c δ d d * max (1 - 2 * (δ + σ) + (ρ - μ)) 0 ^ 2 ≤
      ∑ i, edgeLen α u (cutC u c d) i * proj (u i) d * (z i - ρ) ^ 2 := by
  classical
  have hdis : Disjoint (vSides α c δ) (hSides α c δ) := Finset.disjoint_left.2 fun k h1 h2 => by
    have := S.cx_pos hδ8 h1; have := mem_hSides.1 h2; linarith
  have w0 : ∀ k, 0 ≤ edgeLen α u (cutC u c d) k * proj (u k) d := fun k => mul_nonneg (edgeLen_nonneg k) (proj_nonneg _ _)
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (vSides α c δ ∪ hSides α c δ)) fun k _ _ => mul_nonneg (w0 k) (sq_nonneg _))
  rw [Finset.sum_union hdis, vSum, hSum, Finset.sum_mul, Finset.sum_mul]
  have key : ∀ {x y : ℝ}, y ≤ |x| → max y 0 ^ 2 ≤ x ^ 2 := fun {x y} h => by
    rw [← sq_abs x]
    exact pow_le_pow_left₀ (le_max_right _ _) (max_le h (abs_nonneg _)) 2
  refine add_le_add (Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (key ?_) (w0 k)) (Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (key ?_) (w0 k))
  · have := mem_vSides.1 hk; have := S.one_le k; have := abs_le.1 (S.vel k)
    exact le_trans (by linarith) (le_abs_self _)
  · have := mem_hSides.1 hk; have := S.one_le k; have := abs_le.1 (S.vel k)
    exact le_trans (by linarith) (neg_abs_le _ |> fun h => (neg_le.1 h))

lemma ball_subset (hh : 0 ≤ h) (hhη : h ≤ 1 / 2 - η) (hη : 0 < η) (hσ : σ ≤ η) (hr : h * |r| ≤ 1 / 8) (hη8 : η ≤ 1 / 8) :
    Metric.closedBall 0 (η / 4) ⊆ wulff u (cutC u c ((2 * h) • rayP r)) := fun x hx k => by
  have op := S.openI hh hhη hη hσ hr hη8
  refine S.mem_cut hh k x op ?_
  rw [mem_closedBall_zero_iff] at hx
  have h0 : |x 0| ≤ η / 4 := (PiLp.norm_apply_le x 0).trans hx
  have h1 : |x 1| ≤ η / 4 := (PiLp.norm_apply_le x 1).trans hx
  have := S.le k; have p1 := cx_nonneg α c k; have p2 := cy_nonneg α c k
  have a1 := mul_le_mul_of_nonneg_left h0 p1
  have a2 := mul_le_mul_of_nonneg_left h1 p2
  have a3 := mul_le_mul_of_nonneg_left hr p1
  have a4 := mul_le_mul_of_nonneg_left hhη p2
  nlinarith

lemma covR_ge (hh : 0 ≤ h) (hhη : h ≤ 1 / 2 - η) (hη : 0 < η) (hσ : σ ≤ η) (hr : h * |r| ≤ 1 / 8) (hη8 : η ≤ 1 / 8) :
    (volume (Metric.closedBall (0 : Plane) (η / 4))).toReal ≤ covR (wulff u c) ((2 * h) • rayP r) := by
  rw [S.net.covR_eq (S.openI hh hhη hη hσ hr hη8)]
  exact ENNReal.toReal_mono (S.net.congr _).isBody.volume_ne_top (measure_mono (S.ball_subset hh hhη hη hσ hr hη8))

/-- **The gain near the direction of the long sides.** -/
theorem exists_band (hη : 0 < η) (hη16 : η ≤ 1 / 16) (hδ : 0 < δ) (hω : 0 < ω) (hδω : 16 * (ω + 2 * δ) ≤ 1) (hσ0 : 0 ≤ σ) (hσ : σ ≤ η * δ) :
    ∃ (g : Plane → ℝ) (C : ℝ), 0 ≤ C ∧ Measurable g ∧ (∀ d, 0 ≤ g d) ∧ (∀ d, g d ≤ C * covR (wulff u c) d) ∧
      (∀ d, CutOpen u c d → ∀ ρ : ℝ, g d ≤ ∑ i, edgeLen α u (cutC u c d) i * proj (u i) d * (z i - ρ) ^ 2) ∧
      ∀ e r₀ ρ, 0 < e → |r₀ + ρ| ≤ ω → |r₀ - ρ| ≤ ω →
        4 * (1 - 2 * (δ + σ)) ^ 2 * (1 - 16 * (ω + 2 * δ)) * (2 * ρ * ((1 - 2 * η) ^ (2 + e) / ((1 + e) * (2 + e)))) ≤
          rayAvg e g (rayP (r₀ + ρ)) + rayAvg e g (rayP (r₀ - ρ)) := by
  classical
  have hδ8 : δ ≤ 1 / 8 := by linarith
  have hω4 : ω ≤ 1 / 4 := by linarith
  have σ1 : σ ≤ η := hσ.trans (mul_le_of_le_one_right hη.le (by linarith))
  have hη8 : η ≤ 1 / 8 := by linarith
  have σ2 : σ ≤ δ / 16 := by nlinarith
  have δ0 := hδ.le
  set a := 1 - 2 * (δ + σ) with ha
  set ε := 16 * (ω + 2 * δ) with hε
  set b := 1 - 2 * η with hb
  set θ := 4 * a ^ 2 * (1 - ε) with hθ
  have ε0 : 0 < ε := by positivity
  have δ32 : δ ≤ 1 / 32 := by linarith
  have a0 : 0 ≤ a := by linarith
  have a1 : a ^ 2 ≤ 1 := pow_le_one₀ a0 (by linarith)
  have b0 : 0 < b := by linarith
  have θ0 : 0 ≤ θ := by have := sq_nonneg a; have : 0 ≤ 1 - ε := by linarith
                        positivity
  have θ4 : θ ≤ 4 := by rw [hθ]; nlinarith [sq_nonneg a]
  set V := (volume (Metric.closedBall (0 : Plane) (η / 4))).toReal with hV
  have V0 : 0 < V := ENNReal.toReal_pos (Metric.measure_closedBall_pos _ _ (by positivity)).ne' measure_closedBall_lt_top.ne
  set f : Plane → ℝ := fun d => if CutOpen u c d then vSum α u c δ d d else 0 with hf
  have f0 : ∀ d, 0 ≤ f d := fun d => by
    simp only [hf]; split_ifs
    · exact vSum_nonneg
    · exact le_rfl
  -- the translations in the cone
  have inC : ∀ {d}, d ∈ cone b 0 ω → ∃ h r, 0 < h ∧ h ≤ 1 / 2 - η ∧ |r| ≤ ω ∧ h * |r| ≤ 1 / 8 ∧ d = (2 * h) • rayP r := fun {d} hd => by
    obtain ⟨h, r, h1, h2, h3, h4⟩ := exists_of_mem_cone hd
    rw [sub_zero] at h3
    exact ⟨h, r, h1, by linarith, h3, by nlinarith [abs_nonneg r], h4⟩
  have gm : Measurable ((cone b 0 ω).indicator fun d => θ * f d) := (S.net.measurable_vSum.const_mul θ).indicator (measurableSet_cone _ _ _)
  have g0 : ∀ d, 0 ≤ (cone b 0 ω).indicator (fun d => θ * f d) d := fun d => indicator_nonneg (fun d _ => mul_nonneg θ0 (f0 d)) d
  have gC : ∀ d, (cone b 0 ω).indicator (fun d => θ * f d) d ≤ 4 / V * covR (wulff u c) d := fun d => by
    by_cases hd : d ∈ cone b 0 ω
    · obtain ⟨h, r, h1, h2, h3, h4, rfl⟩ := inC hd
      have op := S.openI h1.le h2 hη σ1 h4 hη8
      have c1 := S.covR_ge h1.le h2 hη σ1 h4 hη8
      have v1 := S.vSum_le (r := r) δ0 hδ8 op
      rw [indicator_of_mem hd]
      simp only [hf]
      rw [ite_eq_left op, vSum_smul (by linarith)]
      have v2 : 2 * h * vSum α u c δ ((2 * h) • rayP r) (rayP r) ≤ 1 := by
        have := vSum_nonneg (α := α) (u := u) (c := c) (δ := δ) (d := (2 * h) • rayP r) (w := rayP r)
        nlinarith
      have v3 : 0 ≤ 2 * h * vSum α u c δ ((2 * h) • rayP r) (rayP r) := mul_nonneg (by linarith) vSum_nonneg
      calc _ ≤ 4 * 1 := mul_le_mul θ4 v2 v3 (by norm_num)
        _ = 4 / V * V := by field_simp
        _ ≤ _ := by gcongr
    · rw [indicator_of_notMem hd]
      exact mul_nonneg (by positivity) (covR_nonneg _ _)
  refine ⟨(cone b 0 ω).indicator fun d => θ * f d, 4 / V, by positivity, gm, g0, gC, fun d ho ρ => ?_, fun e r₀ ρ he h1 h2 => ?_⟩
  · by_cases hd : d ∈ cone b 0 ω
    · rw [indicator_of_mem hd]
      simp only [hf]
      rw [ite_eq_left ho]
      obtain ⟨h, r, h1, h2, h3, h4, hd'⟩ := inC hd
      refine (two_point_le (t := ρ - μ) (Y := hSum α u c δ d d) vSum_nonneg ε0 hδω a0 ?_).trans (S.sum_ge hδ8 ρ)
      have y1 := S.h_single h1 h2 hη hη8 hδ hδ8 σ2 σ1 (by linarith) h4
      have x1 := S.vSum_le (r := r) δ0 hδ8 ho
      rw [← hd'] at y1
      have ex : vSum α u c δ d d = 2 * h * vSum α u c δ d (rayP r) := by
        conv_lhs => rw [show vSum α u c δ d d = vSum α u c δ d ((2 * h) • rayP r) by rw [← hd'], vSum_smul (by linarith)]
      have ey : hSum α u c δ d d = 2 * h * hSum α u c δ d (rayP r) := by
        conv_lhs => rw [show hSum α u c δ d d = hSum α u c δ d ((2 * h) • rayP r) by rw [← hd'], hSum_smul (by linarith)]
      rw [ex, ey]
      have : vSum α u c δ d (rayP r) ≤ ε * hSum α u c δ d (rayP r) := by
        refine x1.trans ?_
        have : ε * (1 / 4) ≤ ε * hSum α u c δ d (rayP r) := by gcongr
        linarith
      nlinarith
    · rw [indicator_of_notMem hd]
      exact Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (edgeLen_nonneg i) (proj_nonneg _ _)) (sq_nonneg _)
  · have hK := S.net.isBody
    have i1 := integrable_rayAvg hK gm g0 gC he (rayP_ne_zero (r₀ + ρ))
    have i2 := integrable_rayAvg hK gm g0 gC he (rayP_ne_zero (r₀ - ρ))
    have j1 := integrable_exp_indicator (show 0 < 1 + e by linarith) (Real.log b) b
    have j2 := integrable_exp_indicator (show 0 < 2 + e by linarith) (Real.log b) 1
    unfold rayAvg
    rw [← integral_add i1 i2]
    have key : θ * (2 * ρ * (b ^ (2 + e) / ((1 + e) * (2 + e)))) =
        ∫ x, θ * (2 * ρ) * ((Iic (Real.log b)).indicator (fun x => Real.exp ((1 + e) * x) * b) x - (Iic (Real.log b)).indicator (fun x => Real.exp ((2 + e) * x) * 1) x) := by
      rw [integral_const_mul, integral_sub j1 j2, integral_exp_indicator (by linarith) b0, integral_exp_indicator (by linarith) b0,
        show (2 : ℝ) + e = 1 + e + 1 by ring, Real.rpow_add b0, Real.rpow_one]
      field_simp; ring
    rw [key]
    refine integral_mono ((j1.sub j2).const_mul _) (i1.add i2) fun x => ?_
    have x0 := Real.exp_pos x
    by_cases hx : x ∈ Iic (Real.log b)
    · have hx' : Real.exp x ≤ b := (Real.le_log_iff_exp_le b0).1 hx
      have m1 : Real.exp x • rayP (r₀ + ρ) ∈ cone b 0 ω := mem_cone.2 ⟨hx', by rwa [sub_zero]⟩
      have m2 : Real.exp x • rayP (r₀ - ρ) ∈ cone b 0 ω := mem_cone.2 ⟨hx', by rwa [sub_zero]⟩
      have P := S.v_pair (h := Real.exp x / 2) (by positivity) (by linarith) hη hη8 hδ hδ8 hσ (h1.trans hω4) (h2.trans hω4)
      have o1 := S.openI (h := Real.exp x / 2) (r := r₀ + ρ) (by positivity) (by linarith) hη σ1 (by nlinarith [abs_nonneg (r₀ + ρ)]) hη8
      have o2 := S.openI (h := Real.exp x / 2) (r := r₀ - ρ) (by positivity) (by linarith) hη σ1 (by nlinarith [abs_nonneg (r₀ - ρ)]) hη8
      rw [mul_div_cancel₀ _ (two_ne_zero)] at P o1 o2
      simp only [Pi.add_apply]
      rw [indicator_of_mem hx, indicator_of_mem hx, indicator_of_mem m1, indicator_of_mem m2]
      simp only [hf]
      rw [ite_eq_left o1, ite_eq_left o2, vSum_smul x0.le, vSum_smul x0.le, show (1 + e) * x = e * x + x by ring, show (2 + e) * x = e * x + x + x by ring,
        Real.exp_add, Real.exp_add, Real.exp_add]
      have := mul_le_mul_of_nonneg_left P (show 0 ≤ θ * (Real.exp (e * x) * Real.exp x) by positivity)
      calc _ = θ * (Real.exp (e * x) * Real.exp x) * (4 * (1 / 2 - η - Real.exp x / 2) * ρ) := by rw [hb]; ring
        _ ≤ _ := this
        _ = _ := by ring
    · simp only [Pi.add_apply]
      rw [indicator_of_notMem hx, indicator_of_notMem hx, sub_zero, mul_zero]
      exact add_nonneg (mul_nonneg (Real.exp_pos _).le (g0 _)) (mul_nonneg (Real.exp_pos _).le (g0 _))

/-- **The gain for a direction which is far from the long sides.** -/
theorem exists_tilt (hη : 0 < η) (hη8 : η ≤ 1 / 8) (hδ : 0 < δ) (hδ8 : δ ≤ 1 / 8) (hσ0 : 0 ≤ σ) (hσ : σ ≤ δ / 16) (hl : 0 < l) (hl1 : l ≤ 1 / 2)
    (hω : 0 < ω) (hr₀ : |r₀| ≤ 3 / 2) (hω1 : ω ≤ 1 / 2) (hlr : l + 2 * δ + ω ≤ |r₀|) :
    ∃ (g : Plane → ℝ) (C : ℝ), 0 ≤ C ∧ Measurable g ∧ (∀ d, 0 ≤ g d) ∧ (∀ d, g d ≤ C * covR (wulff u c) d) ∧
      (∀ d, CutOpen u c d → ∀ ρ : ℝ, g d ≤ ∑ i, edgeLen α u (cutC u c d) i * proj (u i) d * (z i - ρ) ^ 2) ∧
      ∀ e r, 0 < e → e ≤ 1 → |r - r₀| ≤ ω → l / 512 ≤ rayAvg e g (rayP r) := by
  classical
  set V := (volume (Metric.closedBall (0 : Plane) (1 / 8 / 4))).toReal with hV
  have V0 : 0 < V := ENNReal.toReal_pos (Metric.measure_closedBall_pos _ _ (by positivity)).ne' measure_closedBall_lt_top.ne
  have σ1 : σ ≤ 1 / 8 := by linarith
  have inC : ∀ {d}, d ∈ cone (1 / 8) r₀ ω → ∃ h r : ℝ, 0 < h ∧ h ≤ 1 / 16 ∧ |r| ≤ 2 ∧ l + 2 * δ ≤ |r| ∧ d = (2 * h) • rayP r := fun {d} hd => by
    obtain ⟨h, r, h1, h2, h3, h4⟩ := exists_of_mem_cone hd
    have q1 := abs_sub_abs_le_abs_sub r r₀
    have q2 := abs_sub_abs_le_abs_sub r₀ r
    rw [abs_sub_comm] at q2
    exact ⟨h, r, h1, by linarith, by linarith, by linarith, h4⟩
  have gm : Measurable ((cone (1 / 8) r₀ ω).indicator fun d : Plane => l / 4 * d 1) := (Measurable.const_mul (by fun_prop) _).indicator (measurableSet_cone _ _ _)
  have g0 : ∀ d, 0 ≤ (cone (1 / 8) r₀ ω).indicator (fun d : Plane => l / 4 * d 1) d := fun d => indicator_nonneg (fun d (hd : d ∈ cone (1 / 8) r₀ ω) => mul_nonneg (by positivity) hd.1.le) d
  have gC : ∀ d, (cone (1 / 8) r₀ ω).indicator (fun d : Plane => l / 4 * d 1) d ≤ 1 / V * covR (wulff u c) d := fun d => by
    by_cases hd : d ∈ cone (1 / 8) r₀ ω
    · rw [indicator_of_mem hd]
      have hd1 := hd.2.1
      have hd0 := hd.1
      obtain ⟨h, r, h1, h2, h3, h4, rfl⟩ := inC hd
      have c1 := S.covR_ge (η := 1 / 8) (r := r) h1.le (by linarith) (by norm_num) σ1 (by nlinarith [abs_nonneg r]) le_rfl
      calc _ ≤ 1 := by nlinarith
        _ = 1 / V * V := by field_simp
        _ ≤ _ := by gcongr
    · rw [indicator_of_notMem hd]
      exact mul_nonneg (by positivity) (covR_nonneg _ _)
  refine ⟨(cone (1 / 8) r₀ ω).indicator fun d => l / 4 * d 1, 1 / V, by positivity, gm, g0, gC, fun d ho ρ => ?_, fun e r he he1 h1 => ?_⟩
  · by_cases hd : d ∈ cone (1 / 8) r₀ ω
    · rw [indicator_of_mem hd]
      refine le_trans ?_ (S.sum_ge hδ8 ρ)
      obtain ⟨h, r, h1, h2, h3, h4, rfl⟩ := inC hd
      have y1 := S.h_single (η := 1 / 8) h1 (by linarith) (by norm_num) le_rfl hδ hδ8 hσ σ1 h3 (by nlinarith [abs_nonneg r])
      have x1 := S.v_single h1 h2 hδ hδ8 hσ h3 hl.le h4
      rw [vSum_smul (by linarith), hSum_smul (by linarith), show ((2 * h) • rayP r) 1 = 2 * h by simp [rayP]]
      set X := vSum α u c δ ((2 * h) • rayP r) (rayP r)
      set Y := hSum α u c δ ((2 * h) • rayP r) (rayP r)
      set A := max (1 - 2 * (δ + σ) - (ρ - μ)) 0
      set B := max (1 - 2 * (δ + σ) + (ρ - μ)) 0
      have AB : 1 ≤ A + B := by
        have := le_max_left (1 - 2 * (δ + σ) - (ρ - μ)) 0
        have := le_max_left (1 - 2 * (δ + σ) + (ρ - μ)) 0
        simp only [A, B]; linarith
      have AB2 : 1 / 2 ≤ A ^ 2 + B ^ 2 := by nlinarith [sq_nonneg (A - B)]
      have e1 : l / 2 * A ^ 2 ≤ X * A ^ 2 := by gcongr
      have e2 : l / 2 * B ^ 2 ≤ Y * B ^ 2 := by gcongr; linarith
      have e3 : l / 4 ≤ X * A ^ 2 + Y * B ^ 2 := by nlinarith
      nlinarith
    · rw [indicator_of_notMem hd]
      exact Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (edgeLen_nonneg i) (proj_nonneg _ _)) (sq_nonneg _)
  · have hK := S.net.isBody
    have i1 := integrable_rayAvg hK gm g0 gC he (rayP_ne_zero r)
    have j1 := integrable_exp_indicator (show 0 < 1 + e by linarith) (Real.log (1 / 8)) (l / 4)
    unfold rayAvg
    refine le_trans ?_ (integral_mono j1 i1 fun x => ?_)
    · rw [integral_exp_indicator (by linarith) (by norm_num)]
      have : (1 / 8 : ℝ) ^ (2 : ℝ) ≤ (1 / 8 : ℝ) ^ (1 + e) := Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
      have h2 : (1 / 64 : ℝ) ≤ (1 / 8 : ℝ) ^ (1 + e) := by refine le_trans (le_of_eq ?_) this; norm_num
      rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
      nlinarith
    · by_cases hx : x ∈ Iic (Real.log (1 / 8))
      · have hx' : Real.exp x ≤ 1 / 8 := (Real.le_log_iff_exp_le (by norm_num)).1 hx
        rw [indicator_of_mem hx, indicator_of_mem (mem_cone.2 ⟨hx', h1⟩), show (Real.exp x • rayP r) 1 = Real.exp x by simp [rayP],
          show (1 + e) * x = e * x + x by ring, Real.exp_add]
        exact le_of_eq (by ring)
      · rw [indicator_of_notMem hx]
        exact mul_nonneg (Real.exp_pos _).le (g0 _)

end SqNet

end InverseConstants
