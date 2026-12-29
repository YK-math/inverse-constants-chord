/-
Copyright (c) 2026 YK-math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: YK-math
-/
module

public import InverseConstants.Frame

@[expose] public section

/-!
# The first order part of the second difference of a double integral

The integral of a nonnegative Lipschitz function over the bodies at the times `t` and `-t` is at most twice the integral
over the body at time `0`, up to a small multiple of `t ^ 2`. The estimate is made on each ray.
-/

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace InverseConstants

/-! ### One ray -/

lemma integral_ray_sub {g : ℝ → ℝ} {a b M L : ℝ} (hg : Continuous g) (ha : 0 ≤ a) (ha2 : a ≤ 2) (hb : 0 ≤ b) (hb2 : b ≤ 2)
    (hL : ∀ r ∈ Icc (0 : ℝ) 2, ∀ r' ∈ Icc (0 : ℝ) 2, |g r - g r'| ≤ L * |r - r'|) (hL0 : 0 ≤ L) (_ : g a ≤ M) :
    (∫ r in 0..b, r * g r) ≤ (∫ r in 0..a, r * g r) + g a * (b ^ 2 - a ^ 2) / 2 + 2 * L * |b - a| ^ 2 := by
  have hc : Continuous fun r => r * g r := continuous_id.mul hg
  have hi : ∀ x y, IntervalIntegrable (fun r => r * g r) volume x y := fun x y => hc.intervalIntegrable x y
  have hi' : ∀ x y, IntervalIntegrable (fun r => r * g a) volume x y := fun x y =>
    (continuous_id.mul continuous_const).intervalIntegrable x y
  have e1 := intervalIntegral.integral_add_adjacent_intervals (hi 0 a) (hi a b)
  have e2 : ∫ r in a..b, r * g a = g a * (b ^ 2 - a ^ 2) / 2 := by
    rw [intervalIntegral.integral_mul_const, integral_id]; ring
  have e3 : ‖∫ r in a..b, (r * g r - r * g a)‖ ≤ 2 * L * |b - a| * |b - a| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun r hr => ?_
    have hr0 : r ∈ Icc (0 : ℝ) 2 := by
      rcases le_total a b with h | h
      · rw [uIoc_of_le h] at hr; exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
      · rw [uIoc_of_ge h] at hr; exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
    have hra : |r - a| ≤ |b - a| := by
      rcases le_total a b with h | h
      · rw [uIoc_of_le h] at hr; rw [abs_of_nonneg (by linarith [hr.1]), abs_of_nonneg (by linarith)]; linarith [hr.2]
      · rw [uIoc_of_ge h] at hr; rw [abs_of_nonpos (by linarith [hr.2]), abs_of_nonpos (by linarith)]; linarith [hr.1]
    rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_nonneg hr0.1, mul_assoc]
    exact mul_le_mul hr0.2 ((hL r hr0 a ⟨ha, ha2⟩).trans (mul_le_mul_of_nonneg_left hra hL0)) (abs_nonneg _) (by norm_num)
  rw [intervalIntegral.integral_sub (hi a b) (hi' a b), e2, Real.norm_eq_abs] at e3
  have := (abs_le.1 e3).2
  rw [← e1]
  nlinarith

/-- The estimate on one ray. -/
lemma ray_pair_le {g : ℝ → ℝ} {a b b' M L ε η : ℝ} (hg : Continuous g) (ha : 0 ≤ a) (ha2 : a ≤ 2) (hb : 0 ≤ b) (hb2 : b ≤ 2)
    (hb' : 0 ≤ b') (hb2' : b' ≤ 2)
    (hL : ∀ r ∈ Icc (0 : ℝ) 2, ∀ r' ∈ Icc (0 : ℝ) 2, |g r - g r'| ≤ L * |r - r'|) (hL0 : 0 ≤ L) (h0 : 0 ≤ g a) (hM : g a ≤ M)
    (h1 : |b - a| ≤ ε) (h2 : |b' - a| ≤ ε) (h3 : b * b' ≤ a ^ 2 + η) (hη : 0 ≤ η) :
    (∫ r in 0..b, r * g r) + (∫ r in 0..b', r * g r) ≤ 2 * (∫ r in 0..a, r * g r) + (4 * L + 2 * M) * ε ^ 2 + M * η := by
  have k1 := integral_ray_sub hg ha ha2 hb hb2 hL hL0 hM
  have k2 := integral_ray_sub hg ha ha2 hb' hb2' hL hL0 hM
  have s1 : |b - a| ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
  have s2 : |b' - a| ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h2 2
  have s3 : b ^ 2 + b' ^ 2 - 2 * a ^ 2 ≤ 4 * ε ^ 2 + 2 * η := by
    rw [sq_abs] at s1 s2
    nlinarith [sq_nonneg (b - a + (b' - a))]
  have hR : 0 ≤ 4 * ε ^ 2 + 2 * η := by positivity
  have s4 : g a * (b ^ 2 + b' ^ 2 - 2 * a ^ 2) ≤ M * (4 * ε ^ 2 + 2 * η) :=
    (mul_le_mul_of_nonneg_left s3 h0).trans (mul_le_mul_of_nonneg_right hM hR)
  have s5 := mul_le_mul_of_nonneg_left s1 hL0
  have s6 := mul_le_mul_of_nonneg_left s2 hL0
  linarith

/-! ### The radius of a pcell -/

/-- The value of a form of the pcell. -/
def fval {ι : Type} (p q : ι → ℝ) (k : ι) (x : Plane) : ℝ := p k * x 0 + q k * x 1

lemma fval_smul {ι : Type} (p q : ι → ℝ) (k : ι) (a : ℝ) (x : Plane) : fval p q k (a • x) = a * fval p q k x := by
  simp [fval]; ring

lemma exists_radius {ι : Type} [Fintype ι] {p q r : ι → ℝ} (hr : ∀ k, 0 < r k) {e : Plane} {k₀ : ι} (h : fval p q k₀ e ≠ 0) :
    ∃ ρ > (0 : ℝ), (∀ a : ℝ, 0 ≤ a → (a • e ∈ pcell p q r ↔ a ≤ ρ)) ∧ ∃ k, |fval p q k (ρ • e)| = r k := by
  have : Nonempty ι := ⟨k₀⟩
  obtain ⟨k, hk⟩ := Finite.exists_max fun k => |fval p q k e| / r k
  have hm : 0 < |fval p q k e| / r k := lt_of_lt_of_le (div_pos (abs_pos.2 h) (hr k₀)) (hk k₀)
  refine ⟨(|fval p q k e| / r k)⁻¹, inv_pos.2 hm, fun a ha => ?_, k, ?_⟩
  · rw [show a ≤ (|fval p q k e| / r k)⁻¹ ↔ a * (|fval p q k e| / r k) ≤ 1 by rw [← one_div, le_div_iff₀ hm]]
    constructor
    · intro hx
      have := hx k
      change |fval p q k (a • e)| ≤ r k at this
      rw [fval_smul, abs_mul, abs_of_nonneg ha] at this
      rw [← mul_div_assoc, div_le_one (hr k)]; exact this
    · intro hx l
      change |fval p q l (a • e)| ≤ r l
      rw [fval_smul, abs_mul, abs_of_nonneg ha]
      have h1 := (mul_le_mul_of_nonneg_left (hk l) ha).trans hx
      rwa [← mul_div_assoc, div_le_one (hr l)] at h1
  · have h1 : |fval p q k e| ≠ 0 := fun h0 => by rw [h0, zero_div] at hm; exact lt_irrefl _ hm
    rw [fval_smul, abs_mul, abs_of_pos (inv_pos.2 hm), inv_div, div_mul_cancel₀ _ h1]

lemma pulled_eq_cell {ι : Type} (p q y : ι → ℝ) (t : ℝ) :
    pulled p q y t = pcell (fun k => p k * Real.exp t) (fun k => q k * Real.exp (-t)) fun k => Real.exp (t * y k) := by
  ext x
  rw [mem_pulled]
  refine forall_congr' fun k => ?_
  ring_nf

lemma isClosed_cell {ι : Type} (p q r : ι → ℝ) : IsClosed (pcell p q r) := by
  have : pcell p q r = ⋂ k, {x : Plane | |p k * x 0 + q k * x 1| ≤ r k} := by ext x; simp [pcell]
  rw [this]
  exact isClosed_iInter fun k => isClosed_le (by fun_prop) continuous_const

lemma isClosed_pulled {ι : Type} (p q y : ι → ℝ) (t : ℝ) : IsClosed (pulled p q y t) := by
  rw [pulled_eq_cell]; exact isClosed_cell _ _ _

/-- The integral over a star body on one ray. -/
lemma lintegral_ray_eq {K : Set Plane} {e : Plane} {ρ : ℝ} (hρ : 0 < ρ) (h : ∀ a : ℝ, 0 ≤ a → (a • e ∈ K ↔ a ≤ ρ)) {Y : Plane → ℝ}
    (hY : Continuous Y) (h0 : ∀ a ∈ Icc 0 ρ, 0 ≤ Y (a • e)) :
    ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * K.indicator (fun x => ENNReal.ofReal (Y x)) (r • e) =
      ENNReal.ofReal (∫ r in 0..ρ, r * Y (r • e)) := by
  have hc : Continuous fun r : ℝ => r * Y (r • e) := continuous_id.mul (hY.comp (continuous_id.smul continuous_const))
  have e1 : ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * K.indicator (fun x => ENNReal.ofReal (Y x)) (r • e) =
      ∫⁻ r in Ioi (0 : ℝ), (Ioc 0 ρ).indicator (fun r => ENNReal.ofReal (r * Y (r • e))) r := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    have hr := mem_Ioi.1 hr
    by_cases hx : r ≤ ρ
    · beta_reduce
      rw [indicator_of_mem ((h r hr.le).2 hx), indicator_of_mem (show r ∈ Ioc 0 ρ from ⟨hr, hx⟩), ENNReal.ofReal_mul hr.le]
    · beta_reduce
      rw [indicator_of_notMem (fun hm => hx ((h r hr.le).1 hm)), indicator_of_notMem (fun hm : r ∈ Ioc 0 ρ => hx hm.2), mul_zero]
  rw [e1, lintegral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_left.2 (Ioc_subset_Ioi_self : Ioc 0 ρ ⊆ Ioi 0), intervalIntegral.integral_of_le hρ.le, ofReal_integral_eq_lintegral_ofReal]
  · exact (hc.integrableOn_Icc (a := 0) (b := ρ)).mono_set Ioc_subset_Icc_self
  · refine (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun r hr => ?_)
    exact mul_nonneg hr.1.le (h0 r ⟨hr.1.le, hr.2⟩)

variable {ι : Type} [Fintype ι] {p q y : ι → ℝ} {s t : ℝ}

lemma norm_le_two_of_coord {x : Plane} (h : |x 0| ≤ 1 ∧ |x 1| ≤ 1) : ‖x‖ ≤ 2 := by
  have h1 : ‖x‖ ^ 2 ≤ 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs]
    nlinarith [abs_nonneg (x 0), abs_nonneg (x 1)]
  exact le_of_sq_le_sq h1 (by norm_num)

lemma Near.exists_pulled_radius (H : Near p q y s) (t : ℝ) {e : Plane} (he : ‖e‖ = 1) :
    ∃ ρ > (0 : ℝ), ρ ≤ 2 ∧ (∀ a : ℝ, 0 ≤ a → (a • e ∈ pulled p q y t ↔ a ≤ ρ)) ∧
      ∃ k, |fval (fun k => p k * Real.exp t) (fun k => q k * Real.exp (-t)) k (ρ • e)| = Real.exp (t * y k) := by
  have h : ∃ k₀, fval (fun k => p k * Real.exp t) (fun k => q k * Real.exp (-t)) k₀ e ≠ 0 := by
    obtain ⟨i, h1, h2, -⟩ := H.first
    obtain ⟨j, h4, h5, -⟩ := H.second
    by_contra hc
    push Not at hc
    have hi := hc i
    have hj := hc j
    simp only [fval, h1, h2, h4, h5, one_mul, zero_mul, add_zero, zero_add] at hi hj
    have e0 := (mul_eq_zero.1 hi).resolve_left (Real.exp_ne_zero _)
    have e1 := (mul_eq_zero.1 hj).resolve_left (Real.exp_ne_zero _)
    have : e = 0 := by ext l; fin_cases l <;> simp [e0, e1]
    rw [this, norm_zero] at he; exact zero_ne_one he
  obtain ⟨k₀, h⟩ := h
  obtain ⟨ρ, h0, h1, h2⟩ := exists_radius (r := fun k => Real.exp (t * y k)) (fun k => Real.exp_pos _) h
  rw [← pulled_eq_cell] at h1
  refine ⟨ρ, h0, ?_, h1, h2⟩
  have := norm_le_two_of_coord (H.coord_le ((h1 ρ h0.le).2 le_rfl))
  rwa [norm_smul, he, mul_one, Real.norm_of_nonneg h0.le] at this

/-- **The first order part of the second difference.** -/
theorem Near.lintegral_pair_le (H : Near p q y s) (ht : |t| ≤ s) {Y : Plane → ℝ} {L : NNReal} {M : ℝ} (hY : LipschitzWith L Y)
    (h0 : ∀ x, ‖x‖ ≤ 2 → 0 ≤ Y x) (hM : ∀ x, ‖x‖ ≤ 2 → Y x ≤ M) :
    (∫⁻ x in pulled p q y t, ENNReal.ofReal (Y x)) + (∫⁻ x in pulled p q y (-t), ENNReal.ofReal (Y x)) ≤
      2 * (∫⁻ x in pulled p q y 0, ENNReal.ofReal (Y x)) + ENNReal.ofReal (10 ^ 6 * (L + M) * s * t ^ 2) := by
  have mF : ∀ t, Measurable ((pulled p q y t).indicator fun x => ENNReal.ofReal (Y x)) := fun t =>
    hY.continuous.measurable.ennreal_ofReal.indicator (isClosed_pulled p q y t).measurableSet
  have e : ∀ t, ∫⁻ x in pulled p q y t, ENNReal.ofReal (Y x) = ∫⁻ φ in Ioo (-Real.pi) Real.pi, ∫⁻ r in Ioi (0 : ℝ),
      ENNReal.ofReal r * (pulled p q y t).indicator (fun x => ENNReal.ofReal (Y x)) (r • unitVec φ) := fun t => by
    rw [lintegral_polar (mF t), lintegral_indicator (isClosed_pulled p q y t).measurableSet]
  have hu : Measurable fun p : ℝ × ℝ => p.2 • unitVec p.1 :=
    (continuous_snd.smul (continuous_unitVec.comp continuous_fst)).measurable
  have mg : ∀ t, Measurable fun φ => ∫⁻ r in Ioi (0 : ℝ),
      ENNReal.ofReal r * (pulled p q y t).indicator (fun x => ENNReal.ofReal (Y x)) (r • unitVec φ) := fun t => by
    have : Measurable fun z : ℝ × ℝ => ENNReal.ofReal z.2 * (pulled p q y t).indicator (fun x => ENNReal.ofReal (Y x)) (z.2 • unitVec z.1) :=
      (measurable_snd.ennreal_ofReal).mul ((mF t).comp hu)
    exact this.lintegral_prod_right'
  have M0 : 0 ≤ M := (h0 0 (by simp)).trans (hM 0 (by simp))
  have L0 : (0 : ℝ) ≤ L := L.2
  have s0 := H.pos
  have t0 := abs_nonneg t
  have hs8 := H.small
  set D := 10 ^ 5 * (L + M) * s * t ^ 2 with hD
  have D0 : 0 ≤ D := by positivity
  have key : ∀ φ, (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * (pulled p q y t).indicator (fun x => ENNReal.ofReal (Y x)) (r • unitVec φ)) +
      (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * (pulled p q y (-t)).indicator (fun x => ENNReal.ofReal (Y x)) (r • unitVec φ)) ≤
      2 * (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * (pulled p q y 0).indicator (fun x => ENNReal.ofReal (Y x)) (r • unitVec φ)) +
        ENNReal.ofReal D := fun φ => by
    have he : ‖unitVec φ‖ = 1 := norm_unitVec φ
    obtain ⟨a, a0, a2, ha, k, hk⟩ := H.exists_pulled_radius 0 he
    obtain ⟨b, b0, b2, hb, -⟩ := H.exists_pulled_radius t he
    obtain ⟨b', b0', b2', hb', -⟩ := H.exists_pulled_radius (-t) he
    have nn : ∀ ρ : ℝ, ρ ≤ 2 → ∀ r ∈ Icc 0 ρ, ‖r • unitVec φ‖ ≤ 2 := fun ρ hρ r hr => by
      rw [norm_smul, he, mul_one, Real.norm_of_nonneg hr.1]; exact hr.2.trans hρ
    rw [lintegral_ray_eq b0 hb hY.continuous fun r hr => h0 _ (nn b b2 r hr),
      lintegral_ray_eq b0' hb' hY.continuous fun r hr => h0 _ (nn b' b2' r hr),
      lintegral_ray_eq a0 ha hY.continuous fun r hr => h0 _ (nn a a2 r hr)]
    have ip : ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ 2 → 0 ≤ ∫ r in 0..ρ, r * Y (r • unitVec φ) := fun ρ h h2 =>
      intervalIntegral.integral_nonneg h fun r hr => mul_nonneg hr.1 (h0 _ (nn ρ h2 r hr))
    have two : ∀ z : ℝ, 2 * ENNReal.ofReal z = ENNReal.ofReal (2 * z) := fun z => by
      rw [ENNReal.ofReal_mul two_pos.le]; simp
    rw [← ENNReal.ofReal_add (ip b b0.le b2) (ip b' b0'.le b2'), two, ← ENNReal.ofReal_add (mul_nonneg two_pos.le (ip a a0.le a2)) D0]
    refine ENNReal.ofReal_le_ofReal ?_
    set ε := 40 * s * |t| with hε
    have ε0 : 0 ≤ ε := by positivity
    have ε1 : ε ≤ 1 := by nlinarith
    have hE : Real.exp ε ≤ 1 + 2 * ε := by
      have := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := ε) (by rwa [abs_of_nonneg ε0]))).2
      nlinarith
    -- comparison of the radii
    have cmp : ∀ t', |t'| = |t| → ∀ ρ : ℝ, 0 < ρ → ρ ≤ 2 → (∀ a : ℝ, 0 ≤ a → (a • unitVec φ ∈ pulled p q y t' ↔ a ≤ ρ)) →
        |ρ - a| ≤ 160 * s * |t| := fun t' ht' ρ hρ hρ2 h => by
      have ht1 : |t'| ≤ s := by rw [ht']; exact ht
      have c1 := H.smul_mem_pulled ht1 ((ha a a0.le).2 le_rfl)
      have c2 := H.smul_mem_zero ht1 ((h ρ hρ.le).2 le_rfl)
      rw [ht', smul_smul, h _ (by positivity), Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)] at c1
      rw [ht', smul_smul, ha _ (by positivity), Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)] at c2
      have d1 := mul_le_mul_of_nonneg_right hE hρ.le
      have d2 := mul_le_mul_of_nonneg_right hE a0.le
      have d3 := mul_le_mul_of_nonneg_left hρ2 ε0
      have d4 := mul_le_mul_of_nonneg_left a2 ε0
      rw [abs_le]; constructor <;> linarith
    have m1 := cmp t rfl b b0 b2 hb
    have m2 := cmp (-t) (abs_neg t) b' b0' b2' hb'
    have ht12 : |t| ≤ 1 / 2 := by linarith
    -- the product of the radii
    have m3 : b * b' ≤ a ^ 2 + 1024 * s * t ^ 2 := by
      have hka : |p k * (a • unitVec φ) 0 + q k * (a • unitVec φ) 1| = 1 := by simpa [fval] using hk
      have hx := (ha a a0.le).2 le_rfl
      have r1 : (b / a) • (a • unitVec φ) ∈ pulled p q y t := by
        rw [smul_smul, div_mul_cancel₀ _ a0.ne']; exact (hb b b0.le).2 le_rfl
      have r2 : (b' / a) • (a • unitVec φ) ∈ pulled p q y (-t) := by
        rw [smul_smul, div_mul_cancel₀ _ a0.ne']; exact (hb' b' b0'.le).2 le_rfl
      have r3 := H.radii_mul_le ht12 hx hka (div_pos b0 a0).le (div_pos b0' a0).le r1 r2
      have r4 : b * b' * (1 - 128 * s * t ^ 2) ≤ a ^ 2 := by
        rw [div_mul_div_comm, div_mul_eq_mul_div, div_le_one (by positivity)] at r3
        linarith
      have r5 : b * b' ≤ 4 := by nlinarith
      have r6 : 0 ≤ s * t ^ 2 := by positivity
      nlinarith [mul_le_mul_of_nonneg_right r5 r6]
    have hL : ∀ r ∈ Icc (0 : ℝ) 2, ∀ r' ∈ Icc (0 : ℝ) 2, |Y (r • unitVec φ) - Y (r' • unitVec φ)| ≤ L * |r - r'| := fun r _ r' _ => by
      have := hY.dist_le_mul (r • unitVec φ) (r' • unitVec φ)
      rwa [Real.dist_eq, dist_eq_norm, ← sub_smul, norm_smul, he, mul_one, Real.norm_eq_abs] at this
    have na := nn a a2 a ⟨a0.le, le_rfl⟩
    have fin := ray_pair_le (g := fun r => Y (r • unitVec φ)) (hY.continuous.comp (continuous_id.smul continuous_const)) a0.le a2 b0.le b2
      b0'.le b2' hL L0 (h0 _ na) (hM _ na) m1 m2 m3 (by positivity)
    refine fin.trans ?_
    have st : s ^ 2 * t ^ 2 ≤ s * t ^ 2 / 8 := by nlinarith [mul_nonneg s0.le (sq_nonneg t)]
    have e2 : (160 * s * |t|) ^ 2 = 25600 * (s ^ 2 * t ^ 2) := by rw [mul_pow, mul_pow, sq_abs]; ring
    rw [e2]
    have w1 := mul_le_mul_of_nonneg_left st (by positivity : 0 ≤ 4 * (L : ℝ) + 2 * M)
    have w2 : 0 ≤ (L : ℝ) * (s * t ^ 2) := by positivity
    have w3 : 0 ≤ M * (s * t ^ 2) := by positivity
    rw [hD]
    linarith
  rw [e, e, e, ← lintegral_add_left (mg t), ← lintegral_const_mul _ (mg 0)]
  refine (lintegral_mono key).trans ?_
  rw [lintegral_add_right _ measurable_const, lintegral_const_mul _ (mg 0)]
  refine add_le_add le_rfl ?_
  rw [setLIntegral_const, Real.volume_Ioo, ← ENNReal.ofReal_mul D0]
  refine ENNReal.ofReal_le_ofReal ?_
  have := Real.pi_lt_four
  have := mul_le_mul_of_nonneg_left (by linarith : Real.pi - -Real.pi ≤ 10) D0
  rw [hD] at this ⊢
  linarith

end InverseConstants
