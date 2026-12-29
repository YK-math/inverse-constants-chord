/-
Copyright (c) 2026 YK-math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: YK-math
-/
module

public import InverseConstants.StretchSecond

@[expose] public section

/-!
# Bodies close to a square that move almost like a stretch

A body is given by constraints `|p k * x 0 + q k * x 1| ≤ 1` with `|p k| + |q k|` close to `1`, and the logarithms of the
constraints move with velocities close to `|p k| - |q k|`. After the inverse of the stretch the moving body stays
between two dilates of the body with factors close to `1`, and the product of the two radii in opposite times is at most
the square of the radius up to a small multiple of the square of the time.
-/

open Set Filter Topology MeasureTheory

namespace InverseConstants

/-- The convex set of the constraints `|p k * x 0 + q k * x 1| ≤ r k`. -/
def pcell {ι : Type} (p q r : ι → ℝ) : Set Plane := {x | ∀ k, |p k * x 0 + q k * x 1| ≤ r k}

/-- The forms and velocities are close to those of the square under the stretch. -/
structure Near {ι : Type} (p q y : ι → ℝ) (s : ℝ) : Prop where
  pos : 0 < s
  small : 8 * s ≤ 1
  sum_le : ∀ k, |p k| + |q k| ≤ 1 + 8 * s
  vel : ∀ k, |y k - (|p k| - |q k|)| ≤ 14 * s
  vel_le : ∀ k, |y k| ≤ 1
  first : ∃ i, p i = 1 ∧ q i = 0 ∧ y i = 1
  second : ∃ j, p j = 0 ∧ q j = 1 ∧ y j = -1

/-- The body at time `t`, moved back by the stretch. -/
noncomputable def pulled {ι : Type} (p q y : ι → ℝ) (t : ℝ) : Set Plane :=
  stretch t ⁻¹' pcell p q fun k => Real.exp (t * y k)

/-- Near the edge the velocity of the stretch is almost constant. -/
lemma abs_diff_le {a b P Q s : ℝ} (ha : |a| ≤ P) (hb : |b| ≤ Q) (h : P + Q ≤ 1 + 8 * s) (hv : 1 - 8 * s ≤ a + b) :
    |a - b - (P - Q)| ≤ 16 * s := by
  have h1 := (abs_le.1 ha).2
  have h2 := (abs_le.1 hb).2
  rw [abs_le]; constructor <;> linarith

lemma abs_form_sub_le {a b t : ℝ} (h : |a| + |b| ≤ 2) (ht : |t| ≤ 1) :
    |a * Real.exp t + b * Real.exp (-t) - (a + b) - t * (a - b)| ≤ 2 * t ^ 2 := by
  have h1 := Real.abs_exp_sub_one_sub_id_le ht
  have h2 := Real.abs_exp_sub_one_sub_id_le (x := -t) (by rwa [abs_neg])
  rw [neg_sq] at h2
  have e : a * Real.exp t + b * Real.exp (-t) - (a + b) - t * (a - b) =
      a * (Real.exp t - 1 - t) + b * (Real.exp (-t) - 1 - -t) := by ring
  rw [e]
  calc _ ≤ |a| * |Real.exp t - 1 - t| + |b| * |Real.exp (-t) - 1 - -t| := by
        rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
    _ ≤ |a| * t ^ 2 + |b| * t ^ 2 := add_le_add (mul_le_mul_of_nonneg_left h1 (abs_nonneg _))
        (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
    _ ≤ 2 * t ^ 2 := by rw [← add_mul]; exact mul_le_mul_of_nonneg_right h (sq_nonneg _)

section Reals

variable {a b P Q y s t : ℝ}

lemma form_le (hs : 0 < s) (hs1 : 8 * s ≤ 1) (ha : |a| ≤ P) (hb : |b| ≤ Q) (h : P + Q ≤ 1 + 8 * s) (hy : |y - (P - Q)| ≤ 14 * s)
    (hy1 : |y| ≤ 1) (ht : |t| ≤ s) (hv : 0 ≤ a + b) (hv1 : a + b ≤ 1) :
    |a * Real.exp t + b * Real.exp (-t)| ≤ Real.exp (t * y) * Real.exp (40 * s * |t|) := by
  have hab : |a| + |b| ≤ 2 := by linarith
  have hF := abs_le.1 (abs_form_sub_le hab (ht.trans (by linarith)))
  have t0 := abs_nonneg t
  have t2 : t ^ 2 ≤ s * |t| := by rw [← sq_abs, sq]; exact mul_le_mul_of_nonneg_right ht t0
  have ty : |t * y| ≤ |t| := by rw [abs_mul]; exact mul_le_of_le_one_right t0 hy1
  have ty' := abs_le.1 ty
  have hw : |t * (a - b)| ≤ 2 * |t| := by
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right ((abs_sub _ _).trans hab) t0
  have hw' := abs_le.1 hw
  have st : s * |t| ≤ |t| / 8 := by nlinarith
  rw [← Real.exp_add]
  have hE := Real.add_one_le_exp (t * y + 40 * s * |t|)
  have sp : 0 ≤ s * |t| := by positivity
  rw [abs_le]
  constructor
  · linarith [hF.1, hw'.1]
  · refine le_trans ?_ hE
    by_cases hc : 1 - 8 * s ≤ a + b
    · have h1 := abs_diff_le ha hb h hc
      have h2 : |t * (a - b) - t * y| ≤ 30 * s * |t| := by
        rw [← mul_sub, abs_mul, mul_comm]
        refine mul_le_mul_of_nonneg_right ?_ t0
        have := abs_sub_le (a - b) (P - Q) y
        rw [abs_sub_comm (P - Q) y] at this
        linarith
      linarith [hF.2, (abs_le.1 h2).2]
    · rw [not_le] at hc
      have : |t| * 5 ≤ 8 * s := by linarith
      linarith [hF.2, hw'.2]

lemma form_ge (hs : 0 < s) (hs1 : 8 * s ≤ 1) (ha : |a| ≤ P) (hb : |b| ≤ Q) (h : P + Q ≤ 1 + 8 * s) (hy : |y - (P - Q)| ≤ 14 * s)
    (hy1 : |y| ≤ 1) (ht : |t| ≤ s) (hg : |a * Real.exp t + b * Real.exp (-t)| ≤ Real.exp (t * y)) :
    a + b ≤ Real.exp (40 * s * |t|) := by
  have hab : |a| + |b| ≤ 2 := by linarith
  have hF := abs_le.1 (abs_form_sub_le hab (ht.trans (by linarith)))
  have t0 := abs_nonneg t
  have t2 : t ^ 2 ≤ s * |t| := by rw [← sq_abs, sq]; exact mul_le_mul_of_nonneg_right ht t0
  have ty : |t * y| ≤ |t| := by rw [abs_mul]; exact mul_le_of_le_one_right t0 hy1
  have hE := Real.add_one_le_exp (40 * s * |t|)
  have sp : 0 ≤ s * |t| := by positivity
  refine le_trans ?_ hE
  by_cases hc : 1 - 8 * s ≤ a + b
  · have h1 := abs_diff_le ha hb h hc
    have h2 : |t * (a - b) - t * y| ≤ 30 * s * |t| := by
      rw [← mul_sub, abs_mul, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ t0
      have := abs_sub_le (a - b) (P - Q) y
      rw [abs_sub_comm (P - Q) y] at this
      linarith
    have h3 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (ty.trans (ht.trans (by linarith))))).2
    have h4 : (t * y) ^ 2 ≤ t ^ 2 := by rw [← sq_abs, ← sq_abs t]; exact pow_le_pow_left₀ (abs_nonneg _) ty 2
    linarith [(abs_le.1 hg).2, hF.1, (abs_le.1 h2).1]
  · rw [not_le] at hc; linarith

/-- The product of the values of the form at two opposite times. -/
lemma form_mul_ge (hs : 0 < s) (hs1 : 8 * s ≤ 1) (ha : |a| ≤ P) (hb : |b| ≤ Q) (h : P + Q ≤ 1 + 8 * s) (ht : |t| ≤ 1 / 2)
    (hv : a + b = 1) :
    1 - 128 * s * t ^ 2 ≤ (a * Real.exp t + b * Real.exp (-t)) * (a * Real.exp (-t) + b * Real.exp t) := by
  have h1 := (abs_le.1 ha).2
  have h2 := (abs_le.1 hb).2
  have hP := (abs_nonneg _).trans ha
  have hQ := (abs_nonneg _).trans hb
  have a1 : -(8 * s) ≤ a := by linarith
  have b1 : -(8 * s) ≤ b := by linarith
  have hab : -(16 * s) ≤ a * b := by
    rcases le_total 0 a with h3 | h3 <;> rcases le_total 0 b with h4 | h4
    · nlinarith [mul_nonneg h3 h4]
    · nlinarith
    · nlinarith
    · nlinarith
  have hc := cosh_sub_one_le ht
  have hc1 := Real.one_le_cosh (2 * t)
  have e : (a * Real.exp t + b * Real.exp (-t)) * (a * Real.exp (-t) + b * Real.exp t) =
      1 + 2 * (a * b) * (Real.cosh (2 * t) - 1) := by
    have e1 : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
    have e2 : 2 * Real.cosh (2 * t) = Real.exp t * Real.exp t + Real.exp (-t) * Real.exp (-t) := by
      rw [Real.cosh_eq, ← Real.exp_add, ← Real.exp_add]; ring_nf
    linear_combination (a ^ 2 + b ^ 2) * e1 - a * b * e2 + (a + b + 1) * hv
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_right hab (by linarith : 0 ≤ Real.cosh (2 * t) - 1), mul_le_mul_of_nonneg_left hc hs.le]

end Reals

variable {ι : Type} {p q y : ι → ℝ} {s t : ℝ}

lemma cell_neg {r : ι → ℝ} {x : Plane} (hx : x ∈ pcell p q r) : -x ∈ pcell p q r := fun k => by
  have := hx k
  rw [← abs_neg] at this
  convert this using 2
  simp; ring

lemma mem_pulled {x : Plane} : x ∈ pulled p q y t ↔
    ∀ k, |p k * x 0 * Real.exp t + q k * x 1 * Real.exp (-t)| ≤ Real.exp (t * y k) := by
  refine forall_congr' fun k => ?_
  simp only [stretch_zero_apply, stretch_one_apply]
  ring_nf

lemma pulled_zero : pulled p q y 0 = pcell p q fun _ => 1 := by
  ext x; simp [mem_pulled, pcell]

namespace Near

variable (H : Near p q y s)
include H

lemma coord_le {x : Plane} (hx : x ∈ pulled p q y t) : |x 0| ≤ 1 ∧ |x 1| ≤ 1 := by
  rw [mem_pulled] at hx
  obtain ⟨i, h1, h2, h3⟩ := H.first
  obtain ⟨j, h4, h5, h6⟩ := H.second
  have hi := hx i
  have hj := hx j
  rw [h1, h2, h3] at hi
  rw [h4, h5, h6] at hj
  simp only [one_mul, zero_mul, add_zero, zero_add, mul_one, mul_neg] at hi hj
  rw [abs_mul, abs_of_pos (Real.exp_pos _)] at hi hj
  exact ⟨le_of_mul_le_mul_right (by rwa [one_mul]) (Real.exp_pos t), le_of_mul_le_mul_right (by rwa [one_mul]) (Real.exp_pos (-t))⟩

omit H in
lemma abs_terms {x : Plane} (h : |x 0| ≤ 1 ∧ |x 1| ≤ 1) (k : ι) : |p k * x 0| ≤ |p k| ∧ |q k * x 1| ≤ |q k| := by
  rw [abs_mul, abs_mul]
  exact ⟨mul_le_of_le_one_right (abs_nonneg _) h.1, mul_le_of_le_one_right (abs_nonneg _) h.2⟩

/-- The body at time `t` contains a dilate of the body. -/
lemma smul_mem_pulled (ht : |t| ≤ s) {x : Plane} (hx : x ∈ pulled p q y 0) :
    Real.exp (-(40 * s * |t|)) • x ∈ pulled p q y t := by
  have key : ∀ x ∈ pulled p q y 0, ∀ k, 0 ≤ p k * x 0 + q k * x 1 →
      |p k * x 0 * Real.exp t + q k * x 1 * Real.exp (-t)| ≤ Real.exp (t * y k) * Real.exp (40 * s * |t|) := fun x hx k h0 => by
    have hc := abs_terms (p := p) (q := q) (H.coord_le hx) k
    have h1 : p k * x 0 + q k * x 1 ≤ 1 := by
      rw [pulled_zero] at hx; exact (le_abs_self _).trans (hx k)
    exact form_le H.pos H.small hc.1 hc.2 (H.sum_le k) (H.vel k) (H.vel_le k) ht h0 h1
  have key2 : ∀ k, |p k * x 0 * Real.exp t + q k * x 1 * Real.exp (-t)| ≤ Real.exp (t * y k) * Real.exp (40 * s * |t|) := fun k => by
    rcases le_total 0 (p k * x 0 + q k * x 1) with h | h
    · exact key x hx k h
    · have hx' : -x ∈ pulled p q y 0 := by rw [pulled_zero] at hx ⊢; exact cell_neg hx
      have := key (-x) hx' k (by simp only [PiLp.neg_apply]; linarith)
      rw [← abs_neg] at this
      convert this using 2
      simp; ring
  rw [mem_pulled]
  intro k
  have := key2 k
  simp only [PiLp.smul_apply, smul_eq_mul]
  rw [show p k * (Real.exp (-(40 * s * |t|)) * x 0) * Real.exp t + q k * (Real.exp (-(40 * s * |t|)) * x 1) * Real.exp (-t) =
    Real.exp (-(40 * s * |t|)) * (p k * x 0 * Real.exp t + q k * x 1 * Real.exp (-t)) by ring, abs_mul, abs_of_pos (Real.exp_pos _),
    Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _), mul_comm (Real.exp (40 * s * |t|))]
  exact this

/-- The body at time `t` is contained in a dilate of the body. -/
lemma smul_mem_zero (ht : |t| ≤ s) {x : Plane} (hx : x ∈ pulled p q y t) :
    Real.exp (-(40 * s * |t|)) • x ∈ pulled p q y 0 := by
  have hc := fun k => abs_terms (p := p) (q := q) (H.coord_le hx) k
  rw [mem_pulled] at hx
  have key : ∀ k, |p k * x 0 + q k * x 1| ≤ Real.exp (40 * s * |t|) := fun k => by
    refine abs_le.2 ⟨?_, form_ge H.pos H.small (hc k).1 (hc k).2 (H.sum_le k) (H.vel k) (H.vel_le k) ht (hx k)⟩
    have h1 := form_ge (a := -(p k * x 0)) (b := -(q k * x 1)) H.pos H.small (by rw [abs_neg]; exact (hc k).1)
      (by rw [abs_neg]; exact (hc k).2) (H.sum_le k) (H.vel k) (H.vel_le k) ht (by
        rw [← abs_neg]; convert hx k using 2; ring)
    linarith
  rw [pulled_zero]
  intro k
  simp only [PiLp.smul_apply, smul_eq_mul]
  rw [show p k * (Real.exp (-(40 * s * |t|)) * x 0) + q k * (Real.exp (-(40 * s * |t|)) * x 1) =
    Real.exp (-(40 * s * |t|)) * (p k * x 0 + q k * x 1) by ring, abs_mul, abs_of_pos (Real.exp_pos _), Real.exp_neg,
    inv_mul_le_iff₀ (Real.exp_pos _), mul_one]
  exact key k

/-- The product of the radii at two opposite times. -/
lemma radii_mul_le (ht : |t| ≤ 1 / 2) {x : Plane} (hx : x ∈ pulled p q y 0) {k : ι} (hk : |p k * x 0 + q k * x 1| = 1) {r r' : ℝ}
    (hr : 0 ≤ r) (hr' : 0 ≤ r') (h1 : r • x ∈ pulled p q y t) (h2 : r' • x ∈ pulled p q y (-t)) :
    r * r' * (1 - 128 * s * t ^ 2) ≤ 1 := by
  have hc := abs_terms (p := p) (q := q) (H.coord_le hx) k
  have hprod : 1 - 128 * s * t ^ 2 ≤ (p k * x 0 * Real.exp t + q k * x 1 * Real.exp (-t)) *
      (p k * x 0 * Real.exp (-t) + q k * x 1 * Real.exp t) := by
    rcases (abs_eq zero_le_one).1 hk with h | h
    · exact form_mul_ge H.pos H.small hc.1 hc.2 (H.sum_le k) ht h
    · have := form_mul_ge (a := -(p k * x 0)) (b := -(q k * x 1)) H.pos H.small (by rw [abs_neg]; exact hc.1)
        (by rw [abs_neg]; exact hc.2) (H.sum_le k) ht (by linarith)
      linarith
  have g1 := mem_pulled.1 h1 k
  have g2 := mem_pulled.1 h2 k
  simp only [PiLp.smul_apply, smul_eq_mul, neg_neg] at g1 g2
  set A := p k * x 0 * Real.exp t + q k * x 1 * Real.exp (-t) with hA
  set B := p k * x 0 * Real.exp (-t) + q k * x 1 * Real.exp t with hB
  rw [show p k * (r * x 0) * Real.exp t + q k * (r * x 1) * Real.exp (-t) = r * A by rw [hA]; ring] at g1
  rw [show p k * (r' * x 0) * Real.exp (-t) + q k * (r' * x 1) * Real.exp t = r' * B by rw [hB]; ring] at g2
  have g3 := mul_le_mul g1 g2 (abs_nonneg _) (Real.exp_pos _).le
  rw [← abs_mul, ← Real.exp_add, show t * y k + -t * y k = 0 by ring, Real.exp_zero] at g3
  have g4 := (le_abs_self _).trans g3
  calc r * r' * (1 - 128 * s * t ^ 2) ≤ r * r' * (A * B) := mul_le_mul_of_nonneg_left hprod (mul_nonneg hr hr')
    _ ≤ 1 := by linarith

end Near

end InverseConstants
