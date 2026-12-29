module

public import InverseConstants.TrigBody

@[expose] public section

/-!
# The first variation close to the disk

The mass of `B - r` under the cone chord measure of the body with logarithmic support function `s r` is estimated to first order in
`s`. The coefficients of the disk form appear.
-/

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace InverseConstants

variable {M : ℕ} {a : ℕ → ℝ} {s q : ℝ}

/-! ### Elementary estimates -/

lemma rpow_one_add_le {p x : ℝ} (hx : -1 ≤ x) (hp0 : 0 ≤ p) (hp : p ≤ 2) : (1 + x) ^ p ≤ 1 + p * x + x ^ 2 := by
  rcases le_total p 1 with h | h
  · have := rpow_one_add_le_one_add_mul_self hx hp0 h
    nlinarith [sq_nonneg x]
  · rcases hx.eq_or_lt with rfl | hx'
    · rw [show (1 : ℝ) + -1 = 0 by norm_num, Real.zero_rpow (by linarith)]; linarith
    have h1 : 0 < 1 + x := by linarith
    have h2 := rpow_one_add_le_one_add_mul_self hx (by linarith : 0 ≤ p - 1) (by linarith)
    have e : (1 + x) ^ p = (1 + x) * (1 + x) ^ (p - 1) := by
      rw [← Real.rpow_one_add' h1.le (by linarith)]; congr 1; ring
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left h2 h1.le, sq_nonneg x]

lemma abs_exp_facts {X y : ℝ} (hX : |X| ≤ y) (hy : y ≤ 1 / 20) :
    |Real.exp X - 1 - X| ≤ y ^ 2 ∧ |Real.exp X - 1| ≤ 2 * y ∧ Real.exp X ≤ 3 ∧ Real.exp (2 * X) ≤ 1 + 2 * X + 4 * y ^ 2 := by
  have h0 := abs_nonneg X
  have hs : X ^ 2 ≤ y ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ h0 hX 2
  have h1 := Real.abs_exp_sub_one_sub_id_le (x := X) (by linarith)
  have h2 := Real.abs_exp_sub_one_le (x := X) (by linarith)
  have h3 := Real.abs_exp_sub_one_sub_id_le (x := 2 * X) (by rw [abs_mul, abs_two]; linarith)
  refine ⟨h1.trans hs, h2.trans (by linarith), ?_, ?_⟩
  · linarith [(abs_le.1 h2).2]
  · nlinarith [(abs_le.1 h3).2]

lemma abs_mul_le_of {x z α β : ℝ} (hx : |x| ≤ α) (hz : |z| ≤ β) : |x * z| ≤ α * β := by
  rw [abs_mul]; exact mul_le_mul hx hz (abs_nonneg _) ((abs_nonneg _).trans hx)

lemma second_order {X X1 X2 G k p y : ℝ} (hX : |X| ≤ y) (hX1 : |X1| ≤ y) (hX2 : |X2| ≤ y) (hG : |G| ≤ 2 * y) (hk : |k| ≤ 6 * y ^ 2)
    (hy : y ≤ 1 / 20) (hp0 : 0 ≤ p) (hp : p ≤ 2) :
    (1 + G + k) ^ p * (Real.exp X * (Real.exp X + Real.exp X * (X2 + X1 ^ 2))) ≤ 1 + (2 * X + X2 + p * G) + 50 * y ^ 2 := by
  have y0 : 0 ≤ y := (abs_nonneg X).trans hX
  have y2 : y ^ 2 ≤ y / 20 := by nlinarith
  have hx : |G + k| ≤ 23 / 10 * y := (abs_add_le _ _).trans (by linarith)
  have hxs : (G + k) ^ 2 ≤ 6 * y ^ 2 := by
    rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) hx 2).trans (by nlinarith)
  have hpk : p * k ≤ 12 * y ^ 2 := by
    have := abs_mul_le_of (by rwa [abs_of_nonneg hp0] : |p| ≤ 2) hk
    linarith [(abs_le.1 this).2]
  have hpG : |p * G| ≤ 4 * y := by
    have := abs_mul_le_of (by rwa [abs_of_nonneg hp0] : |p| ≤ 2) hG
    linarith
  have a1 : (1 + G + k) ^ p ≤ 1 + p * G + 18 * y ^ 2 := by
    have := rpow_one_add_le (x := G + k) (by linarith [(abs_le.1 hx).1]) hp0 hp
    rw [add_assoc]; linarith
  obtain ⟨-, -, -, h4⟩ := abs_exp_facts hX hy
  have hX1s : X1 ^ 2 ≤ y ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hX1 2
  have b0 : 0 ≤ 1 + X2 + X1 ^ 2 := by linarith [(abs_le.1 hX2).1, sq_nonneg X1]
  have hXX : X * X2 ≤ y * y := (le_abs_self _).trans (abs_mul_le_of hX hX2)
  have y3 : y ^ 2 * y ≤ y ^ 2 / 20 := by nlinarith [sq_nonneg y]
  have y4 : y ^ 2 * y ^ 2 ≤ y ^ 2 / 400 := by nlinarith [sq_nonneg y]
  have a2 : Real.exp X * (Real.exp X + Real.exp X * (X2 + X1 ^ 2)) ≤ 1 + 2 * X + X2 + 8 * y ^ 2 := by
    have e : Real.exp X * (Real.exp X + Real.exp X * (X2 + X1 ^ 2)) = Real.exp (2 * X) * (1 + X2 + X1 ^ 2) := by
      rw [two_mul, Real.exp_add]; ring
    rw [e]
    have b1 : 0 ≤ 1 + 2 * X + 4 * y ^ 2 := (Real.exp_pos _).le.trans h4
    refine (mul_le_mul_of_nonneg_right h4 b0).trans ((mul_le_mul_of_nonneg_left (by linarith : 1 + X2 + X1 ^ 2 ≤ 1 + X2 + y ^ 2) b1).trans ?_)
    have c1 : X * y ^ 2 ≤ y ^ 2 * y := by nlinarith [(abs_le.1 hX).2, sq_nonneg y]
    have c2 : y ^ 2 * X2 ≤ y ^ 2 * y := by nlinarith [(abs_le.1 hX2).2, sq_nonneg y]
    nlinarith
  have b3 : 0 ≤ 1 + p * G + 18 * y ^ 2 := by linarith [(abs_le.1 hpG).1, sq_nonneg y]
  have b4 : 0 ≤ Real.exp X * (Real.exp X + Real.exp X * (X2 + X1 ^ 2)) := by
    have e : Real.exp X * (Real.exp X + Real.exp X * (X2 + X1 ^ 2)) = Real.exp X * (Real.exp X * (1 + X2 + X1 ^ 2)) := by ring
    rw [e]; positivity
  refine (mul_le_mul a1 a2 b4 b3).trans ?_
  have hT : |2 * X + X2| ≤ 3 * y := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_two]; linarith
  have d1 : p * G * (2 * X + X2) ≤ 12 * y ^ 2 := by
    have := (le_abs_self _).trans (abs_mul_le_of hpG hT)
    linarith
  have d2 : y ^ 2 * (2 * X + X2) ≤ 3 * (y ^ 2 * y) := by nlinarith [(abs_le.1 hT).2, sq_nonneg y]
  have d3 : p * G * y ^ 2 ≤ 4 * (y ^ 2 * y) := by nlinarith [(abs_le.1 hpG).2, sq_nonneg y]
  nlinarith

/-! ### The gap of the test functions -/

lemma gap_trig (φ t : ℝ) : gap (trig M a) (trig1 M a) φ t = ∑ i ∈ Finset.range M,
    a i * ((Real.cos (freq i * t) - Real.cos t) * Real.cos (freq i * φ) + (freq i * Real.sin t - Real.sin (freq i * t)) * Real.sin (freq i * φ)) := by
  rw [gap, trig, trig, trig1, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_add, Real.cos_add]; ring

/-- The cosine coefficients of the first order term. -/
noncomputable def cosCo (a : ℕ → ℝ) (q t : ℝ) (i : ℕ) : ℝ :=
  a i * (2 - freq i ^ 2 + (q - 1) * ((Real.cos (freq i * t) - Real.cos t) / (1 - Real.cos t)))

/-- The sine coefficients of the first order term. -/
noncomputable def sinCo (a : ℕ → ℝ) (q t : ℝ) (i : ℕ) : ℝ :=
  a i * ((q - 1) * ((freq i * Real.sin t - Real.sin (freq i * t)) / (1 - Real.cos t)))

/-- The first order term. -/
noncomputable def firstOrder (M : ℕ) (a : ℕ → ℝ) (q φ t : ℝ) : ℝ :=
  ∑ i ∈ Finset.range M, (cosCo a q t i * Real.cos (freq i * φ) + sinCo a q t i * Real.sin (freq i * φ))

lemma firstOrder_eq (φ t : ℝ) : firstOrder M a q φ t =
    2 * trig M a φ + trig2 M a φ + (q - 1) * (gap (trig M a) (trig1 M a) φ t / (1 - Real.cos t)) := by
  rw [gap_trig, trig, trig2, firstOrder, Finset.mul_sum, Finset.sum_div, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [cosCo, sinCo]; ring

lemma gap_trig_le (φ t : ℝ) : |gap (trig M a) (trig1 M a) φ t| ≤ 2 * trigBd M a * (1 - Real.cos t) :=
  abs_gap_le hasDerivAt_trig hasDerivAt_trig1 (fun x => by rw [two_mul, ← add_assoc, trig_periodic, trig_periodic])
    (fun x => (abs_add_le _ _).trans (by linarith [abs_trig_le (M := M) (a := a) x, abs_trig2_le (M := M) (a := a) x])) φ t

/-- The remainder of the support function. -/
lemma gap_expS_le (h0 : 0 ≤ s) (hs : s * trigBd M a ≤ 1 / 20) (φ t : ℝ) :
    |gap (expS M a s) (expS1 M a s) φ t - (1 - Real.cos t) - s * gap (trig M a) (trig1 M a) φ t| ≤
      6 * (s * trigBd M a) ^ 2 * (1 - Real.cos t) := by
  have H := isSmoothSupp_expS h0 (by linarith : s * trigBd M a < 1)
  have b : ∀ {z : ℝ}, |z| ≤ trigBd M a → |s * z| ≤ s * trigBd M a := fun hz => by
    rw [abs_mul, abs_of_nonneg h0]; exact mul_le_mul_of_nonneg_left hz h0
  have := abs_gap_le (f := fun x => expS M a s x - 1 - s * trig M a x) (f1 := fun x => expS1 M a s x - s * trig1 M a x)
    (f2 := fun x => expS2 M a s x - s * trig2 M a x) (m := 6 * (s * trigBd M a) ^ 2)
    (fun x => ((H.d1 x).sub_const 1).sub ((hasDerivAt_trig x).const_mul s))
    (fun x => (H.d2 x).sub ((hasDerivAt_trig1 x).const_mul s))
    (fun x => by rw [H.per_two, two_mul, ← add_assoc, trig_periodic, trig_periodic]) (fun x => ?_) φ t
  · refine (le_of_eq ?_).trans this
    congr 1; unfold gap; ring
  · have hX := b (abs_trig_le (M := M) (a := a) x)
    have hX1 := b (abs_trig1_le (M := M) (a := a) x)
    have hX2 := b (abs_trig2_le (M := M) (a := a) x)
    simp only [expS, expS2]
    set y := s * trigBd M a
    set X := s * trig M a x
    set X1 := s * trig1 M a x
    set X2 := s * trig2 M a x
    obtain ⟨h1, h2, h3, -⟩ := abs_exp_facts hX hs
    have hX1s : X1 ^ 2 ≤ y ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hX1 2
    have e : Real.exp X - 1 - X + (Real.exp X * (X2 + X1 ^ 2) - X2) = (Real.exp X - 1 - X) + (Real.exp X - 1) * X2 + Real.exp X * X1 ^ 2 := by
      ring
    have h5 := abs_mul_le_of h2 hX2
    have h6 : |Real.exp X * X1 ^ 2| ≤ 3 * y ^ 2 :=
      abs_mul_le_of (by rwa [abs_of_pos (Real.exp_pos X)]) (by rwa [abs_of_nonneg (sq_nonneg X1)])
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    nlinarith

lemma one_sub_cos_eq (t : ℝ) : 1 - Real.cos t = circDist t * Real.sin (t / 2) := by
  have h2 := Real.sin_sq_eq_half_sub (t / 2)
  rw [show 2 * (t / 2) = t by ring] at h2
  rw [circDist, mul_assoc, ← sq, h2]; ring

/-- The pointwise upper bound of the density. -/
noncomputable def massBd (M : ℕ) (a : ℕ → ℝ) (q s φ t : ℝ) : ℝ :=
  circDist t ^ (q - 1) * ((trigBd M a - trig M a φ) * (1 + s * firstOrder M a q φ t) + 100 * trigBd M a ^ 3 * s ^ 2)

lemma density_le (hq : q ∈ Icc (1 : ℝ) 3) (h0 : 0 ≤ s) (hs : s * trigBd M a ≤ 1 / 20) (φ : ℝ) {t : ℝ} (ht : t ∈ Ioo 0 (2 * Real.pi)) :
    (gap (expS M a s) (expS1 M a s) φ t / Real.sin (t / 2)) ^ (q - 1) *
      angWeight (expS M a s) (expS2 M a s) (fun θ => trigBd M a - trigDir M a θ) φ ≤ massBd M a q s φ t := by
  have b : ∀ {z : ℝ}, |z| ≤ trigBd M a → |s * z| ≤ s * trigBd M a := fun hz => by
    rw [abs_mul, abs_of_nonneg h0]; exact mul_le_mul_of_nonneg_left hz h0
  have hB := trigBd_pos M a
  have h6 : 0 < Real.sin (t / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.2])
  have hd := circDist_pos ht
  have hc : 0 < 1 - Real.cos t := by rw [one_sub_cos_eq]; positivity
  set g := gap (trig M a) (trig1 M a) φ t with hg
  set k := (gap (expS M a s) (expS1 M a s) φ t - (1 - Real.cos t) - s * g) / (1 - Real.cos t) with hk
  have hk' : |k| ≤ 6 * (s * trigBd M a) ^ 2 := by
    rw [hk, abs_div, abs_of_pos hc, div_le_iff₀ hc]; exact gap_expS_le h0 hs φ t
  have hG : |s * (g / (1 - Real.cos t))| ≤ 2 * (s * trigBd M a) := by
    have : |g / (1 - Real.cos t)| ≤ 2 * trigBd M a := by
      rw [abs_div, abs_of_pos hc, div_le_iff₀ hc]; exact gap_trig_le φ t
    rw [abs_mul, abs_of_nonneg h0]; nlinarith
  have e1 : gap (expS M a s) (expS1 M a s) φ t / Real.sin (t / 2) = circDist t * (1 + s * (g / (1 - Real.cos t)) + k) := by
    rw [div_eq_iff h6.ne', mul_right_comm, ← one_sub_cos_eq, hk]
    field_simp; ring
  have hX := b (abs_trig_le (M := M) (a := a) φ)
  have hkey := second_order hX (b (abs_trig1_le (M := M) (a := a) φ)) (b (abs_trig2_le (M := M) (a := a) φ)) hG hk' hs
    (by linarith [hq.1] : 0 ≤ q - 1) (by linarith [hq.2])
  have e2 : 1 + (2 * (s * trig M a φ) + s * trig2 M a φ + (q - 1) * (s * (g / (1 - Real.cos t)))) = 1 + s * firstOrder M a q φ t := by
    rw [firstOrder_eq]; ring
  rw [e2] at hkey
  have hr := abs_le.1 (abs_trig_le (M := M) (a := a) φ)
  have hx0 : 0 ≤ 1 + s * (g / (1 - Real.cos t)) + k := by
    have := (abs_le.1 hG).1
    have := (abs_le.1 hk').1
    nlinarith [mul_nonneg h0 (by linarith : 0 ≤ trigBd M a)]
  rw [e1, Real.mul_rpow hd.le hx0, massBd, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hd.le _)
  have e3 : angWeight (expS M a s) (expS2 M a s) (fun θ => trigBd M a - trigDir M a θ) φ =
      Real.exp (s * trig M a φ) * (Real.exp (s * trig M a φ) + Real.exp (s * trig M a φ) * (s * trig2 M a φ + (s * trig1 M a φ) ^ 2)) *
        (trigBd M a - trig M a φ) := rfl
  rw [e3, ← mul_assoc]
  refine (mul_le_mul_of_nonneg_right hkey (by linarith)).trans ?_
  have : (trigBd M a - trig M a φ) * (50 * (s * trigBd M a) ^ 2) ≤ 2 * trigBd M a * (50 * (s * trigBd M a) ^ 2) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  nlinarith

end InverseConstants
