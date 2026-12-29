module

public import Mathlib

@[expose] public section

/-!
# Absorbing the negative error in the lower comparison

Here `X` stands for the area deficit `D`, `Y` for the chord power deficit `D_q`, `B` for `δ ^ 2` and `a` for
`(q - 1) * (3 - q) / 4`. The two hypotheses are the lower half of (13) and the strong lower bound (3) of the paper. They
are geometric statements and are not proved in this file.
-/

namespace InverseConstants

variable {X Y B a c C₁ C₃ : ℝ}

/-- The area part of the lower comparison. There is no division by `a`, so `a = 0` is allowed. -/
theorem absorb_area (hC₁ : 0 ≤ C₁) (h₁ : c * X - C₁ * a * (X + B) ≤ Y) (h₂ : a * (X + B) ≤ C₃ * Y) :
    c * X ≤ (1 + C₁ * C₃) * Y := by
  have := mul_le_mul_of_nonneg_left h₂ hC₁
  linarith

/-- The amplitude part of the lower comparison. -/
theorem absorb_amplitude (hX : 0 ≤ X) (ha : 0 ≤ a) (h₂ : a * (X + B) ≤ C₃ * Y) : a * B ≤ C₃ * Y := by
  have := mul_nonneg ha hX
  linarith

/-- **Absorption.** From `c X - C₁ a (X + B) ≤ Y` and `a (X + B) ≤ C₃ Y` one gets
`c (X + 4 a B) ≤ (1 + C₁ C₃ + 4 c C₃) Y`. -/
theorem absorbLower (hX : 0 ≤ X) (ha : 0 ≤ a) (hc : 0 < c) (hC₁ : 0 ≤ C₁)
    (h₁ : c * X - C₁ * a * (X + B) ≤ Y) (h₂ : a * (X + B) ≤ C₃ * Y) :
    c * (X + 4 * a * B) ≤ (1 + C₁ * C₃ + 4 * c * C₃) * Y := by
  have h₃ := absorb_area hC₁ h₁ h₂
  have h₄ := mul_le_mul_of_nonneg_left (absorb_amplitude hX ha h₂) hc.le
  linarith

end InverseConstants
