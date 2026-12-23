import Mathlib

namespace RingTrigonometry

noncomputable def entry (m n : ℤ) : ℝ :=
  ((m + n : ℤ) : ℝ) / 2 *
    Real.sinc ((Real.pi / 2) * ((m ^ 2 - n ^ 2 : ℤ) : ℝ))

theorem diagonal (m : ℤ) : entry m m = (m : ℝ) := by
  simp [entry]

theorem symmetric (m n : ℤ) : entry m n = entry n m := by
  unfold entry
  have h : ((m ^ 2 - n ^ 2 : ℤ) : ℝ) = -((n ^ 2 - m ^ 2 : ℤ) : ℝ) := by
    push_cast
    ring
  rw [h, mul_neg, Real.sinc_neg, add_comm m n]

theorem sine_entry (m n : ℤ) (hne : m ≠ n) (hsum : m + n ≠ 0) :
    entry m n =
      Real.sin ((Real.pi / 2) * ((m ^ 2 - n ^ 2 : ℤ) : ℝ)) /
        (Real.pi * ((m - n : ℤ) : ℝ)) := by
  have hfactor : ((m ^ 2 - n ^ 2 : ℤ) : ℝ) =
      ((m + n : ℤ) : ℝ) * ((m - n : ℤ) : ℝ) := by
    push_cast
    ring
  have ha : ((m + n : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hsum
  have hb : ((m - n : ℤ) : ℝ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hne
  have hp : Real.pi ≠ 0 := Real.pi_ne_zero
  have harg : Real.pi / 2 * ((m ^ 2 - n ^ 2 : ℤ) : ℝ) ≠ 0 := by
    rw [hfactor]
    exact mul_ne_zero (div_ne_zero hp (by norm_num)) (mul_ne_zero ha hb)
  unfold entry
  rw [Real.sinc_of_ne_zero harg, hfactor]
  field_simp

theorem even_even (i j : ℕ) (hne : i ≠ j) :
    entry (2 * (i : ℤ)) (2 * (j : ℤ)) = 0 := by
  rw [sine_entry _ _ (by omega) (by omega)]
  have harg : (Real.pi / 2) * (((2 * (i : ℤ)) ^ 2 - (2 * (j : ℤ)) ^ 2 : ℤ) : ℝ) =
      ((2 * ((i : ℤ)^2 - (j : ℤ)^2) : ℤ) : ℝ) * Real.pi := by
    push_cast
    ring
  rw [harg, Real.sin_int_mul_pi, zero_div]

theorem odd_odd (i j : ℕ) (hne : i ≠ j) :
    entry (2 * (i : ℤ) + 1) (2 * (j : ℤ) + 1) = 0 := by
  rw [sine_entry _ _ (by omega) (by omega)]
  have harg : Real.pi / 2 *
      (((2 * (i : ℤ) + 1) ^ 2 - (2 * (j : ℤ) + 1) ^ 2 : ℤ) : ℝ) =
      ((2 * ((i : ℤ)^2 + i - (j : ℤ)^2 - j) : ℤ) : ℝ) * Real.pi := by
    push_cast
    ring
  rw [harg, Real.sin_int_mul_pi, zero_div]

theorem even_odd (i j : ℕ) :
    entry (2 * (i : ℤ)) (2 * (j : ℤ) + 1) =
      1 / (Real.pi * (2 * ((j : ℝ) - (i : ℝ)) + 1)) := by
  rw [sine_entry _ _ (by omega) (by omega)]
  have harg : Real.pi / 2 *
      (((2 * (i : ℤ)) ^ 2 - (2 * (j : ℤ) + 1) ^ 2 : ℤ) : ℝ) =
      -(Real.pi / 2) + (((i : ℤ)^2 - (j : ℤ)^2 - j : ℤ) : ℝ) * (2 * Real.pi) := by
    push_cast
    ring
  rw [harg, Real.sin_add_int_mul_two_pi, Real.sin_neg, Real.sin_pi_div_two]
  push_cast
  rw [show Real.pi * (2 * (i : ℝ) - (2 * (j : ℝ) + 1)) =
    -(Real.pi * (2 * ((j : ℝ) - i) + 1)) by ring, div_neg, neg_div, neg_neg]

end RingTrigonometry
