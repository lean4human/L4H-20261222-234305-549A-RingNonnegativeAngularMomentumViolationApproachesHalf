import RingTrigonometry
import RingFiniteSums
import RingGregory

open scoped BigOperators
open Finset

namespace RingTrial

noncomputable def scale (t : ℕ) : ℝ := (√(2 * (t : ℝ)))⁻¹

theorem scale_sq (t : ℕ) : (scale t)^2 = (2 * (t : ℝ))⁻¹ := by
  unfold scale
  rw [inv_pow, Real.sq_sqrt (by positivity)]

noncomputable def trial (t : ℕ) (m : ℤ) : ℝ :=
  if m < 0 then 0 else (-1 : ℝ) ^ (m.toNat / 2) * scale t

theorem trial_zero (t : ℕ) (m : ℤ) (negative : m < 0) : trial t m = 0 := by
  simp [trial, negative]

theorem trial_nat (t m : ℕ) : trial t (m : ℤ) = (-1 : ℝ) ^ (m / 2) * scale t := by
  simp [trial]

theorem trial_even (t i : ℕ) : trial t (2 * (i : ℤ)) = (-1 : ℝ) ^ i * scale t := by
  have cast : (2 * (i : ℤ)) = ((2 * i : ℕ) : ℤ) := by push_cast; rfl
  rw [cast, trial_nat, show 2 * i / 2 = i by omega]

theorem trial_odd (t i : ℕ) : trial t (2 * (i : ℤ) + 1) = (-1 : ℝ) ^ i * scale t := by
  have cast : (2 * (i : ℤ) + 1) = ((2 * i + 1 : ℕ) : ℤ) := by push_cast; rfl
  rw [cast, trial_nat, show (2 * i + 1) / 2 = i by omega]

theorem trial_sq (t i : ℕ) : (trial t (i : ℤ))^2 = (2 * (t : ℝ))⁻¹ := by
  rw [trial_nat, mul_pow, ← pow_mul, Nat.mul_comm (i / 2), pow_mul]
  norm_num [scale_sq]

noncomputable def adjusted (m n : ℤ) : ℝ :=
  RingTrigonometry.entry m n - if m = n then (m : ℝ) else 0

theorem adjusted_symm (m n : ℤ) : adjusted m n = adjusted n m := by
  by_cases h : m = n
  · subst n
    rfl
  · simp [adjusted, h, Ne.symm h, RingTrigonometry.symmetric m n]

theorem adjusted_even (i j : ℕ) :
    adjusted (2 * (i : ℤ)) (2 * (j : ℤ)) = 0 := by
  by_cases h : i = j
  · subst j
    simp [adjusted, RingTrigonometry.diagonal]
  · simp [adjusted, RingTrigonometry.even_even i j h,
      show 2 * (i : ℤ) ≠ 2 * (j : ℤ) by omega]

theorem adjusted_odd (i j : ℕ) :
    adjusted (2 * (i : ℤ) + 1) (2 * (j : ℤ) + 1) = 0 := by
  by_cases h : i = j
  · subst j
    simp [adjusted, RingTrigonometry.diagonal]
  · simp [adjusted, RingTrigonometry.odd_odd i j h,
      show 2 * (i : ℤ) + 1 ≠ 2 * (j : ℤ) + 1 by omega]

noncomputable def term (t : ℕ) (m n : ℤ) : ℝ :=
  adjusted m n * (trial t m * trial t n)

theorem term_symm (t : ℕ) (m n : ℤ) : term t m n = term t n m := by
  unfold term
  rw [adjusted_symm m n, mul_comm (trial t m)]

theorem cross (t i j : ℕ) :
    term t (2 * (i : ℤ)) (2 * (j : ℤ) + 1) =
      ((2 * (t : ℝ))⁻¹ / Real.pi) * RingFiniteSums.kernel RingGregory.term i j := by
  rw [term, adjusted, ite_eq_right (by omega : 2 * (i : ℤ) ≠ 2 * (j : ℤ) + 1),
    sub_zero, RingTrigonometry.even_odd, trial_even, trial_odd]
  have alt : (((-1 : ℝ)^i * scale t) * (((-1 : ℝ)^j) * scale t)) =
      (-1 : ℝ)^(i+j) * (2 * (t : ℝ))⁻¹ := by
    rw [pow_add, ← scale_sq]
    ring
  rw [alt]
  unfold RingFiniteSums.kernel RingGregory.term
  by_cases h : i ≤ j
  · have e : i + j = 2 * i + (j - i) := by omega
    rw [ite_eq_left h, e, pow_add, pow_mul]
    norm_num only [neg_sq, one_pow, one_mul]
    rw [Nat.cast_sub h]
    have den : 0 < 2 * ((j : ℝ) - i) + 1 := by
      have le : (i : ℝ) ≤ j := by exact_mod_cast h
      linarith
    field_simp [Real.pi_ne_zero, ne_of_gt den]
  · have e : i + j = 2 * j + ((i - j - 1) + 1) := by omega
    have denom : 2 * ((j : ℝ) - (i : ℝ)) + 1 = -(2 * ((i - j - 1 : ℕ) : ℝ) + 1) := by
      rw [Nat.cast_sub (by omega : 1 ≤ i - j), Nat.cast_sub (by omega : j ≤ i)]
      push_cast
      ring
    rw [ite_eq_right h, e, pow_add, pow_mul, pow_succ, denom]
    norm_num only [neg_sq, one_pow, one_mul]
    have den : 0 < 2 * ((i - j - 1 : ℕ) : ℝ) + 1 := by positivity
    field_simp [Real.pi_ne_zero, ne_of_gt den]
    ring

theorem sum_pairs (f : ℕ → ℝ) (t : ℕ) :
    (∑ k ∈ range (2 * t), f k) =
      ∑ k ∈ range t, (f (2 * k) + f (2 * k + 1)) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [show 2 * (t + 1) = (2 * t + 1) + 1 by omega, sum_range_succ, sum_range_succ,
      ih, sum_range_succ]
    ring

theorem term_sum (t : ℕ) :
    (∑ i ∈ range (2 * t), ∑ j ∈ range (2 * t), term t (i : ℤ) (j : ℤ)) =
      2 * (((2 * (t : ℝ))⁻¹ / Real.pi) *
        (∑ i ∈ range t, ∑ j ∈ range t, RingFiniteSums.kernel RingGregory.term i j)) := by
  have pair (m : ℤ) : (∑ j ∈ range (2 * t), term t m (j : ℤ)) =
      ∑ j ∈ range t, (term t m (2 * (j : ℤ)) + term t m (2 * (j : ℤ) + 1)) := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using
      sum_pairs (fun j => term t m (j : ℤ)) t
  rw [sum_pairs]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, pair]
  simp only [show ∀ i j : ℕ, term t (2 * (i : ℤ)) (2 * (j : ℤ)) = 0 from
        fun i j => by simp [term, adjusted_even],
    show ∀ i j : ℕ, term t (2 * (i : ℤ) + 1) (2 * (j : ℤ) + 1) = 0 from
        fun i j => by simp [term, adjusted_odd],
    zero_add, add_zero, sum_add_distrib]
  have transpose :
      (∑ i ∈ range t, ∑ j ∈ range t, term t (2 * (i : ℤ) + 1) (2 * (j : ℤ))) =
        ∑ i ∈ range t, ∑ j ∈ range t, term t (2 * (i : ℤ)) (2 * (j : ℤ) + 1) := by
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    exact term_symm _ _ _
  rw [transpose]
  simp only [cross, ← mul_sum]
  ring

theorem term_sum_even (t : ℕ) (pos : 0 < t) (even : Even t) :
    (∑ i ∈ range (2 * t), ∑ j ∈ range (2 * t), term t (i : ℤ) (j : ℤ)) =
      2 / Real.pi * ∑ k ∈ range t, RingGregory.term k := by
  rw [term_sum]
  unfold RingGregory.term
  rw [RingFiniteSums.evaluated_even t even]
  have nonzero : (t : ℝ) ≠ 0 := by positivity
  field_simp [nonzero]

end RingTrial
