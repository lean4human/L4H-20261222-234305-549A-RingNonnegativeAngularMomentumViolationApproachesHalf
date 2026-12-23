import Mathlib

open scoped BigOperators
open Finset

namespace RingFiniteSums

noncomputable def kernel (f : ℕ → ℝ) (i j : ℕ) : ℝ :=
  if i ≤ j then f (j - i) else f (i - j - 1)

theorem columnSum (f : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ range n, kernel f i n) = ∑ k ∈ range n, f (k + 1) := by
  calc
    _ = ∑ i ∈ range n, f (n - 1 - i + 1) := by
      apply sum_congr rfl
      intro i hi
      have lt := mem_range.mp hi
      rw [kernel, ite_eq_left (by omega : i ≤ n)]
      congr 1
      omega
    _ = _ := sum_range_reflect (fun k => f (k + 1)) n

theorem rowSum (f : ℕ → ℝ) (n : ℕ) :
    (∑ j ∈ range n, kernel f n j) = ∑ k ∈ range n, f k := by
  calc
    _ = ∑ j ∈ range n, f (n - 1 - j) := by
      apply sum_congr rfl
      intro j hj
      have lt := mem_range.mp hj
      rw [kernel, ite_eq_right (by omega : ¬ n ≤ j)]
      congr 1
      omega
    _ = _ := sum_range_reflect f n

theorem rectangle_step (f : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1), kernel f i j) =
      (∑ i ∈ range n, ∑ j ∈ range n, kernel f i j) +
        2 * (∑ k ∈ range n, f k) + f n := by
  conv_lhs => simp only [sum_range_succ]
  rw [sum_add_distrib, columnSum, rowSum]
  simp only [kernel, le_refl, ite_true, Nat.sub_self]
  have edge : (∑ k ∈ range n, f (k + 1)) + f 0 =
      (∑ k ∈ range n, f k) + f n := by
    rw [← sum_range_succ', sum_range_succ]
  linarith

theorem rectangle_weights (f : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ range n, ∑ j ∈ range n, kernel f i j) =
      ∑ k ∈ range n, (2 * (n : ℝ) - (2 * (k : ℝ) + 1)) * f k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [rectangle_step, ih, sum_range_succ]
    have point (k : ℕ) :
        (2 * (↑(n + 1) : ℝ) - (2 * (k : ℝ) + 1)) * f k =
          (2 * (n : ℝ) - (2 * (k : ℝ) + 1)) * f k + 2 * f k := by
      push_cast
      ring
    rw [sum_congr rfl (fun k _ => point k), sum_add_distrib, ← mul_sum]
    push_cast
    ring

theorem alternating_even (n : ℕ) (even : Even n) :
    ∑ k ∈ range n, (-1 : ℝ) ^ k = 0 := by
  obtain ⟨m, rfl⟩ := even
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show m + 1 + (m + 1) = (m + m + 1) + 1 by omega,
      sum_range_succ, sum_range_succ, ih, pow_succ]
    ring

theorem evaluated_even (n : ℕ) (even : Even n) :
    (∑ i ∈ range n, ∑ j ∈ range n, kernel (fun k => (-1 : ℝ) ^ k / (2 * (k : ℝ) + 1)) i j) =
      2 * (n : ℝ) * (∑ k ∈ range n, (-1 : ℝ) ^ k / (2 * (k : ℝ) + 1)) := by
  rw [rectangle_weights]
  simp only [sub_mul]
  rw [sum_sub_distrib, ← mul_sum]
  have h : ∑ k ∈ range n, (2 * (k : ℝ) + 1) *
     ((-1 : ℝ) ^ k / (2 * (k : ℝ) + 1)) = 0 := by
    rw [← alternating_even n even]
    apply sum_congr rfl
    intro k _
    have positive : 0 < 2 * (k : ℝ) + 1 := by positivity
    field_simp
  rw [h, sub_zero]

end RingFiniteSums
