import Mathlib

open scoped BigOperators
open MeasureTheory intervalIntegral

namespace RingGregory

noncomputable def term (k : ℕ) : ℝ :=
  (-1) ^ k / (2 * (k : ℝ) + 1)

theorem polynomial_identity (n : ℕ) (even : Even n) (x : ℝ) :
    (∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * x ^ (2 * k)) =
      1 / (1 + x ^ 2) - x ^ (2 * n) / (1 + x ^ 2) := by
  have hpow (k : ℕ) : (-1 : ℝ) ^ k * x ^ (2 * k) = (-x ^ 2) ^ k := by
    rw [pow_mul, ← mul_pow]
    congr 1
    ring
  simp only [hpow]
  have geom := geom_sum_mul_neg (-x ^ 2) n
  have heven : (-1 : ℝ) ^ n = 1 := even.neg_one_pow
  have h : (-x ^ 2) ^ n = x ^ (2 * n) := by
    rw [← hpow, heven, one_mul]
  rw [h, sub_neg_eq_add] at geom
  have nonzero : (1 + x ^ 2 : ℝ) ≠ 0 := by positivity
  rw [← sub_div, eq_div_iff nonzero]
  exact geom

theorem integrated_polynomial (n : ℕ) :
    (∫ x : ℝ in (0 : ℝ)..1, ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * x ^ (2 * k)) =
      ∑ k ∈ Finset.range n, term k := by
  rw [intervalIntegral.integral_finsetSum (fun k _ => (by fun_prop :
      Continuous fun x : ℝ => (-1 : ℝ) ^ k * x ^ (2 * k)).intervalIntegrable 0 1)]
  apply Finset.sum_congr rfl
  intro k _
  rw [intervalIntegral.integral_const_mul, integral_pow]
  simp only [one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero, Nat.cast_mul, Nat.cast_ofNat]
  unfold term
  ring

theorem lower_partial_sum (n : ℕ) (even : Even n) :
    Real.pi / 4 - 1 / (2 * (n : ℝ) + 1) ≤ ∑ k ∈ Finset.range n, term k := by
  have base : Continuous (fun x : ℝ => 1 / (1 + x ^ 2)) :=
    continuous_const.div (by fun_prop) (fun _ => by positivity)
  have power : Continuous (fun x : ℝ => x ^ (2 * n)) := by fun_prop
  have poly : Continuous (fun x : ℝ => ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * x ^ (2 * k)) := by
    fun_prop
  have lower := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (0 : ℝ) ≤ 1)
    ((base.sub power).intervalIntegrable 0 1) (poly.intervalIntegrable 0 1) (fun x mem => by
      rw [polynomial_identity n even]
      have nonnegative : 0 ≤ x ^ (2 * n) := pow_nonneg mem.1 _
      have den : 0 < (1 + x ^ 2 : ℝ) := by positivity
      have compare : x ^ (2 * n) / (1 + x ^ 2) ≤ x ^ (2 * n) := by
        apply (div_le_iff₀ den).2
        nlinarith [mul_nonneg nonnegative (sq_nonneg x)]
      exact sub_le_sub_left compare _)
  simp only [Pi.sub_apply] at lower
  rw [intervalIntegral.integral_sub (base.intervalIntegrable 0 1) (power.intervalIntegrable 0 1),
    integral_one_div_one_add_sq, Real.arctan_one, Real.arctan_zero,
    integral_pow, integrated_polynomial] at lower
  simpa [Nat.cast_mul, Nat.cast_ofNat, zero_pow (Nat.succ_ne_zero _)] using lower

end RingGregory
