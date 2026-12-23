import Target
import RingReduction
import RingTrial

open scoped BigOperators
open Finset

theorem RingSolution.violation
    (N t : ℕ) (φ : ℝ) :
    ringViolation N (RingReduction.phased (RingTrial.trial t) φ) φ (Real.pi / 2) =
      ∑ i ∈ range (N + 1), ∑ j ∈ range (N + 1), RingTrial.term t (i : ℤ) (j : ℤ) := by
  unfold ringViolation
  rw [RingReduction.transfer_entry _ _ _ (RingTrial.trial_zero t),
    RingReduction.upper_diagonal _ _ _ (RingTrial.trial_zero t)]
  have dia (i : ℕ) (hi : i ∈ range (N + 1)) :
      (∑ j ∈ range (N + 1), (if (i : ℤ) = (j : ℤ) then (i : ℝ) else 0) *
          (RingTrial.trial t i * RingTrial.trial t j)) =
      (i : ℝ) * (RingTrial.trial t i)^2 := by
    rw [sum_eq_single i]
    · simp [pow_two]
    · intro j _ hj
      have h : (i : ℤ) ≠ (j : ℤ) := by exact_mod_cast Ne.symm hj
      simp [h]
    · intro h
      exact (h hi).elim
  have diag :
      (∑ i ∈ range (N + 1), (i : ℝ) * (RingTrial.trial t i)^2) =
        ∑ i ∈ range (N + 1), ∑ j ∈ range (N + 1),
          (if (i : ℤ) = (j : ℤ) then (i : ℝ) else 0) *
            (RingTrial.trial t i * RingTrial.trial t j) := by
    apply sum_congr rfl
    intro i hi
    exact (dia i hi).symm
  rw [diag]
  simp only [← sum_sub_distrib, ← sub_mul, RingTrial.term, RingTrial.adjusted, Int.cast_natCast]

theorem RingSolution.normalized (t : ℕ) (positive : 0 < t) (φ : ℝ) :
    ringNormalized (2 * t - 1) (RingReduction.phased (RingTrial.trial t) φ) := by
  unfold ringNormalized
  simp only [RingReduction.phased_sq]
  rw [RingReduction.sum_int_nonneg _ _ (by omega)
    (fun m => (RingTrial.trial t m)^2) (fun m hm => by simp [RingTrial.trial_zero t m hm])]
  rw [show 2 * t - 1 + 1 = 2 * t by omega]
  simp only [RingTrial.trial_sq, sum_const, card_range, nsmul_eq_mul, Nat.cast_mul,
    Nat.cast_ofNat]
  exact mul_inv_cancel₀ (by positivity)

theorem RingSolution.error_lt (ε : ℝ) (positive : 0 < ε) :
    ∃ t : ℕ, 0 < t ∧ Even t ∧ 2 / (Real.pi * (2 * (t : ℝ) + 1)) < ε := by
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / (ε * Real.pi))
  have hnpos : 0 < n := by
    exact_mod_cast lt_trans (by positivity : 0 < 1 / (ε * Real.pi)) hn
  refine ⟨2 * n, by omega, ⟨n, by omega⟩, ?_⟩
  have hprod : 0 < ε * Real.pi := by positivity
  have hmul := (div_lt_iff₀ hprod).mp hn
  apply (div_lt_iff₀ (by positivity)).2
  push_cast
  calc
    (2 : ℝ) < 2 * ((n : ℝ) * (ε * Real.pi)) := by linarith
    _ ≤ ε * (Real.pi * (2 * (2 * (n : ℝ)) + 1)) := by
      nlinarith [mul_nonneg hprod.le (by positivity : 0 ≤ 2 * (n : ℝ) + 1)]

theorem wishpool_solution : wishpool_target_prop := by
  intro φ ε εpos
  obtain ⟨t, tpos, even, herror⟩ := RingSolution.error_lt ε εpos
  refine ⟨2 * t - 1, RingReduction.phased (RingTrial.trial t) φ,
    RingSolution.normalized t tpos φ, ?_, ?_⟩
  · intro m negative
    simp [RingReduction.phased, RingTrial.trial_zero t m negative]
  · rw [RingSolution.violation, show 2 * t - 1 + 1 = 2 * t by omega,
      RingTrial.term_sum_even t tpos even]
    have lower := mul_le_mul_of_nonneg_left (RingGregory.lower_partial_sum t even)
      (by positivity : 0 ≤ (2 : ℝ) / Real.pi)
    rw [mul_sub, show (2 / Real.pi) * (Real.pi / 4) = 1 / 2 by
      field_simp [Real.pi_ne_zero]; norm_num, div_mul_div_comm, mul_one] at lower
    exact lt_of_lt_of_le (sub_lt_sub_left herror _) lower
