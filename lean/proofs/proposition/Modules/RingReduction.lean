import Target
import RingTrigonometry

open scoped BigOperators
open Finset

namespace RingReduction

noncomputable def phase (m : ℤ) (φ : ℝ) : ℂ :=
  Complex.exp (↑(-((m : ℝ) * φ)) * Complex.I)

noncomputable def phased (a : ℤ → ℝ) (φ : ℝ) (m : ℤ) : ℂ :=
  (a m : ℂ) * phase m φ

theorem phase_conj (m : ℤ) (φ : ℝ) :
    starRingEnd ℂ (phase m φ) = Complex.exp (↑((m : ℝ) * φ) * Complex.I) := by
  unfold phase
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  congr 1
  push_cast
  ring

theorem phased_sq (a : ℤ → ℝ) (φ : ℝ) (m : ℤ) :
    Complex.normSq (phased a φ m) = (a m)^2 := by
  have unit : Complex.normSq (phase m φ) = 1 := by
    rw [Complex.normSq_eq_norm_sq, phase, Complex.norm_exp_ofReal_mul_I]
    norm_num
  rw [phased, Complex.normSq_mul, unit, mul_one, Complex.normSq_eq_norm_sq,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]

theorem phase_inner (a : ℤ → ℝ) (φ : ℝ) (m n : ℤ) :
    (starRingEnd ℂ (phased a φ m) * phased a φ n *
      Complex.exp (((-(((m - n : ℤ) : ℝ) * φ) : ℝ) : ℂ) * Complex.I)).re =
        a m * a n := by
  unfold phased
  rw [map_mul, Complex.conj_ofReal, phase_conj, phase]
  have phases :
      Complex.exp (↑((m : ℝ) * φ) * Complex.I) *
        Complex.exp (↑(-((n : ℝ) * φ)) * Complex.I) *
        Complex.exp (↑(-(((m - n : ℤ) : ℝ) * φ)) * Complex.I) = 1 := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_zero]
    congr 1
    push_cast
    ring
  calc
    _ = ((↑(a m) * ↑(a n) : ℂ) *
      (Complex.exp (↑((m : ℝ) * φ) * Complex.I) *
        Complex.exp (↑(-((n : ℝ) * φ)) * Complex.I) *
        Complex.exp (↑(-(((m - n : ℤ) : ℝ) * φ)) * Complex.I))).re := by
      congr 1
      ring
    _ = _ := by rw [phases, mul_one, ← Complex.ofReal_mul, Complex.ofReal_re]

theorem sum_int_nonneg (lo : ℤ) (N : ℕ) (hlo : lo ≤ 0) (f : ℤ → ℝ)
    (hf : ∀ m < 0, f m = 0) :
    (∑ m ∈ Icc lo (N : ℤ), f m) = ∑ k ∈ range (N + 1), f (k : ℤ) := by
  calc
    _ = ∑ m ∈ Icc (0 : ℤ) (N : ℤ), f m := by
      symm
      apply sum_subset
      · intro m hm
        have hm' := mem_Icc.mp hm
        exact mem_Icc.mpr ⟨le_trans hlo hm'.1, hm'.2⟩
      · intro m hm outside
        apply hf
        have hm' := mem_Icc.mp hm
        by_contra! nonnegative
        exact outside (mem_Icc.mpr ⟨nonnegative, hm'.2⟩)
    _ = _ := by
      symm
      apply sum_nbij' (fun k : ℕ => (k : ℤ)) Int.toNat
      · intro k hk
        have lt := mem_range.mp hk
        apply mem_Icc.mpr
        omega
      · intro m hm
        have hm' := mem_Icc.mp hm
        apply mem_range.mpr
        omega
      · intro _ _
        simp
      · intro m hm
        exact Int.toNat_of_nonneg (mem_Icc.mp hm).1
      · intro _ _
        rfl

theorem transfer_entry (N : ℕ) (a : ℤ → ℝ) (φ : ℝ)
    (supp : ∀ m < 0, a m = 0) :
    ringTransfer N (phased a φ) φ (Real.pi / 2) =
      ∑ i ∈ range (N + 1), ∑ j ∈ range (N + 1),
        RingTrigonometry.entry (i : ℤ) (j : ℤ) * (a i * a j) := by
  unfold ringTransfer
  simp only [phase_inner]
  have coeff : Real.pi / 2 / Real.pi = 1 / 2 := by
    field_simp [Real.pi_ne_zero]
  rw [coeff]
  simp only [Finset.mul_sum]
  have simplify (i j : ℤ) :
      (1 / 2 : ℝ) * ((i + j : ℤ) : ℝ) *
        Real.sinc (Real.pi / 2 * ((i ^ 2 - j ^ 2 : ℤ) : ℝ)) * (a i * a j) =
        RingTrigonometry.entry i j * (a i * a j) := by
    unfold RingTrigonometry.entry
    ring
  calc
    _ = ∑ i ∈ Icc (-(N : ℤ)) N, ∑ j ∈ Icc (-(N : ℤ)) N,
          RingTrigonometry.entry i j * (a i * a j) := by
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      simp only [← mul_assoc]
      simpa only [← mul_assoc] using simplify i j
    _ = ∑ i ∈ range (N + 1), ∑ j ∈ Icc (-(N : ℤ)) N,
          RingTrigonometry.entry (i : ℤ) j * (a i * a j) := by
      apply sum_int_nonneg
      · omega
      · intro i hi
        simp [supp i hi]
    _ = _ := by
      apply sum_congr rfl
      intro i _
      apply sum_int_nonneg
      · omega
      · intro j hj
        simp [supp j hj]

theorem upper_diagonal (N : ℕ) (a : ℤ → ℝ) (φ : ℝ)
    (supp : ∀ m < 0, a m = 0) :
    ringUpperBound N (phased a φ) (Real.pi / 2) =
      ∑ i ∈ range (N + 1), (i : ℝ) * (a i)^2 := by
  unfold ringUpperBound
  simp only [phased_sq]
  have eq (m : ℤ) : (2 * (m : ℝ) * (Real.pi / 2)) / Real.pi = (m : ℝ) := by
    field_simp [Real.pi_ne_zero]
  simp only [eq, Int.ceil_intCast]
  calc
    _ = ∑ i ∈ Icc (0 : ℤ) N, (i : ℝ) * (a i)^2 := by
      apply sum_subset
      · intro i hi
        have h := mem_Icc.mp hi
        exact mem_Icc.mpr ⟨by omega, h.2⟩
      · intro i hi hn
        have h := mem_Icc.mp hi
        have z : i = 0 := by
          by_contra! hz
          exact hn (mem_Icc.mpr ⟨by omega, h.2⟩)
        simp [z]
    _ = _ := by
      simpa only [Int.cast_natCast] using
        (sum_int_nonneg 0 N (by omega) (fun i : ℤ => (i : ℝ) * (a i)^2)
          (fun i hi => by simp [supp i hi]))

end RingReduction
