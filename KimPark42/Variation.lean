import KimPark42.Cycle

noncomputable section
namespace KimPark.Cycle
open Finset

theorem variation {W V : ℕ → ℂ} {U D : ℕ → ℝ}
    (l : ∀ i, 1 ≤ i → ‖W i‖ ≤ U i) (r : ∀ i, 1 ≤ i → ‖V i‖ ≤ U i)
    (b : ∀ i, 1 ≤ i → ‖W i - V i‖ ≤ D i) (j : ℕ) :
    ‖cy W j - cy V j‖ ≤ dcy U D j := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    rcases Nat.eq_zero_or_pos j with e|hj
    · simp [dcy,e]
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (j:ℝ))
    rw [deriv_mult, ← Complex.norm_natCast, ← norm_mul, mul_sub, mult, mult, ← sum_sub_distrib]
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro i hi
    have m := mem_Icc.mp hi
    rw [show W i * cy W (j-i) - V i * cy V (j-i) =
        (W i - V i) * cy W (j-i) + V i * (cy W (j-i) - cy V (j-i)) by ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul]
    exact add_le_add
      (mul_le_mul (b i m.1) (absBound l _) (norm_nonneg _) ((norm_nonneg _).trans (b i m.1)))
      (mul_le_mul (r i m.1) (ih _ (by omega)) (norm_nonneg _) ((norm_nonneg _).trans (r i m.1)))

theorem variation' {W V : ℕ → ℂ} {U D : ℕ → ℝ}
    (l : ∀ i, 1 ≤ i → ‖W i‖ ≤ U i) (r : ∀ i, 1 ≤ i → ‖V i‖ ≤ U i)
    (b : ∀ i, 1 ≤ i → ‖W i - V i‖ ≤ D i) (a : ∀ i, 1 ≤ i → 1 ≤ U i) (j : ℕ) :
    ‖cy W j - cy V j‖ ≤ (∑ i ∈ Icc 1 j, D i / i) * cy U j := by
  apply (variation l r b j).trans
  rw [sum_mul]
  apply sum_le_sum
  intro i hi
  apply mul_le_mul_of_nonneg_left (monotone a (Nat.sub_le _ _))
  exact div_nonneg ((norm_nonneg _).trans (b i (mem_Icc.mp hi).1)) (Nat.cast_nonneg _)

theorem variationReal {W V : ℕ → ℝ} {U D : ℕ → ℝ}
    (l : ∀ i, 1 ≤ i → |W i| ≤ U i) (r : ∀ i, 1 ≤ i → |V i| ≤ U i)
    (b : ∀ i, 1 ≤ i → |W i - V i| ≤ D i) (a : ∀ i, 1 ≤ i → 1 ≤ U i) (j : ℕ) :
    cy W j - cy V j ≤ (∑ i ∈ Icc 1 j, D i / i) * cy U j := by
  let co := Complex.ofRealHom
  have h := variation' (W:=fun i => co (W i)) (V:=fun i => co (V i)) (D:=D)
    (by simpa [co] using l) (by simpa [co] using r)
    (by simpa [co,← Complex.ofReal_sub] using b) a j
  rw [← map co,← map co,← map_sub] at h
  exact (le_abs_self _).trans (by simpa [co,← Complex.ofReal_sub] using h)

end KimPark.Cycle
