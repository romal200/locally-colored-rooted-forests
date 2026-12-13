import KimPark42.Contour
import Mathlib.Analysis.Real.Pi.Bounds

namespace KimPark.Rect
open Complex MeasureTheory Set


/-- Left side of the logarithmic rectangle, evaluated by Cauchy's formula. -/
theorem extract {f J : ℂ → ℂ} {R a rho c : ℝ} {n : ℕ} (hr : 0 < R)
    (hj : DifferentiableOn ℂ J (Metric.closedBall 0 R))
    (hder : iteratedDeriv n J 0 = (n.factorial : ℂ) * c)
    (inner : ∀ y ∈ Icc (0:ℝ) (2*Real.pi), f (a + y * I) =
      (rho / circleMap 0 R y)^n * J (circleMap 0 R y)) :
    side f a (2*Real.pi) = (2*Real.pi)*rho^n*c := by
  have h := DifferentiableOn.circleIntegral_one_div_sub_center_pow_smul hr n hj
  rw [circleIntegral, hder] at h
  simp only [deriv_circleMap, sub_zero, smul_eq_mul] at h
  have h' : (∫ y : ℝ in 0..2*Real.pi, f (a+y*I)) =
      ((rho:ℂ)^n / I) * ((2 * Real.pi * I / (n.factorial:ℂ)) * ((n.factorial:ℂ) * c)) := by
    rw [← h, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (by positivity : (0:ℝ) ≤ 2*Real.pi)]
    intro y hy
    dsimp only
    rw [inner y hy]
    have nz : circleMap 0 R y ≠ 0 := by
      simp [circleMap, hr.ne', Complex.exp_ne_zero]
    rw [div_pow,pow_succ]
    field_simp
  have fact : (n.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hh : (∫ y : ℝ in 0..2*Real.pi, f (a+y*I)) = ((2*Real.pi*rho^n*c : ℝ):ℂ) := by
    rw [h']
    push_cast
    field_simp
  unfold side
  rw [hh,ofReal_re]

#print axioms extract
end KimPark.Rect
