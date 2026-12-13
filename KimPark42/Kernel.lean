import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
namespace KimPark
open Complex Set

/-- Analytic and numerical interface for the implicit equation y = p z y.
All upper bounds on z and all rectangles include their endpoints. -/
structure Kernel where
  p : ℂ → ℂ → ℂ
  d : ℂ → ℂ → ℂ
  val : ℝ → ℝ → ℝ
  slope : ℝ → ℝ → ℝ
  curv : ℝ → ℝ → ℝ
  hol : Differentiable ℂ (Function.uncurry p)
  deriv : ∀ z y, HasDerivAt (p z) (d z y) y
  real : ∀ r u : ℝ, p r u = ↑(val r u)
  realD : ∀ r u : ℝ, d r u = ↑(slope r u)
  star : ∀ z y, p (star z) (star y) = star (p z y)
  origin : ∀ y, p 0 y = 0
  mag : ∀ z y, ‖p z y‖ ≤ val ‖z‖ y.re
  magD : ∀ z y, ‖d z y‖ ≤ slope ‖z‖ y.re
  mono : ∀ {r s u v}, 0 ≤ r → r ≤ s → u ≤ v → val r u ≤ val s v
  monoD : ∀ {r s u v}, 0 ≤ r → r ≤ s → u ≤ v → slope r u ≤ slope s v
  zero : val 0 0 = 0
  low : ∀ {r u}, 0 ≤ r → r * (1+u) ≤ val r u
  upper : val 0.248 0.675 ≤ 0.73
  nonpos : val 0.248 0 ≤ 0.3
  tilt : ∀ {r u v}, 0 ≤ r → val r u + slope r u * (v-u) ≤ val r v
  rise : ∀ {r s u}, 0 ≤ r → r ≤ s → s ≤ 0.248 → u ≤ 0.675 →
    val s u - val r u ≤ 3.5*(s-r)
  riseD : ∀ {r s u}, 0 ≤ r → r ≤ s → s ≤ 0.248 → u ≤ 0.675 →
    slope s u - slope r u ≤ 6*(s-r)
  riseLow : ∀ {r s u}, 0 ≤ r → r ≤ s → 0.55 ≤ u → 2*(s-r) ≤ val s u - val r u
  riseDLow : ∀ {r s u}, 0 ≤ r → r ≤ s → 0.55 ≤ u → s-r ≤ slope s u - slope r u
  convexLow : ∀ {r u v}, 0.234 ≤ r → 0.55 ≤ u → u ≤ v → 1.05*(v-u) ≤ slope r v - slope r u
  convexHi : ∀ {r u v}, 0 ≤ r → r ≤ 0.248 → u ≤ v → v ≤ 0.675 →
    slope r v - slope r u ≤ 4*(v-u)
  convexStrong : ∀ {r u v}, 0.234 ≤ r → 0.55 ≤ u → u ≤ v → 1 ≤ slope r u →
    2.2*(v-u) ≤ slope r v - slope r u
  curve : ∀ {r u}, 0.234 ≤ r → 0.55 ≤ u → 1 ≤ slope r u → 2.2 ≤ curv r u
  parabola : ∀ {r u v}, 0 ≤ r → r ≤ 0.248 → u ≤ 0.675 → v ≤ 0.675 →
    val r v ≤ val r u + slope r u*(v-u) + 2*(v-u)^2
  angle : ∀ {r : ℝ} {w y : ℂ}, 0 ≤ r → r ≤ 0.248 → ‖w‖ = 1 → y.re ≤ 0.675 →
    ‖p (r*w) y - w * p r y‖ ≤ 0.67*r*‖w-1‖
  angleD : ∀ {r : ℝ} {w y : ℂ}, 0 ≤ r → r ≤ 0.248 → ‖w‖ = 1 → y.re ≤ 0.675 →
    ‖d (r*w) y - w * d r y‖ ≤ 0.67*r*‖w-1‖
  taylor : ∀ {r : ℝ} {y : ℂ}, 0 ≤ r → r ≤ 0.248 → y.re ≤ 0.675 →
    ‖p r y - (val r y.re + ↑(slope r y.re * y.im) * I)‖ ≤ 2*y.im^2
  taylorD : ∀ {r : ℝ} {y : ℂ}, 0 ≤ r → r ≤ 0.248 → y.re ≤ 0.675 →
    ‖d r y - (slope r y.re + ↑(curv r y.re * y.im) * I)‖ ≤ 7.5*y.im^2
  sine : ∀ {r : ℝ} {y : ℂ}, 0 ≤ r → r ≤ 0.248 → y.re ≤ 0.675 → 0 ≤ y.im →
    slope r y.re*y.im - 2.5*y.im^3 ≤ (p r y).im ∧ (p r y).im ≤ slope r y.re*y.im

structure Critical (K : Kernel) where
  r : ℝ
  l : ℝ
  rlo : 0.238 ≤ r
  rhi : r ≤ 0.243
  llo : 0.58 ≤ l
  lhi : l ≤ 0.625
  value : K.val r l = l
  unit : K.slope r l = 1

end KimPark
