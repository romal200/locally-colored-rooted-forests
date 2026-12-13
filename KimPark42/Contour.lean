import KimPark42.Bounds
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/- In logarithmic coordinates the two shores of the cut occur at
   imaginary parts 0 and P = 2π. The rectangle theorem only needs
   continuity on the boundary, including the branch point. -/
namespace KimPark.Rect
open Complex MeasureTheory Set

noncomputable def side (f : ℂ → ℂ) (x P : ℝ) : ℝ :=
  (∫ y : ℝ in 0..P, f (x + y * I)).re

def gap (f : ℂ → ℂ) (P x : ℝ) : ℝ :=
  (f x - f (x + P * I)).im

theorem deformation {f : ℂ → ℂ} {a b P : ℝ} (ab : a ≤ b) (hp : 0 ≤ P)
    (hc : ContinuousOn f (Icc a b ×ℂ Icc 0 P))
    (hd : DifferentiableOn ℂ f (Ioo a b ×ℂ Ioo 0 P)) :
    side f a P = side f b P + ∫ x in a..b, gap f P x := by
  have h := integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn
    f (a : ℂ) ((b : ℂ) + P * I)
    (by simpa [uIcc_of_le ab, uIcc_of_le hp] using hc)
    (by simpa [min_eq_left ab, max_eq_right ab, min_eq_left hp, max_eq_right hp] using hd)
  have c0 : ContinuousOn (fun x : ℝ => f x) (Icc a b) :=
    hc.comp (by fun_prop) (by intro x hx; simp [Complex.mem_reProdIm, hx, hp])
  have cp : ContinuousOn (fun x : ℝ => f (x + P * I)) (Icc a b) :=
    hc.comp (by fun_prop) (by intro x hx; simp [Complex.mem_reProdIm, hx, hp])
  rw [← uIcc_of_le ab] at c0 cp
  have l := c0.intervalIntegrable (μ := volume)
  have r := cp.intervalIntegrable (μ := volume)
  have hg : (∫ x in a..b, gap f P x) =
      ((∫ x : ℝ in a..b, f x) - ∫ x : ℝ in a..b, f (x + P * I)).im := by
    rw [← intervalIntegral.integral_sub l r]
    exact imCLM.intervalIntegral_comp_comm (l.sub r)
  rw [hg]
  have hi := congrArg Complex.im h
  simp [smul_eq_mul] at hi
  unfold side
  rw [sub_im]
  linarith

theorem outer {f : ℂ → ℂ} {b P C : ℝ} (hp : 0 ≤ P)
    (h : ∀ y ∈ Icc 0 P, ‖f (b + y * I)‖ ≤ C) :
    -(C*P) ≤ side f b P := by
  have hn : ‖∫ y : ℝ in 0..P, f (b+y*I)‖ ≤ C*|P-0| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    rw [uIoc_of_le hp]
    exact fun y hy => h y (Ioc_subset_Icc_self hy)
  rw [sub_zero,abs_of_nonneg hp] at hn
  exact (abs_le.mp ((abs_re_le_norm _).trans hn)).1

theorem gain {g : ℝ → ℝ} {a b K : ℝ} (hk : 0 < K) (ha : a ≤ 0)
    (hb : 1/K ≤ b) (hc : ContinuousOn g (Icc a b))
    (pos : ∀ x ∈ Icc a b, 0 ≤ g x)
    (lo : ∀ x ∈ Icc (1/(2*K)) (1/K), 0.6/K ≤ g x) :
    0.3 / K^2 ≤ ∫ x in a..b, g x := by
  have h1 : a ≤ 1/(2*K) := ha.trans (by positivity)
  have h2 : 1/(2*K) ≤ 1/K := by
    apply one_div_le_one_div_of_le hk
    linarith
  have ab := h1.trans (h2.trans hb)
  have gi := (show ContinuousOn g (uIcc a b) by rwa [uIcc_of_le ab]).intervalIntegrable
    (μ := volume)
  have gi' := (show ContinuousOn g (uIcc (1/(2*K)) (1/K)) by
    rw [uIcc_of_le h2]
    exact hc.mono (Icc_subset_Icc h1 hb)).intervalIntegrable (μ := volume)
  have mono := intervalIntegral.integral_mono_interval h1 h2 hb
    (ae_restrict_of_forall_mem measurableSet_Ioc (fun x h => pos x (Ioc_subset_Icc_self h))) gi
  have bnd := intervalIntegral.integral_mono_on h2 intervalIntegrable_const gi' lo
  rw [intervalIntegral.integral_const,smul_eq_mul] at bnd
  calc
    _ = (1/K-1/(2*K)) * (0.6/K) := by field_simp; ring
    _ ≤ _ := bnd.trans mono

/-- A positive horizontal jump outweighs the error on the right edge. -/
theorem positive {n : ℕ} (hn : 1024 ≤ n) {f : ℂ → ℂ} {a b P : ℝ}
    (ha : a ≤ 0) (hb : 1/(n:ℝ) ≤ b) (hp : 0 ≤ P) (hP : P ≤ 8)
    (hc : ContinuousOn f (Icc a b ×ℂ Icc 0 P))
    (hd : DifferentiableOn ℂ f (Ioo a b ×ℂ Ioo 0 P))
    (hout : ∀ y ∈ Icc 0 P, ‖f (b + y * I)‖ ≤ 12/(51/50:ℝ)^n)
    (pos : ∀ x ∈ Icc a b, 0 ≤ gap f P x)
    (lo : ∀ x ∈ Icc (1/(2*(n:ℝ))) (1/(n:ℝ)), 0.6/(n:ℝ) ≤ gap f P x) :
    0 < side f a P := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have ab : a ≤ b := ha.trans ((by positivity : (0:ℝ) ≤ 1/(n:ℝ)).trans hb)
  have h0 : ContinuousOn (fun x : ℝ => f x) (Icc a b) :=
    hc.comp (by fun_prop) (by intro x hx; simp [Complex.mem_reProdIm, hp, hx.1, hx.2])
  have h1 : ContinuousOn (fun x : ℝ => f (x + P * I)) (Icc a b) :=
    hc.comp (by fun_prop) (by intro x hx; simp [Complex.mem_reProdIm, hp, hx.1, hx.2])
  have hg : ContinuousOn (gap f P) (Icc a b) :=
    Complex.continuous_im.comp_continuousOn (h0.sub h1)
  have lower := gain hn' ha hb hg pos lo
  have err := outer hp hout
  have corr : 12/(51/50:ℝ)^n * P < 0.3/(n:ℝ)^2 := by
    have k := KimPark.decay n hn
    have u := mul_le_mul_of_nonneg_right hP (sq_nonneg (n:ℝ))
    rw [div_mul_eq_mul_div]
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
    nlinarith [show (0:ℝ) < (51/50:ℝ)^n by positivity]
  rw [deformation ab hp hc hd]
  linarith

#print axioms positive
end KimPark.Rect
