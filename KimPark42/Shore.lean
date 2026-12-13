import KimPark42.Extract
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

namespace KimPark.Rect
open Complex Set

theorem expBounds {u : ℝ} (l : 0.55 ≤ u) (h : u ≤ 0.675) :
    1.73 ≤ Real.exp u ∧ Real.exp u ≤ 1.965 := by
  constructor
  · refine le_trans ?_ (Real.exp_monotone l)
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.55) 5)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  · refine le_trans (Real.exp_monotone h) ?_
    rw [show (0.675:ℝ) = 1 - 0.325 by norm_num, Real.exp_sub]
    apply (div_le_iff₀ (Real.exp_pos _)).2
    have hx := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.325) 6
    norm_num [Finset.sum_range_succ, Nat.factorial] at hx
    linarith [Real.exp_one_lt_d9]

theorem jumpBound {x u v : ℝ} (xlo : 0.238 ≤ x) (xhi : x ≤ 0.248)
    (l : 0.55 ≤ u) (h : u ≤ 0.675) (hv : 0 < v) (hu : v ≤ 0.22) :
    0.1 * v < v/x - 2 * Real.exp u * Real.sin v ∧
    0.1 * v < 3 * Real.exp u * Real.sin v - v/x := by
  obtain ⟨a,b⟩ := expBounds l h
  refine KimPark.jump xlo xhi hv a b ?_ (Real.sin_le hv.le)
  have sq := mul_le_mul hu hu hv.le (by norm_num)
  linarith [mul_le_mul_of_nonneg_right sq hv.le, Real.sin_gt_sub_cube hv]

noncomputable def width : ℝ := Real.log (51/50)
theorem ew : Real.exp width = 51/50 := Real.exp_log (by norm_num)
theorem bw : 0.01 ≤ width ∧ width ≤ 0.02 := by
  constructor
  · apply Real.exp_le_exp.mp
    rw [ew]
    exact (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
  · linarith [Real.add_one_le_exp width, ew]

theorem rangeShift {t rho : ℝ} (r0 : 0.238 ≤ rho) (r1 : rho ≤ 0.243)
    (ht : 0 ≤ t) (t1 : t ≤ width) :
    0.238 ≤ rho * Real.exp t ∧ rho * Real.exp t ≤ 0.248 ∧
    0.238 * t ≤ rho * Real.exp t - rho := by
  have b := (Real.exp_monotone t1).trans_eq ew
  constructor
  · nlinarith [Real.one_le_exp ht]
  constructor
  · nlinarith [Real.exp_pos t]
  · nlinarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp t) (by linarith : 0 ≤ rho)]

theorem scaleLower {K t v : ℝ} (hk : 1024 ≤ K)
    (a : 1/(2*K) ≤ t) (b : t ≤ 1/K)
    (h : 0 < v) (v2 : 0.238*t ≤ v^2) :
    0.6/K ≤ 2*Real.exp (-(K*t))*(0.1*v) := by
  have kp : 0 < K := by linarith
  have vb : 9 ≤ v*K := by
    have h1 := (div_le_iff₀ (by positivity : 0 < 2*K)).mp a
    have h2 := mul_le_mul_of_nonneg_right v2 kp.le
    have h3 : 0.119 ≤ v^2*K := by linarith
    have h4 := mul_le_mul h3 hk (by norm_num) (by positivity)
    nlinarith [mul_pos h kp]
  have e : 1/3 ≤ Real.exp (-(K*t)) := by
    rw [Real.exp_neg, ← one_div]
    apply one_div_le_one_div_of_le (Real.exp_pos _)
    exact (Real.exp_monotone (show K*t ≤ 1 by
      linarith [(le_div_iff₀ kp).mp b])).trans Real.exp_one_lt_three.le
  apply (div_le_iff₀ kp).2
  linarith [mul_le_mul_of_nonneg_right e (mul_pos h kp).le]

noncomputable def weighted (J : ℂ → ℂ) (n : ℕ) (z : ℂ) :=
  (Complex.exp z)⁻¹ ^ n * J z

theorem weightNorm {J : ℂ → ℂ} {n : ℕ} {t : ℝ}
    (b : ‖J (width+t*I)‖ ≤ 12) :
    ‖weighted J n (width+t*I)‖ ≤ 12/(51/50:ℝ)^n := by
  unfold weighted
  rw [norm_mul,norm_pow,norm_inv,Complex.norm_exp]
  simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im, mul_zero, zero_mul,
    sub_zero, add_zero, ew]
  rw [inv_pow, div_eq_mul_inv, mul_comm]
  exact mul_le_mul_of_nonneg_right b (by positivity)

theorem weightGap (J : ℂ → ℂ) (n : ℕ) (t : ℝ) :
    gap (weighted J n) (2*Real.pi) t =
      Real.exp (-((n:ℝ)*t)) * gap J (2*Real.pi) t := by
  unfold gap weighted
  rw [Complex.exp_add, ofReal_mul, ofReal_ofNat, Complex.exp_two_pi_mul_I, mul_one,
    ← mul_sub, ← Complex.ofReal_exp, ← Complex.ofReal_inv, ← Complex.ofReal_pow,
    mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, Real.exp_neg, Real.exp_nat_mul, inv_pow]


noncomputable def radius (rho : ℝ) := rho * Real.exp (-2)
noncomputable def period := 2*Real.pi

/-- A single function on the closed logarithmic rectangle, together with
    its inner germ. At height 0 we have the upper trace on the positive
    real cut, and at height 2π the lower trace. -/
structure Sheet (rho : ℝ) where
  germ : ℂ → ℂ
  lift : ℂ → ℂ
  hol : DifferentiableOn ℂ germ (Metric.closedBall 0 (radius rho))
  cont : ContinuousOn lift (Icc (-2) width ×ℂ Icc 0 period)
  diff : DifferentiableOn ℂ lift (Ioo (-2) width ×ℂ Ioo 0 period)
  start : ∀ y ∈ Icc (0:ℝ) period, lift (-2+y*I) = germ (circleMap 0 (radius rho) y)
  limit : ∀ y ∈ Icc (0:ℝ) period, ‖lift (width+y*I)‖ ≤ 12
  left : ∀ t ∈ Icc (-2:ℝ) 0, gap lift period t = 0
  right : ∀ t ∈ Ioc (0:ℝ) width, ∃ v : ℝ, 0 < v ∧
      rho * Real.exp t - rho ≤ v^2 ∧ 0.2*v ≤ gap lift period t

theorem coefficient {n : ℕ} {rho c : ℝ} (hn : 1024 ≤ n)
    (r0 : 0.238 ≤ rho) (r1 : rho ≤ 0.243) (S : Sheet rho)
    (hc : iteratedDeriv n S.germ 0 = (n.factorial : ℂ) * c) : 0 < c := by
  have hp : 0 < rho := by linarith
  have hpi : 0 < period := mul_pos (by norm_num) Real.pi_pos
  have hN : 1024 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn' : 0 < (n:ℝ) := by linarith
  have le : 1/(n:ℝ) ≤ width := by
    apply le_trans _ bw.1
    rw [div_le_iff₀ hn']
    linarith
  have ha : side (weighted S.lift n) (-2) period = period * rho^n * c := by
    apply extract (by unfold radius; positivity) S.hol hc
    intro y hy
    have hy' := S.start y hy
    unfold weighted
    push_cast
    rw [hy',Complex.exp_add]
    unfold circleMap radius
    simp only [zero_add, ofReal_mul, ofReal_exp, ofReal_neg, ofReal_ofNat]
    have ne : (rho:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
    rw [show (rho:ℂ) / (rho * Complex.exp (-2) * Complex.exp (y*I)) =
          (Complex.exp (-2) * Complex.exp (y*I))⁻¹ by
        rw [mul_assoc]
        field_simp]
  have aux : Differentiable ℂ (fun z => (Complex.exp z)⁻¹^n) :=
    (Complex.differentiable_exp.inv (fun z => Complex.exp_ne_zero z)).pow n
  have pos : 0 < side (weighted S.lift n) (-2) period := by
    apply positive (f := weighted S.lift n) hn (by norm_num) le hpi.le
      (show period ≤ 8 by unfold period; linarith [Real.pi_lt_four])
      (aux.continuous.continuousOn.mul S.cont) (aux.differentiableOn.mul S.diff)
    · exact fun y hy => weightNorm (S.limit y hy)
    · intro x hx
      rw [show period = 2*Real.pi from rfl, weightGap]
      apply mul_nonneg (Real.exp_pos _).le
      by_cases h : x ≤ 0
      · exact (S.left x ⟨hx.1,h⟩).ge
      obtain ⟨v,hv,_,hgap⟩ := S.right x ⟨lt_of_not_ge h,hx.2⟩
      exact (show 0 ≤ 0.2*v by positivity).trans hgap
    · intro x hx
      have xp := lt_of_lt_of_le (by positivity : 0 < 1/(2*(n:ℝ))) hx.1
      have xw := hx.2.trans le
      obtain ⟨v,hv,v2,hgap⟩ := S.right x ⟨xp,xw⟩
      rw [show period = 2*Real.pi from rfl, weightGap]
      have b := scaleLower hN hx.1 hx.2 hv ((rangeShift r0 r1 xp.le xw).2.2.trans v2)
      unfold period at hgap
      linarith [mul_le_mul_of_nonneg_left hgap (Real.exp_pos (-((n:ℝ)*x))).le]
  rw [ha] at pos
  exact pos_of_mul_pos_right pos (by positivity)

#print axioms coefficient
end KimPark.Rect
