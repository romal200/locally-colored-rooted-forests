import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace KimPark

theorem sandwich {f h lo hi bot top : ℕ}
    (a : lo ≤ f) (b : f ≤ hi) (c : bot ≤ h) (d : h ≤ top)
    (e : 2 * hi < bot) (g : top < 3 * lo) :
    2 * f < h ∧ h < 3 * f := by omega

theorem jump {x v e s : ℝ} (xlo : 0.238 ≤ x) (xhi : x ≤ 0.248)
    (h : 0 < v) (e1 : 1.73 ≤ e) (e2 : e ≤ 1.965)
    (a : 0.99 * v ≤ s) (b : s ≤ v) :
    0.1 * v < v / x - 2 * e * s ∧ 0.1 * v < 3 * e * s - v / x := by
  have xp : 0 < x := by linarith
  have sp : 0 < s := by linarith
  have u : 4.031 * v < v / x := by
    apply (lt_div_iff₀ xp).2
    nlinarith [mul_le_mul_of_nonneg_left xhi h.le]
  have w : v / x < 4.21 * v := by
    apply (div_lt_iff₀ xp).2
    nlinarith [mul_le_mul_of_nonneg_left xlo h.le]
  constructor
  · linarith [mul_le_mul_of_nonneg_right e2 sp.le]
  · linarith [mul_le_mul_of_nonneg_right e1 sp.le]

theorem decay (n : ℕ) (hn : 1024 ≤ n) :
    12000 * (n:ℝ)^2 < 32 * (51/50:ℝ)^n := by
  induction n, hn using Nat.le_induction with
  | base =>
    have b : (3.54:ℝ) ≤ (51/50:ℝ)^64 := by norm_num
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3.54) b 16
    rw [← pow_mul] at h
    exact lt_of_lt_of_le (by norm_num : 12000 * ((1024:ℕ):ℝ)^2 < 32 * (3.54:ℝ)^16)
      (mul_le_mul_of_nonneg_left h (by norm_num))
  | succ k hk ih =>
    have a : (1024:ℝ) ≤ (k:ℝ) := by exact_mod_cast hk
    rw [pow_succ _ k, Nat.cast_succ]
    nlinarith [mul_nonneg (sub_nonneg.mpr a) (show (0:ℝ) ≤ k by linarith)]

/-- Quantitative exclusion of a root on the vertical boundary.
    d is the chord length, a the real part of the untilted sum,
    b the absolute imaginary part, t the distance of the radii. -/
theorem exclusion {a b d t r p : ℝ} (ha : 0.548 ≤ a) (hb : b ≤ 0.15)
    (hd : 0 ≤ d) (ht : 0 ≤ t) (ht' : t ≤ 0.005)
    (hr : r * p ≤ 0.248 ^ 2)
    (coarse : a * d ≤ 0.032 + 0.0053 + 0.12 * d)
    (fine : d ≤ 0.09 → 0.998 * a * d ≤ 0.0053 + 0.12 * d + b * d^2 / 2) :
    t^2 + r * p * d^2 < 0.006^2 := by
  have ad := mul_le_mul_of_nonneg_right ha hd
  have u : d ≤ 0.09 := by linarith
  have bd := mul_le_mul_of_nonneg_right hb (sq_nonneg d)
  have dd := mul_le_mul_of_nonneg_right u hd
  have v : d ≤ 0.0127 := by linarith [fine u]
  have vv := mul_le_mul v v hd (by norm_num)
  have tt := mul_le_mul ht' ht' ht (by norm_num)
  have hv := mul_le_mul_of_nonneg_right hr (sq_nonneg d)
  nlinarith

theorem vertical {ell delta v : ℝ} (he : ell ≤ 0.615)
    (h : 0 ≤ delta) (hu : delta ≤ 0.0155)
    (root : ell^2 + v^2 ≤ (ell + delta)^2) : v^2 < 0.14^2 := by
  nlinarith [mul_le_mul_of_nonneg_right he h, mul_le_mul_of_nonneg_right hu h]

theorem dominance {n : ℕ} (hn : 1024 ≤ n) {s main error : ℝ}
    (hs : 32 * s ≤ (n:ℝ)^2)
    (hm : 0.001 ≤ main * s) (hp : 0 < s)
    (he : error * (51/50:ℝ)^n ≤ 12) :
    error < main := by
  have h := decay n hn
  have a : 12000 * s < (51/50:ℝ)^n := by linarith
  have b : 0 < main := pos_of_mul_pos_left (by linarith : 0 < main*s) hp.le
  apply lt_of_not_ge
  intro fail
  have c := mul_le_mul_of_nonneg_left a.le b.le
  have d := mul_le_mul_of_nonneg_right fail (show 0 ≤ (51/50:ℝ)^n by linarith)
  have g := mul_lt_mul_of_pos_left a b
  linarith

#print axioms sandwich
#print axioms exclusion
#print axioms vertical
#print axioms dominance
#print axioms jump
#print axioms decay
end KimPark
