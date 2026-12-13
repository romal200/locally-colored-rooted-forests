import KimPark42.Seed

noncomputable section
namespace KimPark
open Finset Poly KimPark.Cycle

/-- The only estimates on the input coefficient tables needed for the analytic argument. -/
structure Certified (A : Seed) : Prop where
  R : pack A.T A.N (A.N+1) (0.248:ℝ) ≤ 0.0395
  S : pack A.F A.N A.m (0.248:ℝ) ≤ 0.0418
  DR : wt A.T A.N (A.N+1) (0.248:ℝ) ≤ 0.093
  DS : wt A.F A.N A.m (0.248:ℝ) ≤ 0.104
  r3 : 0.0375 ≤ pack A.T A.N (A.N+1) (0.243:ℝ)
  f2 : 0.067 ≤ part A.F A.N 2 (0.243:ℝ)
  f3 : 0.014 ≤ part A.F A.N 3 (0.243:ℝ)
  f2' : 0.056 ≤ part A.F A.N 2 (0.238:ℝ)

namespace Certified
variable {A : Seed} (c : Certified A) {r s u : ℝ} {j : ℕ}
include c

lemma Rscale (hr : 0 ≤ r) (h : r ≤ 0.248) :
    pack A.T A.N (A.N+1) r ≤ (r/0.248)^2 * 0.0395 :=
  (pack_scale _ _ _ hr h).trans (mul_le_mul_of_nonneg_left c.R (sq_nonneg _))

lemma Sscale (hr : 0 ≤ r) (h : r ≤ 0.248) :
    pack A.F A.N A.m r ≤ (r/0.248)^2 * 0.0418 :=
  (pack_scale _ _ _ hr h).trans (mul_le_mul_of_nonneg_left c.S (sq_nonneg _))

omit c in
lemma exponential (hr : 0 ≤ r) (hu : 0 ≤ u) (hj : j ≤ A.m) :
    A.g j r u ≤ Real.exp (Real.exp u - 1 + pack A.F A.N A.m r) := by
  have a : ∀ i, 1 ≤ i → 1 ≤ A.V r u i := fun i _ => A.oneV hr hu i
  apply (exp_bound a j).trans
  apply Real.exp_monotone
  have h : (Icc 1 A.m) = insert 1 (Icc 2 A.m) := by
    ext k; simp; have := A.m3; omega
  refine le_trans (sum_le_sum_of_subset_of_nonneg (t:=Icc 1 A.m)
    (Icc_subset_Icc (le_refl _) hj)
    (fun i hi _ => div_nonneg (sub_nonneg.mpr (a i (mem_Icc.mp hi).1))
       (Nat.cast_nonneg _))) ?_
  rw [h,sum_insert (by simp)]
  have v : A.V r u 1 = Real.exp u := by simp [Seed.V]
  rw [v,Nat.cast_one,div_one]
  apply add_le_add (le_refl _)
  unfold pack
  apply sum_le_sum
  intro i hi
  have h2 := mem_Icc.mp hi
  simp [Seed.V, show i ≠ 1 by omega]

lemma maxG (hj : j ≤ A.m) : A.g j 0.248 0.675 ≤ 2.75 := by
  apply (exponential (by norm_num) (by norm_num) hj).trans
  have up : Real.exp 0.675 - 1 + pack A.F A.N A.m 0.248 ≤ 1+0.007 := by
    linarith only [c.S, (Rect.expBounds (by norm_num) (le_refl _)).2]
  refine (Real.exp_monotone up).trans ?_
  rw [Real.exp_add]
  have e := Real.exp_bound_div_one_sub_of_interval (by norm_num : (0:ℝ) ≤ 0.007) (by norm_num)
  apply (mul_le_mul Real.exp_one_lt_d9.le e (Real.exp_pos _).le (by norm_num)).trans
  norm_num

lemma g (hr : 0 ≤ r) (hs : r ≤ 0.248) (hu : u ≤ 0.675) (hj : j ≤ A.m) :
    A.g j r u ≤ 2.75 :=
  (A.monoG hr hs hu _).trans (c.maxG hj)

lemma big : A.val 0.248 0.675 ≤ 0.73 := by
  unfold Seed.val
  linarith only [c.R,c.maxG (le_refl _)]

lemma neg : A.val 0.248 0 ≤ 0.3 := by
  have g0 := exponential (by norm_num : (0:ℝ) ≤ 0.248) (le_refl 0) (le_refl A.m)
  rw [Real.exp_zero,sub_self,zero_add] at g0
  have e := Real.exp_bound_div_one_sub_of_interval (by norm_num : (0:ℝ) ≤ 0.0418)
    (by norm_num)
  have s : A.g A.m 0.248 0 ≤ 1.05 :=
    g0.trans ((Real.exp_monotone c.S).trans (e.trans (by norm_num)))
  unfold Seed.val
  linarith only [c.R,s]

lemma subcrit : A.val 0.238 0.59 < 0.59 := by
  have lo : (0:ℝ) ≤ 0.238 := by norm_num
  have hi : (0.238:ℝ) ≤ 0.248 := by norm_num
  have b : Real.exp 0.59 ≤ 1.804 := by
    apply (Real.exp_bound' (by norm_num) (by norm_num) (n:=8) (by decide)).trans
    norm_num [Finset.sum_range_succ,Nat.factorial]
  have u : Real.exp 0.59 - 1 + pack A.F A.N A.m 0.238 ≤ 0.843 := by
    exact (add_le_add (sub_le_sub b (le_refl 1)) (c.Sscale lo hi)).trans (by norm_num)
  have e : Real.exp 0.843 ≤ 2.325 := by
    apply (Real.exp_bound' (by norm_num) (by norm_num) (n:=9) (by decide)).trans
    norm_num [Finset.sum_range_succ,Nat.factorial]
  have hh := (exponential lo (by norm_num : (0:ℝ) ≤ 0.59) (le_refl A.m)).trans
    ((Real.exp_monotone u).trans e)
  unfold Seed.val
  exact (add_le_add (c.Rscale lo hi) (mul_le_mul_of_nonneg_left hh lo)).trans_lt (by norm_num)


lemma smallSlope : A.slope 0.243 0.58 < 1 := by
  have e : Real.exp 0.58 ≤ 1.787 := by
    apply (Real.exp_bound' (by norm_num) (by norm_num) (n:=8) (by decide)).trans
    norm_num [Finset.sum_range_succ,Nat.factorial]
  have r : (0:ℝ) ≤ 0.243 := by norm_num
  have b : Real.exp 0.58 - 1 + pack A.F A.N A.m 0.243 ≤ 0.829 := by
    have c' := (pack_mono _ _ _ r (show (0.243:ℝ) ≤ 0.248 by norm_num)).trans c.S
    linarith only [e,c']
  have e2 : Real.exp 0.829 ≤ 2.3 := by
    apply (Real.exp_bound' (by norm_num) (by norm_num) (n:=8) (by decide)).trans
    norm_num [Finset.sum_range_succ,Nat.factorial]
  have ub := (exponential r (by norm_num : (0:ℝ) ≤ 0.58) (Nat.sub_le A.m 1)).trans
    ((Real.exp_monotone b).trans e2)
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul e ub (A.nonneg_g r _ _) (by norm_num)) r).trans_lt (by norm_num)

lemma largeSlope : 1 < A.slope 0.238 0.625 := by
  have r : (0:ℝ) ≤ 0.238 := by norm_num
  have e : 1.866 ≤ Real.exp 0.625 := by
    apply le_trans _ (Real.sum_le_exp_of_nonneg (by norm_num) 7)
    norm_num [Finset.sum_range_succ,Nat.factorial]
  have g : (1.866^2 + 1.056)/2 ≤ A.g (A.m-1) 0.238 0.625 := by
    have le : 2 ≤ A.m-1 := by have := A.m3; omega
    apply le_trans _ (Cycle.monotone (fun i _ => A.oneV r
      (by norm_num : (0:ℝ) ≤ 0.625) i) le)
    rw [two]
    norm_num [Seed.V]
    linarith only [pow_le_pow_left₀ (by norm_num) e 2,c.f2']
  exact lt_of_lt_of_le (by norm_num)
    (mul_le_mul_of_nonneg_left (mul_le_mul e g (by norm_num) (Real.exp_pos _).le) r)

omit c in
lemma threeLow {x : ℝ} (h : 0 ≤ x) (hx : 0 ≤ u) :
    (Real.exp u ^ 3 + 3*Real.exp u*(1+part A.F A.N 2 x)+
      2*(1+part A.F A.N 3 x))/6 ≤ A.g A.m x u := by
  apply le_trans _ (Cycle.monotone (fun i _ => A.oneV h hx i) A.m3)
  rw [three]
  norm_num [Seed.V]

lemma supercrit (hu : 0.58 ≤ u) : u < A.val 0.243 u := by
  have e : 1.844 ≤ Real.exp 0.612 := by
    apply le_trans _ (Real.sum_le_exp_of_nonneg (by norm_num) 7)
    norm_num [Finset.sum_range_succ,Nat.factorial]
  have z : 1.844*(1+(u-0.612)) ≤ Real.exp u := by
    rw [← show Real.exp 0.612 * Real.exp (u-0.612) = Real.exp u by
      rw [← Real.exp_add]; ring_nf]
    exact mul_le_mul e (by linarith [Real.add_one_le_exp (u-0.612)]) (by linarith)
      (Real.exp_pos _).le
  have p := Real.exp_pos u
  have cube : 1.844^3 + 3*1.844^2*(Real.exp u - 1.844) ≤ Real.exp u ^ 3 := by
    linarith only [mul_nonneg (sq_nonneg (Real.exp u-1.844))
      (show 0 ≤ Real.exp u+2*1.844 by positivity)]
  have b := threeLow (A:=A) (by norm_num : (0:ℝ) ≤ 0.243)
    (show 0 ≤ u by linarith)
  unfold Seed.val
  linarith only [hu,cube,z,b,c.r3,c.f3,mul_le_mul_of_nonneg_left c.f2 p.le]

omit c in
lemma largeG {x : ℝ} (h : 0 ≤ x) (hx : 0.55 ≤ u) :
    2 ≤ A.g A.m x u := by
  have b := threeLow (A:=A) h (show 0 ≤ u by linarith)
  have v := (Rect.expBounds (le_refl _) (show (0.55:ℝ) ≤ 0.675 by norm_num)).1.trans
    (Real.exp_monotone hx)
  have q := mul_nonneg (Real.exp_pos u).le (pos A.F A.N 2 h)
  linarith only [b,v,pow_le_pow_left₀ (by norm_num) v 3,q, pos A.F A.N 3 h]

#print axioms subcrit
#print axioms supercrit
end Certified
end KimPark
