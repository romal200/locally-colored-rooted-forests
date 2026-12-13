import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
namespace KimPark.Poly
open Finset

/-- The ith substitution of a finite positive series without constant term. -/
def part {R : Type*} [Semiring R] (a : ℕ → ℕ) (n i : ℕ) (z : R) :=
  ∑ k ∈ Icc 1 n, (a k:R) * z^(i*k)

def pack {R : Type*} [Field R] (a : ℕ → ℕ) (n m : ℕ) (z : R) :=
  ∑ i ∈ Icc 2 m, part a n i z / i

def wt {R : Type*} [Semiring R] (a : ℕ → ℕ) (n m : ℕ) (z : R) :=
  ∑ i ∈ Icc 2 m, ∑ k ∈ Icc 1 n, (k:R)*(a k:R)*z^(i*k)

def line (a : ℕ → ℕ) (n i : ℕ) : ℝ :=
  ∑ k ∈ Icc 1 n, (k:ℝ)*(a k:ℝ)*(0.248:ℝ)^(i*k)

variable {r s : ℝ} {z w : ℂ} (a : ℕ → ℕ) (n i m : ℕ)

lemma map_part {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (x : R) :
    f (part a n i x) = part a n i (f x) := by simp [part]

lemma map_pack {R S : Type*} [Field R] [Field S] (f : R →+* S) (x : R) :
    f (pack a n m x) = pack a n m (f x) := by simp [pack,map_part]

lemma pos (hr : 0 ≤ r) : 0 ≤ part a n i r := by
  apply sum_nonneg; intros; positivity

lemma pack_pos (hr : 0 ≤ r) : 0 ≤ pack a n m r := by
  apply sum_nonneg; intro j _
  exact div_nonneg (pos a n j hr) (Nat.cast_nonneg j)

lemma line_pos : 0 ≤ line a n i := by apply sum_nonneg; intros; positivity

lemma mono (hr : 0 ≤ r) (hs : r ≤ s) : part a n i r ≤ part a n i s := by
  apply sum_le_sum; intro k _
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hs _) (Nat.cast_nonneg _)

lemma pack_mono (hr : 0 ≤ r) (hs : r ≤ s) : pack a n m r ≤ pack a n m s := by
  apply sum_le_sum; intro j _
  exact div_le_div_of_nonneg_right (mono a n j hr hs) (Nat.cast_nonneg j)

lemma pack_zero : pack a n m (0:ℂ) = 0 := by
  apply sum_eq_zero
  intro j hj
  have p : 0 < j := by have := mem_Icc.mp hj; omega
  have t : part a n j (0:ℂ) = 0 := by
    apply sum_eq_zero
    intro k hk
    have u : 0 < k := (mem_Icc.mp hk).1
    rw [zero_pow (Nat.mul_pos p u).ne', mul_zero]
  rw [t,zero_div]

lemma norm (z : ℂ) : ‖part a n i z‖ ≤ part a n i ‖z‖ := by
  unfold part
  apply (norm_sum_le _ _).trans
  simp

lemma pack_norm (z : ℂ) : ‖pack a n m z‖ ≤ pack a n m ‖z‖ := by
  unfold pack
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro j _
  rw [norm_div,Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (norm a n _ z) (Nat.cast_nonneg j)

lemma scale {d : ℕ} (hd : 2 ≤ d) (hr : 0 ≤ r) (hu : r ≤ 0.248) :
    r^d ≤ (r/0.248)^2 * (0.248:ℝ)^d := by
  rw [← div_le_iff₀ (by positivity), ← div_pow]
  exact pow_le_pow_of_le_one (by positivity) (by rw [div_le_iff₀ (by norm_num)]; linarith) hd

lemma pack_scale (hr : 0 ≤ r) (hu : r ≤ 0.248) :
    pack a n m r ≤ (r/0.248)^2 * pack a n m (0.248:ℝ) := by
  unfold pack
  rw [mul_sum]
  apply sum_le_sum
  intro j hj
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  unfold part
  rw [mul_sum]
  apply sum_le_sum
  intro k hk
  rw [mul_left_comm]
  have h : 2 ≤ j*k := le_trans (mem_Icc.mp hj).1
      (Nat.le_mul_of_pos_right _ (mem_Icc.mp hk).1)
  exact mul_le_mul_of_nonneg_left (scale h hr hu) (Nat.cast_nonneg _)

lemma pow_lip {d : ℕ} (a : ‖z‖ ≤ 0.248) (b : ‖w‖ ≤ 0.248) :
    ‖z^d-w^d‖ ≤ d * (0.248:ℝ)^d * (‖z-w‖ / 0.248) := by
  rcases Nat.eq_zero_or_pos d with e|h
  · simp [e]
  rw [← geom_sum₂_mul,norm_mul]
  have u : ‖∑ i ∈ Finset.range d, z^i*w^(d-1-i)‖ ≤ (d:ℝ)*(0.248:ℝ)^(d-1) := by
    apply (norm_sum_le _ _).trans
    rw [← nsmul_eq_mul,← card_range d, ← sum_const, card_range]
    apply sum_le_sum
    intro k hk
    rw [norm_mul,norm_pow,norm_pow]
    have hk' := mem_range.mp hk
    have hp := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) a k)
      (pow_le_pow_left₀ (norm_nonneg _) b (d-1-k)) (by positivity) (by positivity)
    rwa [← pow_add, show k + (d-1-k) = d-1 by omega] at hp
  apply (mul_le_mul_of_nonneg_right u (norm_nonneg _)).trans
  have t : (0.248:ℝ)^d = 0.248^(d-1)*0.248 :=
    by rw [← pow_succ,Nat.sub_add_cancel h]
  rw [t]
  exact le_of_eq (by ring)


lemma part_lip (az : ‖z‖ ≤ 0.248) (aw : ‖w‖ ≤ 0.248) :
    ‖part a n i z - part a n i w‖ ≤ (i:ℝ) * (line a n i * (‖z-w‖ / 0.248)) := by
  unfold part line
  rw [← sum_sub_distrib, sum_mul, mul_sum]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro k _
  rw [← mul_sub,norm_mul,Complex.norm_natCast]
  apply (mul_le_mul_of_nonneg_left (pow_lip az aw) (Nat.cast_nonneg _)).trans
  rw [Nat.cast_mul]
  exact le_of_eq (by ring)

lemma pack_lip (az : ‖z‖ ≤ 0.248) (aw : ‖w‖ ≤ 0.248) :
    ‖pack a n m z - pack a n m w‖ ≤ wt a n m (0.248:ℝ) * (‖z-w‖/0.248) := by
  unfold pack wt
  rw [← sum_sub_distrib,sum_mul]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro j hj
  rw [← sub_div, norm_div, Complex.norm_natCast, div_le_iff₀ (by
    have p : 0 < j := by have := mem_Icc.mp hj; omega
    positivity)]
  rw [mul_comm _ (j:ℝ)]
  exact part_lip a n j az aw

lemma phase_pow {d : ℕ} (p : 0 < d) (hw : ‖w‖ = 1) :
    ‖w^d-w‖ ≤ d * ‖w-1‖ := by
  have q : ‖w^(d-1)-1‖ ≤ ((d-1:ℕ):ℝ)*‖w-1‖ := by
    rw [← one_pow (d-1) (M:=ℂ),← geom_sum₂_mul,norm_mul]
    simp only [one_pow, mul_one]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply (norm_sum_le _ _).trans
    simp [norm_pow,hw]
  have e : w^d-w = (w^(d-1)-1)*w := by
    rw [sub_mul,← pow_succ,Nat.sub_add_cancel p,one_mul]
  rw [e,norm_mul,hw,mul_one]
  exact q.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le d 1) (norm_nonneg _))

lemma part_angle (hi : 1 ≤ i) (hr : 0 ≤ r) (b : r ≤ 0.248) (hw : ‖w‖ = 1) :
    ‖part a n i (r*w) - w*part a n i (r:ℂ)‖ ≤
    (i:ℝ)*(line a n i * ((r/0.248)*‖w-1‖)) := by
  unfold part line
  rw [mul_sum,← sum_sub_distrib,sum_mul,mul_sum]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro k hk
  have p := Nat.mul_pos hi (mem_Icc.mp hk).1
  have scaler : r^(i*k) ≤ r/0.248*(0.248:ℝ)^(i*k) := by
    rw [← div_le_iff₀ (by positivity), ← div_pow]
    simpa using pow_le_pow_of_le_one (show 0 ≤ r/0.248 by positivity)
      (show r/0.248 ≤ 1 by rw [div_le_iff₀ (by norm_num)]; linarith) p
  rw [mul_pow,← mul_assoc, mul_comm w,← mul_sub,norm_mul,norm_mul,
    Complex.norm_natCast,norm_pow,Complex.norm_real,Real.norm_of_nonneg hr]
  apply (mul_le_mul (mul_le_mul_of_nonneg_left scaler (Nat.cast_nonneg _))
    (phase_pow p hw) (norm_nonneg _) (by positivity)).trans
  rw [Nat.cast_mul]
  exact le_of_eq (by ring)

lemma pack_angle (hr : 0 ≤ r) (b : r ≤ 0.248) (hw : ‖w‖ = 1) :
    ‖pack a n m (r*w) - w*pack a n m (r:ℂ)‖ ≤
      wt a n m (0.248:ℝ) * ((r/0.248)*‖w-1‖) := by
  unfold pack wt
  rw [mul_sum,← sum_sub_distrib,sum_mul]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro j hj
  have p : 0 < j := by have := mem_Icc.mp hj; omega
  rw [← mul_div_assoc, ← sub_div, norm_div, Complex.norm_natCast,
    div_le_iff₀ (by positivity), mul_comm _ (j:ℝ)]
  exact part_angle a n j p hr b hw

#print axioms pack_angle
end KimPark.Poly
