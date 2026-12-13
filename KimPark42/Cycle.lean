import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

noncomputable section
namespace KimPark.Cycle
open Finset

variable {R : Type*} [Field R]

/-- Cycle index of a multiset of size j. -/
def cy (W : ℕ → R) (j : ℕ) : R :=
  if j = 0 then 1 else
    (∑ i ∈ Icc 1 j, if _hi : 0 < i then W i * cy W (j-i) else 0) / (j:R)
termination_by j
decreasing_by omega

@[simp] lemma zero (W : ℕ → R) : cy W 0 = 1 := by rw [cy, ite_eq_left rfl]

lemma posEq (W : ℕ → R) {j : ℕ} (hj : 0 < j) :
    cy W j = (∑ i ∈ Icc 1 j, W i * cy W (j-i)) / (j:R) := by
  rw [cy, ite_eq_right hj.ne']
  congr 1
  exact sum_congr rfl fun i hi => dite_eq_left (mem_Icc.mp hi).1

lemma mult [CharZero R] (W : ℕ → R) (j : ℕ) :
    (j:R)*cy W j = ∑ i ∈ Icc 1 j, W i * cy W (j-i) := by
  by_cases z : j = 0
  · subst j; simp
  rw [posEq W (Nat.pos_of_ne_zero z)]
  field_simp

@[simp] lemma one (W : ℕ → R) : cy W 1 = W 1 := by simp [posEq W (by decide : 0 < 1)]



lemma const_one [CharZero R] (n : ℕ) : cy (fun _ => (1:R)) n = 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with e|h
    · simp [e]
    rw [posEq _ h,div_eq_iff (by exact_mod_cast h.ne')]
    calc
      _ = ∑ _i ∈ Icc 1 n, (1:R) := sum_congr rfl fun i hi => by
        simp [ih _ (show n-i < n by have := mem_Icc.mp hi; omega)]
      _ = _ := by simp

lemma nonneg {W : ℕ → ℝ} (a : ∀ i, 1 ≤ i → 0 ≤ W i) (n : ℕ) :
    0 ≤ cy W n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with e|h
    · simp [e]
    rw [posEq _ h]
    apply div_nonneg _ (by positivity)
    apply sum_nonneg
    intro i hi
    have v := mem_Icc.mp hi
    exact mul_nonneg (a i v.1) (ih _ (by omega))

lemma monotoneW {W V : ℕ → ℝ} (a : ∀ i, 1 ≤ i → 0 ≤ W i)
    (b : ∀ i, 1 ≤ i → W i ≤ V i) (n : ℕ) : cy W n ≤ cy V n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with e|h
    · simp [e]
    rw [posEq _ h,posEq _ h]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply sum_le_sum
    intro i hi
    have v := mem_Icc.mp hi
    exact mul_le_mul (b i v.1) (ih _ (by omega)) (nonneg a _) ((a i v.1).trans (b i v.1))

lemma monotone {W : ℕ → ℝ} (a : ∀ i, 1 ≤ i → 1 ≤ W i) : Monotone (cy W) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with e|h
    · simpa [e] using a 1 (by decide)
    have tel : (∑ i ∈ Icc 1 n, (cy W (n+1-i)-cy W (n-i))) = cy W n - 1 := by
      have t := sum_Icc_sub (show 1 ≤ n by omega) (fun i => cy W (n+1-i))
      simp only [Nat.add_sub_add_right,Nat.sub_self,zero,Nat.add_sub_cancel] at t
      rw [← neg_inj, ← sum_neg_distrib]
      simpa [neg_sub] using t
    have u : (∑ i ∈ Icc 1 n, (cy W (n+1-i)-cy W (n-i))) ≤
        ∑ i ∈ Icc 1 n, (W i*cy W (n+1-i)-W i*cy W (n-i)) := by
      apply sum_le_sum
      intro i hi
      have e := mem_Icc.mp hi
      rw [← mul_sub]
      apply le_mul_of_one_le_left _ (a i e.1)
      apply sub_nonneg.mpr
      rw [show n+1-i = n-i+1 by omega]
      exact ih _ (by omega)
    rw [tel,sum_sub_distrib,← mult] at u
    have q := mult W (n+1)
    rw [sum_Icc_succ_top (by omega),Nat.sub_self,zero,mul_one] at q
    push_cast at q
    apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ)+1 by positivity)
    linarith [a (n+1) (by omega)]

lemma triangle {M : Type*} [AddCommMonoid M] (n : ℕ) (v : ℕ → ℕ → M) :
    (∑ i ∈ Icc 1 n, ∑ k ∈ Icc 1 (n-i), v i k) =
     ∑ k ∈ Icc 1 n, ∑ i ∈ Icc 1 (n-k), v i k := by
  have ext (i : ℕ) : Icc 1 (n-i) = (Icc 1 n).filter (fun k => i+k ≤ n) := by
    ext k
    simp; omega
  simp_rw [ext,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro i _
  rw [Nat.add_comm i]



def dcy (W D : ℕ → R) (j : ℕ) := ∑ i ∈ Icc 1 j, (D i/i)*cy W (j-i)

lemma deriv_mult [CharZero R] (W D : ℕ → R) (j : ℕ) :
    (j:R)*dcy W D j =
      ∑ i ∈ Icc 1 j, (D i*cy W (j-i)+W i*dcy W D (j-i)) := by
  have tt : (∑ i ∈ Icc 1 j, W i*dcy W D (j-i)) =
      ∑ k ∈ Icc 1 j, (D k/k)*((j-k:ℕ):R)*cy W (j-k) := by
    simp only [dcy,mul_sum]
    rw [triangle j (fun i k => W i * (D k / ↑k * cy W (j-i-k)))]
    apply sum_congr rfl
    intro k _
    rw [mul_assoc,mult,mul_sum]
    apply sum_congr rfl
    intro i _
    rw [Nat.sub_right_comm]
    ring
  rw [sum_add_distrib,tt,← sum_add_distrib]
  unfold dcy
  rw [mul_sum]
  apply sum_congr rfl
  intro i hi
  have m := mem_Icc.mp hi
  have ip : 0 < i := m.1
  rw [Nat.cast_sub m.2]
  have hne : (i:R) ≠ 0 := by exact_mod_cast ip.ne'
  field_simp
  ring

lemma derivative {𝕜 𝔸 : Type*} [NontriviallyNormedField 𝕜] [NormedField 𝔸] [CharZero 𝔸]
    [NormedAlgebra 𝕜 𝔸] {W : 𝕜 → ℕ → 𝔸} {D : ℕ → 𝔸} {x : 𝕜}
    (h : ∀ i, 1 ≤ i → HasDerivAt (fun t => W t i) (D i) x) (j : ℕ) :
    HasDerivAt (fun t => cy (W t) j) (dcy (W x) D j) x := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    rcases Nat.eq_zero_or_pos j with e|hj
    · simp [e,dcy,hasDerivAt_const]
    have h1 : HasDerivAt (fun t => ∑ i ∈ Icc 1 j, W t i * cy (W t) (j-i))
        ((j:𝔸)*dcy (W x) D j) x := by
      rw [deriv_mult]
      refine HasDerivAt.fun_sum ?_
      intro i hi
      have m := mem_Icc.mp hi
      exact (h i m.1).mul (ih _ (by omega))
    have h2 := h1.div_const (j:𝔸)
    have nz : (j:𝔸) ≠ 0 := by exact_mod_cast hj.ne'
    rw [mul_div_cancel_left₀ _ nz] at h2
    simpa only [posEq _ hj] using h2

lemma smooth {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {W : E → ℕ → 𝕜} (h : ∀ i, 1 ≤ i → ContDiff 𝕜 1 (fun t => W t i))
    (j : ℕ) : ContDiff 𝕜 1 (fun t => cy (W t) j) := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    rcases Nat.eq_zero_or_pos j with e|hj
    · simpa only [e, zero] using (contDiff_const (𝕜:=𝕜) (E:=E) (c:=(1:𝕜)) (n:=1))
    simp_rw [posEq _ hj]
    apply ContDiff.div_const
    apply ContDiff.sum
    intro i hi
    have m := mem_Icc.mp hi
    exact (h i m.1).mul (ih _ (by omega))
#print axioms derivative
#print axioms monotone


lemma map {S : Type*} [Field S] (f : R →+* S) (W : ℕ → R) (n : ℕ) :
    f (cy W n) = cy (fun i => f (W i)) n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with e|h
    · simp [e]
    rw [posEq W h,posEq (fun i => f (W i)) h,map_div₀,map_natCast,map_sum]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    have e := mem_Icc.mp hi
    rw [map_mul,ih _ (by omega)]

lemma absBound {W : ℕ → ℂ} {V : ℕ → ℝ} (h : ∀ i, 1 ≤ i → ‖W i‖ ≤ V i)
    (n : ℕ) : ‖cy W n‖ ≤ cy V n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with e|p
    · simp [e]
    rw [posEq W p,posEq V p,norm_div,Complex.norm_natCast]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro i hi
    have e := mem_Icc.mp hi
    rw [norm_mul]
    exact mul_le_mul (h i e.1) (ih _ (by omega)) (norm_nonneg _)
      ((norm_nonneg _).trans (h i e.1))

lemma lowerE {V : ℕ → ℝ} (h : ∀ i, 1 ≤ i → 1 ≤ V i)
    {n : ℕ} (hn : 1 ≤ n) : V 1 ≤ cy V n :=
  (one V).symm.trans_le (monotone h hn)

lemma two [CharZero R] (V : ℕ → R) :
    cy V 2 = (V 1^2+V 2)/2 := by
  rw [posEq V (show 0 < 2 by decide),sum_Icc_succ_top (by decide)]
  simp [sq]

lemma three [CharZero R] (V : ℕ → R) :
    cy V 3 = (V 1^3+3*V 1*V 2+2*V 3)/6 := by
  rw [posEq V (show 0 < 3 by decide),sum_Icc_succ_top (by decide),
    sum_Icc_succ_top (by decide)]
  norm_num [two,one]
  ring



/-- A lower bound on a short interval below zero, where W 1 can be
    smaller than one. -/
lemma lower_neg {W : ℕ → ℝ} {u : ℝ} (lo : -1 ≤ u) (hi : u ≤ 0)
    (h1 : 1+u ≤ W 1) (hs : ∀ i, 2 ≤ i → 1 ≤ W i) (n : ℕ) :
    1+u ≤ cy W n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with e|hn
    · rw [e, zero]; linarith
    by_cases single : n = 1
    · simpa [single] using h1
    have ge : 2 ≤ n := by omega
    have g : (∑ i ∈ Icc 2 (n-1), (1+u)) ≤
        ∑ i ∈ Icc 2 (n-1), W i * cy W (n-i) := by
      apply sum_le_sum
      intro i hi'
      have v := mem_Icc.mp hi'
      exact (ih _ (by omega)).trans
        (le_mul_of_one_le_left (by linarith [ih (n-i) (by omega)]) (hs i v.1))
    have pos : 0 ≤ 1+u := by linarith
    have p := mul_le_mul h1 (ih (n-1) (by omega)) pos (pos.trans h1)
    rw [sum_const,Nat.card_Icc,nsmul_eq_mul,show n-1+1-2 = n-2 by omega,
      Nat.cast_sub ge] at g
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (n:ℝ))
    have hrest : Icc 1 n = insert 1 (insert n (Icc 2 (n-1))) := by
      ext i; simp; omega
    rw [mult,hrest,sum_insert (by simp; omega),sum_insert (by simp; omega),
        Nat.sub_self,zero,mul_one]
    push_cast at g
    nlinarith only [g,p,hs n ge,sq_nonneg u]

theorem exp_bound {V : ℕ → ℝ} (a : ∀ i, 1 ≤ i → 1 ≤ V i) (n : ℕ) :
    cy V n ≤ Real.exp (∑ i ∈ Icc 1 n, (V i-1)/i) := by
  let U := fun i => V i-1
  let S := ∑ i ∈ Icc 1 n, U i/i
  let W := fun t : ℝ => fun i => 1 + t*U i
  let f := fun t => cy (W t) n
  let g := fun t => dcy (W t) U n
  have dv (t : ℝ) : HasDerivAt f (g t) t := by
    apply derivative (W:=W)
    intro i _
    simpa [W] using (((hasDerivAt_id' t).mul_const (U i)).const_add 1)
  have h (t : ℝ) : HasDerivAt (fun x => f x * Real.exp (-(x*S)))
      (g t * Real.exp (-(t*S)) + f t * (Real.exp (-(t*S)) * -S)) t := by
    simpa using! (dv t).mul (((hasDerivAt_id' t).mul_const S).neg.exp)
  have le (t : ℝ) (ht : 0 ≤ t) : g t ≤ f t*S := by
    have aw (i : ℕ) (hi : 1 ≤ i) : 1 ≤ W t i :=
      le_add_of_nonneg_right (mul_nonneg ht (sub_nonneg.mpr (a i hi)))
    unfold g dcy S
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    rw [mul_comm (f t)]
    apply mul_le_mul_of_nonneg_left (monotone aw (Nat.sub_le _ _))
    exact div_nonneg (sub_nonneg.mpr (a _ (mem_Icc.mp hi).1)) (Nat.cast_nonneg _)
  have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc (0:ℝ) 1)
    (fun t _ => (h t).continuousAt.continuousWithinAt)
    (fun x _ => (h x).hasDerivWithinAt)
    (fun t (ht : t ∈ interior (Set.Icc (0:ℝ) 1)) => by
      have b := le t (interior_subset ht).1
      linarith only [mul_le_mul_of_nonneg_right b (Real.exp_pos (-(t*S))).le])
  have b := hanti (Set.left_mem_Icc.mpr zero_le_one)
    (Set.right_mem_Icc.mpr zero_le_one) zero_le_one
  have eq : W 1 = V := by funext i; simp [W,U]
  have e0 : W 0 = fun _ => 1 := by funext i; simp [W]
  simp only [f,eq,e0,const_one,one_mul,zero_mul,neg_zero,Real.exp_zero,Real.exp_neg] at b
  rw [← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _),one_mul] at b
  exact b

#print axioms exp_bound
end KimPark.Cycle
