import KimPark42.Packing
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/- Soundness of the packed arithmetic used for degrees below 1024. -/
noncomputable section
namespace KimPark.Fast
open Finset
set_option maxHeartbeats 500000

lemma every_spec {n : ℕ} {p : ℕ → Bool} :
    every n p = true ↔ ∀ k ≤ n, p k = true := by
  induction n with
  | zero => simp [every]
  | succ n ih =>
    change (every n p && p (n+1)) = true ↔ _
    rw [Bool.and_eq_true,ih]
    exact ⟨fun ⟨h,h'⟩ k hk => by
      rcases hk.eq_or_lt with e|e
      · exact e.symm ▸ h'
      · exact h k (by omega), fun h => ⟨fun k hk => h _ (by omega),h _ le_rfl⟩⟩

lemma sPos_eq (f : ℕ → ℕ) (n : ℕ) : sPos f n = ∑ i ∈ Icc 1 n, f i := by
  induction n with
  | zero => simp [sPos]
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega),← ih]; rfl

lemma pos_eq (f : ℕ → ℕ) (n : ℕ) : Rec.sumPos f n = ∑ i ∈ Icc 1 n, f i := by
  induction n with
  | zero => simp [Rec.sumPos]
  | succ n ih => rw [sum_Icc_succ_top (by omega),Rec.sumPos,ih]

lemma block_eq (r : ℕ) (f : ℕ → ℕ) (h t : ℕ) :
    block r f h t = ∑ j ∈ range (2^h),
      if (t+j)*r ≤ 1023 then f (t+j) * radix^(j*r) else 0 := by
  induction h generalizing t with
  | zero =>
    change (if t*r ≤ 1023 then f t else 0) = _
    simp
  | succ h ih =>
    change (if t*r ≤ 1023 then block r f h t + (block r f h (t+2^h) <<< (bits*(2^h*r))) else 0) = _
    by_cases e : t*r ≤ 1023
    · rw [ite_eq_left e,ih,ih,Nat.shiftLeft_eq, Nat.pow_mul 2 bits, ← show radix = 2^bits from rfl,
        pow_succ (2:ℕ) h, mul_two, sum_range_add, sum_mul]
      apply congrArg (Nat.add _)
      apply sum_congr rfl
      intro j _
      rw [Nat.add_assoc,add_mul (2^h) j,pow_add]
      split
      · ring
      · simp
    · rw [ite_eq_right e]
      symm
      apply sum_eq_zero
      intro j _
      exact ite_eq_right (fun q => e (le_trans
        (Nat.mul_le_mul_right r (Nat.le_add_right _ _)) q))

lemma serial_eq (r : ℕ) (f : ℕ → ℕ) :
    serial r f = ∑ j ∈ range 1024,
      if j*r ≤ 1023 then f j * radix^(j*r) else 0 := by
  simpa only [serial,zero_add,show 2^10 = (1024:ℕ) by decide] using block_eq r f 10 0

lemma packed_eq (f : ℕ → ℕ) :
    packed f = ∑ j ∈ range 1024, f j * radix^j := by
  rw [packed,serial_eq]
  apply sum_congr rfl
  intro j hj
  rw [mul_one,ite_eq_left (show j ≤ 1023 by have := mem_range.mp hj; omega)]

lemma order_eq : order = radix^1024 := by
  unfold order radix
  generalize bits = b
  generalize (1024:ℕ) = d
  exact Nat.pow_mul 2 b d
lemma radix_pos : 0 < radix := by unfold radix; positivity

lemma reduce_eq (a : ℕ) : reduce a = a % order := by
  unfold reduce order; rw [Nat.and_two_pow_sub_one_eq_mod]

/-- An elementary uniqueness lemma for finite base-B expansions. -/
lemma low_bound {B : ℕ} (f : ℕ → ℕ) (n : ℕ)
    (h : ∀ i < n, f i < B) : (∑ i ∈ range n, f i * B^i) < B^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    have h1 := ih (fun i hi => h i (by omega))
    have h2 := Nat.mul_le_mul_right (B^n) (show f n + 1 ≤ B from h n (by omega))
    rw [add_mul,one_mul,← pow_succ'] at h2
    omega


lemma digits {B : ℕ} (hB : 0 < B) (f g : ℕ → ℕ) (n : ℕ)
    (hf : ∀ i < n, f i < B) (hg : ∀ i < n, g i < B)
    (he : (∑ i ∈ range n, f i * B^i) = ∑ i ∈ range n, g i * B^i) :
    ∀ i < n, f i = g i := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    have a := low_bound f n (B:=B) (fun i hi => hf i (by omega))
    have b := low_bound g n (B:=B) (fun i hi => hg i (by omega))
    rw [sum_range_succ,sum_range_succ] at he
    have h := congrArg (fun x => x / B^n) he
    rw [Nat.add_mul_div_right _ _ (pow_pos hB n), Nat.add_mul_div_right _ _ (pow_pos hB n),
      Nat.div_eq_of_lt a,Nat.div_eq_of_lt b,zero_add,zero_add] at h
    rw [h] at he
    intro i hi
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with e|e
    · exact e.symm ▸ h
    · exact ih (fun i hi => hf i (by omega)) (fun i hi => hg i (by omega))
        (Nat.add_right_cancel he) i e

lemma read_back {o : ℕ} (ho : o = order) (f g : ℕ → ℕ)
    (hf : ∀ i < 1024, f i < radix) (hg : ∀ i < 1024, g i < radix)
    (he : (packed f : ZMod o) = packed g) :
    ∀ i ≤ 1023, f i = g i := by
  have eq := (ZMod.natCast_eq_natCast_iff _ _ _).mp he
  rw [packed_eq,packed_eq,ho,order_eq] at eq
  have e := eq.eq_of_lt_of_lt (low_bound f _ hf) (low_bound g _ hg)
  exact fun i hi => digits radix_pos f g _ hf hg e i (by omega)


section
variable {o : ℕ} (ho : o = order)
include ho

lemma vanish (e : ℕ) (he : 1024 ≤ e) : (radix : ZMod o)^e = 0 := by
  have h : (radix : ZMod o)^1024 = 0 := by
    rw [← Nat.cast_pow,← order_eq,← ho,ZMod.natCast_self]
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le he
  rw [pow_add,h,zero_mul]

lemma serial_cast (r : ℕ) (f : ℕ → ℕ) :
    (serial r f : ZMod o) =
      ∑ j ∈ range 1024, (f j : ZMod o) * (radix:ZMod o)^(j*r) := by
  rw [serial_eq,Nat.cast_sum]
  apply sum_congr rfl
  intro j _
  split
  · rw [Nat.cast_mul,Nat.cast_pow]
  · rw [Nat.cast_zero,vanish ho _ (by omega),mul_zero]

omit ho in
lemma packed_cast (f : ℕ → ℕ) :
    (packed f : ZMod o) = ∑ j ∈ range 1024, (f j : ZMod o) * (radix:ZMod o)^j := by
  rw [packed_eq,Nat.cast_sum]
  simp only [Nat.cast_mul,Nat.cast_pow]

lemma serial_pos (r : ℕ) (f : ℕ → ℕ) (hf : f 0 = 0) :
    (serial r f : ZMod o) =
      ∑ j ∈ Icc 1 1023, (f j:ZMod o) * (radix:ZMod o)^(r*j) := by
  have e : range 1024 = insert 0 (Icc 1 1023) := by ext k; simp; omega
  rw [serial_cast ho,e,sum_insert (by simp),hf,Nat.cast_zero,zero_mul,zero_add]
  exact sum_congr rfl (fun j _ => by rw [Nat.mul_comm j r])

lemma step_cast (a : ℕ → ℕ) (i : ℕ) :
    (step a i : ZMod o) =
      ∑ k ∈ Icc 1 1023, ((k * a k:ℕ):ZMod o) * (radix:ZMod o)^(i*k) :=
  serial_pos ho i (scaled a) (by simp [scaled])

/-- Both parts of the divisor sum are packed separately. Once i and k are
both at least 32 the term vanishes in the quotient ring. -/
lemma divisor_cast (a : ℕ → ℕ) :
    (divisorPack a : ZMod o) = ∑ i ∈ Icc 1 1023, (step a i : ZMod o) := by
  let F (i k : ℕ) := ((k*a k:ℕ):ZMod o) * (radix:ZMod o)^(i*k)
  have sp (k : ℕ) :
      (serial k (fun i => if 31 < i then k*a k else 0) : ZMod o) =
      ∑ i ∈ Icc 1 1023, if 31 < i then F i k else 0 := by
    rw [serial_pos ho _ _ (by simp)]
    apply sum_congr rfl
    intro i _
    unfold F
    rw [Nat.mul_comm k i]
    split
    · rfl
    · rw [Nat.cast_zero,zero_mul]
  have e : Icc 1 31 = (Icc 1 1023).filter (fun i => ¬31 < i) := by
    ext i; simp; omega
  unfold divisorPack
  rw [sPos_eq,sPos_eq,Nat.cast_add,Nat.cast_sum,Nat.cast_sum]
  simp only [sp]
  rw [sum_comm (s:=Icc 1 31) (t:=Icc 1 1023),e,sum_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  by_cases h : 31 < i
  · simp only [h,not_true_eq_false,ite_false,ite_true,zero_add]
    rw [step_cast ho]
    apply sum_subset (filter_subset _ _)
    intro k hk h'
    have z : 32 ≤ k := by
      by_contra hz; exact h' (mem_filter.mpr ⟨hk,by omega⟩)
    have v : 1024 ≤ i*k := Nat.mul_le_mul (show 32 ≤ i from h) z
    unfold F
    rw [vanish ho _ v,mul_zero]
  · simp [h]
end

#print axioms divisor_cast
end KimPark.Fast
