import KimPark42.PackedDigits

noncomputable section
namespace KimPark.Fast
open Finset
variable {o : ℕ} (ho : o = order)
include ho
set_option maxHeartbeats 500000

/-- A shifted row, truncated in the residue ring. -/
lemma shift (c d : ℕ) (g : ℕ → ℕ) :
    ((c:ZMod o) * (radix:ZMod o)^d) * (packed g:ZMod o) =
      ∑ n ∈ range 1024, ((if d ≤ n then c*g (n-d) else 0:ℕ):ZMod o) *
        (radix:ZMod o)^n := by
  let G (n : ℕ) := ((if d ≤ n then c*g (n-d) else 0:ℕ):ZMod o) * (radix:ZMod o)^n
  have eq : ∑ n ∈ range 1024, G n = ∑ n ∈ range (d+1024), G n := by
    apply sum_subset (range_mono (Nat.le_add_left _ _))
    intro k _ h
    unfold G
    rw [vanish ho k (by simpa using h),mul_zero]
  change _ = ∑ n ∈ range 1024, G n
  rw [eq,sum_range_add,sum_eq_zero (s:=range d) (f:=G) (by
    intro i hi
    unfold G
    rw [ite_eq_right (not_le.mpr (mem_range.mp hi)),Nat.cast_zero,zero_mul]),zero_add,
    packed_cast,mul_sum]
  apply sum_congr rfl
  intro i _
  unfold G
  rw [ite_eq_left (Nat.le_add_right _ _),Nat.add_sub_cancel_left,Nat.cast_mul,pow_add]
  generalize (radix:ZMod o) = X
  ring

omit ho in
lemma conv_expansion (a : ℕ → ℕ) (b : ℕ → ℕ → ℕ) (n J : ℕ) (hn : n ≤ 1023) :
    Rec.conv n (min J n) a b =
      ∑ i ∈ Icc 1 J, ∑ k ∈ Icc 1 1023, if i*k ≤ n then k*a k*b i (n-i*k) else 0 := by
  unfold Rec.conv
  rw [pos_eq]
  have sub : Icc 1 (min J n) ⊆ Icc 1 J := Icc_subset_Icc le_rfl (min_le_left J n)
  rw [sum_subset sub (by
    intro i hi h
    have e := mem_Icc.mp hi
    have u : n < i := by simp at h; omega
    rw [Nat.div_eq_of_lt u,Rec.sumPos])]
  apply sum_congr rfl
  intro i hi
  have ip := (mem_Icc.mp hi).1
  have s : Icc 1 (n/i) = (Icc 1 1023).filter (fun k => i*k ≤ n) := by
    ext k
    rw [mem_filter,mem_Icc,mem_Icc, Nat.le_div_iff_mul_le ip, mul_comm k i]
    constructor
    · intro p
      have := Nat.le_mul_of_pos_left k ip
      exact ⟨⟨p.1,by omega⟩,p.2⟩
    · exact fun e => ⟨e.1.1,e.2⟩
  rw [pos_eq,s,sum_filter]

lemma product (a : ℕ → ℕ) (b : ℕ → ℕ → ℕ) (J : ℕ) :
    (∑ i ∈ Icc 1 J, (step a i:ZMod o) * packed (b i)) =
      (packed (fun n => Rec.conv n (min J n) a b):ZMod o) := by
  rw [packed_cast]
  have h (i : ℕ) (_ : i ∈ Icc 1 J) :
      (step a i:ZMod o) * packed (b i) =
      ∑ n ∈ range 1024, (∑ k ∈ Icc 1 1023, ((if i*k ≤ n then k*a k * b i (n-i*k)
        else 0 : ℕ):ZMod o)) * (radix:ZMod o)^n := by
    rw [step_cast ho,sum_mul]
    simp only [shift ho]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => (sum_mul _ _ _).symm
  rw [sum_congr rfl h,sum_comm]
  apply sum_congr rfl
  intro n hn
  rw [conv_expansion a b n J (by have := mem_range.mp hn; omega)]
  simp only [Nat.cast_sum,sum_mul]

lemma unbounded_product (a b : ℕ → ℕ) :
    ((divisorPack a:ZMod o) * packed b) =
      (packed (fun n => Rec.conv n n a (fun _ => b)):ZMod o) := by
  rw [divisor_cast ho,sum_mul,product ho a (fun _ => b),packed_cast,packed_cast]
  apply sum_congr rfl
  intro n hn
  rw [min_eq_right (show n ≤ 1023 by have := mem_range.mp hn; omega)]

#print axioms unbounded_product
end KimPark.Fast
