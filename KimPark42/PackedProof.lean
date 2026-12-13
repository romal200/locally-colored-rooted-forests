import KimPark42.PackedMultiply

noncomputable section
namespace KimPark.Fast
open Finset

/-- The input tables include an explicit upper bound on every cell. -/
def Fits (a : ℕ → ℕ) := ∀ n ≤ 1023, a n < limit

lemma fit_spec {a : ℕ → ℕ} (h : fit a = true) : a 0 = 1 ∧ Fits a := by
  simpa only [fit,Bool.and_eq_true,beq_iff_eq,every_spec,decide_eq_true_eq,Fits] using h

lemma small_scaled {a : ℕ → ℕ} (ha : Fits a) (n : ℕ) (hn : n < 1024) :
    scaled a n < radix := by
  have h : 1023 * limit < radix := by decide +kernel
  exact lt_of_le_of_lt (Nat.mul_le_mul (by omega : n ≤ 1023) (ha n (by omega)).le) h

lemma sum_bound (f : ℕ → ℕ) {n b : ℕ} (h : ∀ i, 1 ≤ i → i ≤ n → f i ≤ b) :
    Rec.sumPos f n ≤ n*b := by
  rw [pos_eq]
  have t := sum_le_card_nsmul (Icc 1 n) f b
    (fun i hi => h i (mem_Icc.mp hi).1 (mem_Icc.mp hi).2)
  simpa only [Nat.card_Icc,Nat.add_sub_cancel,smul_eq_mul] using t

/-- No carry can affect a coefficient of degree at most 1023. -/
lemma small_conv {a : ℕ → ℕ} {b : ℕ → ℕ → ℕ} {J n : ℕ} (ha : Fits a)
    (hb : ∀ i, 1 ≤ i → i ≤ J → Fits (b i)) (w : J ≤ n) (hn : n < 1024) :
    Rec.conv n J a b < radix := by
  have e : 1023 * (1023 * (1023 * limit * limit)) < radix := by decide +kernel
  have h : n ≤ 1023 := by omega
  apply lt_of_le_of_lt _ e
  apply le_trans _ (Nat.mul_le_mul_right _ (w.trans h))
  apply sum_bound
  intro i hi hi'
  apply le_trans _ (Nat.mul_le_mul_right _ ((Nat.div_le_self n i).trans h))
  apply sum_bound
  intro k _ hk
  have kl := hk.trans ((Nat.div_le_self n i).trans h)
  exact Nat.mul_le_mul (Nat.mul_le_mul kl (ha k kl).le)
    (hb i hi hi' _ ((Nat.sub_le _ _).trans h)).le

lemma mod_cast_eq {o a b : ℕ} (ho : o = order)
    (e : (reduce a == reduce b) = true) :
    (a : ZMod o) = (b : ZMod o) := by
  rw [beq_iff_eq,reduce_eq,reduce_eq] at e
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr (show a % o = b % o by rw [ho,e])

variable {A : Rec.Model} {m : ℕ} {o : ℕ} (ho : o = order)
include ho

lemma packed_forest (h : forestTest A m = true) :
    (packed (scaled A.f) : ZMod o) = packed (Rec.forest A m) := by
  apply (mod_cast_eq ho h).trans
  rw [Nat.cast_mul]
  exact unbounded_product ho (fun k => A.h m (k-1)) A.f

lemma packed_groups (j : ℕ) (hj : j ≤ m) (h : groupsTest A m j = true) :
    (packed (scaled (A.h j)) : ZMod o) = packed (Rec.groups A m j) := by
  apply (mod_cast_eq ho h).trans
  by_cases z : m = 0
  · subst m
    have e : j = 0 := by omega
    subst j
    rw [ite_eq_left rfl,Nat.cast_mul,unbounded_product ho]
    unfold Rec.groups Rec.width
    simp only [ite_true,Nat.zero_sub]
  · rw [ite_eq_right z,sPos_eq,Nat.cast_sum]
    simp only [Nat.cast_mul]
    rw [product ho A.f (fun i => A.h (j-i))]
    unfold Rec.groups Rec.width
    simp only [ite_eq_right z]


omit ho in
theorem checked (base : initial A m = true)
    (forest : forestTest A m = true) (groups : allGroups A m = true) :
    Rec.Valid A m 1023 := by
  rw [initial,Bool.and_eq_true,every_spec] at base
  rw [allGroups,every_spec] at groups
  have f := fit_spec base.1
  have t (j : ℕ) (hj : j ≤ m) := fit_spec (base.2 j hj)
  have smf (n : ℕ) (hn : n < 1024) : Rec.forest A m n < radix := by
    apply small_conv _ _ le_rfl hn
    · exact fun k hk => (t m le_rfl).2 _ (by omega)
    · exact fun _ _ _ => f.2
  have smg (j : ℕ) (hj : j ≤ m) (n : ℕ) (hn : n < 1024) :
      Rec.groups A m j n < radix := by
    apply small_conv f.2 (fun i _ _ => (t (j-i) (by omega)).2) _ hn
    unfold Rec.width; split <;> omega
  have main {d : ℕ} (hd : d = order) : Rec.Valid A m 1023 := by
    intro n hn
    refine ⟨?_,?_⟩
    · split
      · exact f.1
      · exact read_back hd _ _ (small_scaled f.2) smf (packed_forest hd forest) n hn
    · intro j hj
      split
      · exact (t j hj).1
      · exact read_back hd _ _ (small_scaled (t j hj).2) (smg j hj)
          (packed_groups hd j hj (groups j hj)) n hn
  exact main rfl

omit ho in
theorem separated {A B : Rec.Model} {a b m : ℕ} (ha : 0 < a) (ham : a ≤ m)
    (hb : m ≤ b ∨ b = 0)
    (va : Rec.Valid A a 1023) (vb : Rec.Valid B b 1023)
    (hs : separation A B a b = true)
    (D : Rec.Model) (hd : Rec.Valid D m 1023) :
    ∀ n ≤ 1023, Rec.Desired (D.f n) (D.h m n) n := by
  intro n hn
  have left := Rec.comparison (by omega : a ≠ 0) (Or.inl ham) va hd n hn
  have right := Rec.comparison (by omega : m ≠ 0) hb hd vb n hn
  have l := left.2 a le_rfl m le_rfl (Or.inl ham)
  have r := right.2 m le_rfl b le_rfl hb
  have q := every_spec.mp hs n hn
  simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at q
  have l' := left.1
  have r' := right.1
  unfold Rec.Desired
  omega

#print axioms checked
#print axioms separated
end KimPark.Fast
