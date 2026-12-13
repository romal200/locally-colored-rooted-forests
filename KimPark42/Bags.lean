import KimPark42.Jet

noncomputable section
namespace KimPark.Bag
open Finset
variable {α : Type}

/-- Weight of an unordered family, counting repeated entries. -/
def total (w : α → ℕ) : Multiset α →+ ℕ where
  toFun s := (s.map w).sum
  map_zero' := by simp
  map_add' := by intro a b; simp

lemma total_apply (w : α → ℕ) (s : Multiset α) : total w s = (s.map w).sum := rfl

@[simp] lemma singleton (w : α → ℕ) (a : α) : total w {a} = w a := by
  simp [total_apply]

@[simp] lemma copied (w : α → ℕ) (i : ℕ) (a : α) :
    total w (Multiset.replicate i a) = i * w a := by
  simp [total_apply]

/-- With c = none the number of entries is unrestricted. With c = some j
we include all j entries, even those of weight zero. -/
def Size (c : Option ℕ) (b : ℕ) : Prop := ∀ j, c = some j → b = j

abbrev Atom (w : α → ℕ) (k : ℕ) := {a : α // w a = k}
abbrev Bags (w : α → ℕ) (c : Option ℕ) (n : ℕ) :=
  {s : Multiset α // total w s = n ∧ Size c s.card}

def upper (c : Option ℕ) (n : ℕ) := min (c.getD n) n
def drop (c : Option ℕ) (i : ℕ) := c.map (fun j => j-i)

variable [DecidableEq α] (w : α → ℕ) (c : Option ℕ) (n : ℕ)

/-- For each distinct entry mark one of its copies and one of the
weight units of that copy. The first index is zero based. -/
abbrev Token (s : Multiset α) :=
  Σ a : ↥s.toFinset, Fin (s.count a.val) × Fin (w a.val)
abbrev Mark := Σ s : Bags w c n, Token w s.val

lemma tokenCard (s : Multiset α) : Nat.card (Token w s) = total w s := by
  have e := congrArg (total w) (Multiset.toFinset_sum_count_nsmul_eq s)
  rw [map_sum] at e
  simp only [map_nsmul,singleton,smul_eq_mul] at e
  unfold Token
  rw [Nat.card_sigma]
  simp only [Nat.card_prod,Nat.card_fin]
  exact (sum_coe_sort s.toFinset (fun a => s.count a * w a)).trans e

lemma markCard [Finite (Bags w c n)] :
    Nat.card (Mark w c n) = n * Nat.card (Bags w c n) := by
  let inst := Fintype.ofFinite (Bags w c n)
  unfold Mark
  rw [Nat.card_sigma]
  have e (s : Bags w c n) : Nat.card (Token w s.val) = n :=
    (tokenCard _ _).trans s.property.1
  simp only [e,Finset.sum_const,Finset.card_univ,Nat.card_eq_fintype_card,smul_eq_mul,mul_comm]

/-- Choose the number of copies removed, the weight of an entry, the
entry and the marked unit, then the smaller multiset. -/
abbrev Pieces :=
  Σ i : ↥(Icc 1 (upper c n)), Σ k : ↥(Icc 1 (n/i.val)),
    Atom w k.val × Fin k.val × Bags w (drop c i.val) (n-i.val*k.val)


variable {w c n}

lemma markExt {x y : Mark w c n}
    (hs : x.1.val = y.1.val)
    (ha : x.2.1.val = y.2.1.val)
    (hi : x.2.2.1.val = y.2.2.1.val)
    (hu : x.2.2.2.val = y.2.2.2.val) : x = y := by
  rcases x with ⟨⟨s,h⟩,⟨a,g⟩,⟨i,p⟩,⟨u,q⟩⟩
  rcases y with ⟨⟨t,h'⟩,⟨b,g'⟩,⟨j,p'⟩,⟨v,q'⟩⟩
  dsimp at hs ha hi hu
  subst t b j v; rfl

omit [DecidableEq α] in
lemma pieceExt {x y : Pieces w c n}
    (hi : x.1.val = y.1.val)
    (hk : x.2.1.val = y.2.1.val)
    (ha : x.2.2.1.val = y.2.2.1.val)
    (hu : x.2.2.2.1.val = y.2.2.2.1.val)
    (hs : x.2.2.2.2.val = y.2.2.2.2.val) : x = y := by
  rcases x with ⟨⟨i,h⟩,⟨k,g⟩,⟨a,p⟩,⟨u,q⟩,⟨s,t⟩⟩
  rcases y with ⟨⟨j,h'⟩,⟨l,g'⟩,⟨b,p'⟩,⟨v,q'⟩,⟨r,t'⟩⟩
  dsimp at hi hk ha hu hs
  subst j l b v r; rfl

def assemble (x : Pieces w c n) : Mark w c n := by
  let i := x.1.val
  let k := x.2.1.val
  let a := x.2.2.1.val
  let s := x.2.2.2.2.val
  let b := s + Multiset.replicate i a
  have hi : 1 ≤ i ∧ i ≤ upper c n := mem_Icc.mp x.1.property
  have hk : 1 ≤ k ∧ k ≤ n/i := mem_Icc.mp x.2.1.property
  have hw : w a = k := x.2.2.1.property
  have hs : total w s = n-i*k ∧ Size (drop c i) s.card := x.2.2.2.2.property
  have hk' := (Nat.le_div_iff_mul_le hi.1).mp hk.2
  rw [mul_comm] at hk'
  have e : i ≤ b.count a := by simp [b]
  refine ⟨⟨b,?_,?_⟩,⟨a,?_⟩,⟨i-1,?_⟩,⟨x.2.2.2.1.val,?_⟩⟩
  · unfold b
    rw [map_add,copied,hs.1,hw,Nat.sub_add_cancel hk']
  · intro j cj
    have sij : s.card = j-i := hs.2 (j-i) (by simp [drop,cj])
    have q : i ≤ j := by simpa [upper,cj] using (le_min_iff.mp hi.2).1
    simp [b,sij,Nat.sub_add_cancel q]
  · exact Multiset.mem_toFinset.mpr (Multiset.count_pos.mp (hi.1.trans e))
  · change i-1 < b.count a
    omega
  · exact hw.symm ▸ x.2.2.2.1.isLt


def peel (x : Mark w c n) : Pieces w c n := by
  let s := x.1.val
  let a := x.2.1.val
  let i := x.2.2.1.val + 1
  let k := w a
  let t := s - Multiset.replicate i a
  have ri : i ≤ s.count a := x.2.2.1.isLt
  have si : i ≤ s.card := ri.trans (Multiset.count_le_card a s)
  have u : t + Multiset.replicate i a = s :=
    Multiset.sub_add_cancel (Multiset.le_count_iff_replicate_le.mp ri)
  have h : total w s = n ∧ Size c s.card := x.1.property
  have q : total w t + i*k = n := by
    rw [show i*k = total w (Multiset.replicate i a) from (copied w i a).symm,← map_add,u,h.1]
  have ik : i*k ≤ n := by omega
  have kp : 1 ≤ k := Nat.zero_lt_of_lt x.2.2.2.isLt
  have ip : 1 ≤ i := Nat.succ_pos _
  have it : i ≤ n := (Nat.le_mul_of_pos_right _ kp).trans ik
  have e : i ≤ upper c n := by
    apply le_min _ it
    cases hc : c with
    | none => exact it
    | some j => simpa [h.2 j hc] using si
  refine ⟨⟨i,mem_Icc.mpr ⟨ip,e⟩⟩,⟨k,mem_Icc.mpr ⟨kp,?_⟩⟩,⟨a,rfl⟩,x.2.2.2,⟨t,?_,?_⟩⟩
  · exact (Nat.le_div_iff_mul_le ip).mpr (by rwa [mul_comm])
  · change total w t = n-i*k; omega
  · intro j hj
    have sc : t.card + i = s.card := by simpa using congrArg Multiset.card u
    cases hc : c with
    | none => simp [drop,hc] at hj
    | some l =>
      have he : s.card = l := h.2 l hc
      have hj' : l-i = j := by simpa [drop,hc] using hj
      omega

def matching (w : α → ℕ) (c : Option ℕ) (n : ℕ) : Mark w c n ≃ Pieces w c n where
  toFun := peel
  invFun := assemble
  left_inv x := by
    apply markExt
    · exact Multiset.sub_add_cancel (Multiset.le_count_iff_replicate_le.mp x.2.2.1.isLt)
    · rfl
    · rfl
    · rfl
  right_inv y := by
    have e : y.1.val-1+1 = y.1.val := Nat.sub_add_cancel (mem_Icc.mp y.1.property).1
    apply pieceExt
    · exact e
    · exact y.2.2.1.property
    · rfl
    · rfl
    · change y.2.2.2.2.val + Multiset.replicate y.1.val y.2.2.1.val -
        Multiset.replicate (y.1.val-1+1) y.2.2.1.val = y.2.2.2.2.val
      rw [e,Multiset.add_sub_cancel_right]


omit [DecidableEq α] in
theorem recurrence (w : α → ℕ) (c : Option ℕ) {n : ℕ} (hn : 0 < n)
    (a : ∀ k, 0 < k → k ≤ n → Finite (Atom w k))
    (b : ∀ i, 0 < i → i ≤ upper c n → ∀ d < n, Finite (Bags w (drop c i) d)) :
    Finite (Bags w c n) ∧ n * Nat.card (Bags w c n) =
      Rec.conv n (upper c n) (fun k => Nat.card (Atom w k))
        (fun i d => Nat.card (Bags w (drop c i) d)) := by
  classical
  let I := ↥(Icc 1 (upper c n))
  let K (i : I) := ↥(Icc 1 (n/i.val))
  have ea (i : I) (k : K i) : Finite (Atom w k.val) :=
    a k.val (mem_Icc.mp k.property).1
      ((mem_Icc.mp k.property).2.trans (Nat.div_le_self _ _))
  have eb (i : I) (k : K i) : Finite (Bags w (drop c i.val) (n-i.val*k.val)) :=
    b i.val (mem_Icc.mp i.property).1 (mem_Icc.mp i.property).2 _
      (Nat.sub_lt hn (Nat.mul_pos (mem_Icc.mp i.property).1 (mem_Icc.mp k.property).1))
  let D (i : I) (k : K i) :=
    Atom w k.val × Fin k.val × Bags w (drop c i.val) (n-i.val*k.val)
  have fd (i : I) (k : K i) : Finite (D i k) := by
    have := ea i k
    have := eb i k
    unfold D; infer_instance
  have fp : Finite (Pieces w c n) := by
    change Finite (Σ i : I, Σ k : K i, D i k)
    infer_instance
  have fm : Finite (Mark w c n) := Finite.of_equiv _ (matching w c n).symm
  have fs : Finite (Bags w c n) := by
    apply Finite.of_surjective (fun x : Mark w c n => x.1)
    intro s
    have p : 0 < Nat.card (Token w s.val) := by rw [tokenCard,s.property.1]; exact hn
    obtain ⟨t⟩ := (Nat.card_pos_iff.mp p).1
    exact ⟨⟨s,t⟩,rfl⟩
  refine ⟨fs,?_⟩
  rw [← markCard,Nat.card_congr (matching w c n)]
  change Nat.card (Σ i : I, Σ k : K i, D i k) = _
  rw [Nat.card_sigma,Rec.conv,Jet.posSum,← sum_coe_sort (Icc 1 (upper c n))]
  apply sum_congr rfl
  intro i _
  rw [Nat.card_sigma,Jet.posSum,← sum_coe_sort (Icc 1 (n/i.val))]
  apply sum_congr rfl
  intro k _
  unfold D
  rw [Nat.card_prod,Nat.card_prod,Nat.card_fin]
  ring

#print axioms recurrence
end KimPark.Bag
