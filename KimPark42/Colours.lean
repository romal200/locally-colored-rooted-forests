import KimPark42.Bags

noncomputable section
namespace KimPark
open Finset

/-- Forget the order on an indexed finite family, retaining multiplicities. -/
def unordered {ι α : Type} [Fintype ι] (f : ι → α) : Multiset α := univ.val.map f

section
variable {ι κ α : Type} [Fintype ι] [Fintype κ]

@[simp] lemma unordered_card (f : ι → α) :
    (unordered f).card = Fintype.card ι := by simp [unordered]

lemma unordered_count [DecidableEq α] (f : ι → α) (a : α) :
    (unordered f).count a = Fintype.card {x : ι // f x = a} := by
  rw [unordered,Multiset.count_map,Fintype.card_subtype]
  simp only [eq_comm (a:=a)]
  rfl

lemma unordered_eq (f : ι → α) (g : κ → α) :
    unordered f = unordered g ↔ ∃ e : ι ≃ κ, ∀ i, f i = g (e i) := by
  classical
  constructor
  · intro h
    have q (a : α) : Fintype.card {x : ι // f x = a} = Fintype.card {y : κ // g y = a} := by
      exact (unordered_count f a).symm.trans ((congrArg (Multiset.count a) h).trans (unordered_count g a))
    let e := fun a => Fintype.equivOfCardEq (q a)
    exact ⟨Equiv.ofFiberEquiv e,fun i => (Equiv.ofFiberEquiv_map e i).symm⟩
  · rintro ⟨e,he⟩
    have t : f = g ∘ e := funext he
    rw [t,unordered,unordered,← Multiset.map_map,Multiset.map_univ_val_equiv]

lemma enumerate (s : Multiset α) (n : ℕ) (h : s.card = n) :
    ∃ f : Fin n → α, unordered f = s := by
  subst n
  induction s using Quotient.inductionOn with
  | _ l =>
    change ∃ f : Fin l.length → α, unordered f = (l : Multiset α)
    refine ⟨l.get,?_⟩
    rw [unordered,Finset.val_univ_fin]
    exact congrArg (fun a : List α => (a : Multiset α)) (List.map_get_finRange l)

lemma total_unordered (w : α → ℕ) (f : ι → α) :
    Bag.total w (unordered f) = ∑ i, w (f i) := by
  rw [Bag.total_apply,unordered,Multiset.map_map]
  rfl
end

/-- A finite rooted tree with m named edge colours. The edges of colour c
are indexed by Fin (arity c). These indices are forgotten by isomorphism. -/
inductive Raw (m : ℕ) : Type
  | node (arity : Fin m → ℕ) (child : (c : Fin m) → Fin (arity c) → Raw m)

namespace Raw
variable {m : ℕ}

def size : Raw m → ℕ
  | .node _ x => (∑ c, ∑ j, size (x c j)) + 1

/-- Each parent chooses its own permutation of the m colours and, for
each colour, a bijection of the children having that colour. -/
def Local : Raw m → Raw m → Prop
  | .node p x, .node q y =>
    ∃ σ : Equiv.Perm (Fin m), ∀ c, ∃ e : Fin (p c) ≃ Fin (q (σ c)),
      ∀ j, Local (x c j) (y (σ c) (e j))

lemma refl (x : Raw m) : Local x x := by
  induction x with
  | node p x ih =>
    rw [Local]
    exact ⟨Equiv.refl _,fun c => ⟨Equiv.refl _,fun j => ih c j⟩⟩

lemma symm {x y : Raw m} (h : Local x y) : Local y x := by
  induction x generalizing y with
  | node p x ih =>
    cases y with
    | node q y =>
      rw [Local] at h ⊢
      obtain ⟨σ,h⟩ := h
      refine ⟨σ.symm,?_⟩
      intro d
      obtain ⟨c,rfl⟩ := σ.surjective d
      rw [σ.symm_apply_apply]
      obtain ⟨e,he⟩ := h c
      refine ⟨e.symm,?_⟩
      intro k
      obtain ⟨j,rfl⟩ := e.surjective k
      rw [e.symm_apply_apply]
      exact ih c j (he j)


lemma trans {x y z : Raw m} (h : Local x y) (g : Local y z) : Local x z := by
  induction x generalizing y z with
  | node p x ih =>
    cases y with
    | node q y =>
      cases z with
      | node r z =>
        rw [Local] at h g ⊢
        obtain ⟨σ,h⟩ := h
        obtain ⟨τ,g⟩ := g
        refine ⟨σ.trans τ,?_⟩
        intro c
        obtain ⟨e,he⟩ := h c
        obtain ⟨u,hu⟩ := g (σ c)
        exact ⟨e.trans u,fun j => ih c j (he j) (hu (e j))⟩

instance localSetoid (m : ℕ) : Setoid (Raw m) where
  r := Local
  iseqv := ⟨refl,symm,trans⟩

lemma size_eq {x y : Raw m} (h : Local x y) : size x = size y := by
  induction x generalizing y with
  | node p x ih =>
    cases y with
    | node q y =>
      rw [size,size]
      rw [Local] at h
      obtain ⟨σ,h⟩ := h
      congr 1
      exact Fintype.sum_equiv σ _ _ fun c => by
        obtain ⟨e,he⟩ := h c
        exact Fintype.sum_equiv e _ _ (fun j => ih c j (he j))

lemma size_pos (x : Raw m) : 0 < size x := by
  cases x
  rw [size]
  exact Nat.succ_pos _

end Raw

/-- Classes of rooted trees up to local colour permutations. -/
def Tree (m : ℕ) := Quotient (Raw.localSetoid m)
abbrev Forest (m : ℕ) := Multiset (Tree m)

namespace Tree
variable {m : ℕ}

def cls (x : Raw m) : Tree m := Quotient.mk _ x
lemma cls_eq (x y : Raw m) : cls x = cls y ↔ Raw.Local x y :=
  ⟨fun h => Quotient.exact h,fun h => Quotient.sound h⟩
lemma cls_surj : Function.Surjective (cls (m:=m)) := by
  intro t
  exact Quotient.exists_rep t

def size : Tree m → ℕ := Quotient.lift Raw.size (fun _ _ h => Raw.size_eq h)

lemma size_pos (x : Tree m) : 0 < size x := by
  obtain ⟨a,rfl⟩ := cls_surj x
  exact a.size_pos

def children : Raw m → Multiset (Forest m)
  | .node _ x => unordered (fun c => unordered (fun j => cls (x c j)))

lemma same (x y : Raw m) : children x = children y ↔ Raw.Local x y := by
  cases x with
  | node p x =>
    cases y with
    | node q y =>
      rw [children,children,Raw.Local]
      simp only [unordered_eq,cls_eq]

def groups : Tree m → Multiset (Forest m) :=
  Quotient.lift children fun x y h => (same x y).mpr h

lemma groups_inj : Function.Injective (groups (m:=m)) := by
  intro x y h
  obtain ⟨a,rfl⟩ := cls_surj x
  obtain ⟨b,rfl⟩ := cls_surj y
  exact (cls_eq _ _).mpr ((same a b).mp h)

lemma groups_card (t : Tree m) : (groups t).card = m := by
  obtain ⟨x,rfl⟩ := cls_surj t
  change (children x).card = m
  cases x; simp [children]

lemma groups_weight (t : Tree m) :
    Bag.total (Bag.total size) (groups t) + 1 = size t := by
  obtain ⟨x,rfl⟩ := cls_surj t
  change Bag.total (Bag.total size) (children x) + 1 = Raw.size x
  cases x
  simp only [children,total_unordered,Raw.size]
  rfl


lemma forestRepresent (s : Forest m) :
    ∃ x : Fin s.card → Raw m, unordered (fun j => cls (x j)) = s := by
  obtain ⟨f,hf⟩ := enumerate s s.card rfl
  choose x hx using (fun i => cls_surj (f i))
  exact ⟨x,by simpa only [hx] using hf⟩

lemma groups_surj (s : Multiset (Forest m)) (hs : s.card = m) :
    ∃ t : Tree m, groups t = s := by
  obtain ⟨f,hf⟩ := enumerate s m hs
  choose x hx using (fun i => forestRepresent (f i))
  refine ⟨cls (.node (fun i => (f i).card) x),?_⟩
  change unordered (fun i => unordered (fun j => cls (x i j))) = s
  simpa only [hx] using hf

abbrev Layer (m j n : ℕ) := Bag.Bags (Bag.total (size (m:=m))) (some j) n
abbrev Sized (m n : ℕ) := Bag.Atom (size (m:=m)) n

def project (m n : ℕ) (t : Sized m (n+1)) : Layer m m n :=
  ⟨groups t.val, Nat.succ.inj ((groups_weight t.val).trans t.property),
    by intro j hj; simpa using (groups_card t.val).trans (Option.some.inj hj)⟩

/-- Removing the root leaves m unordered (possibly empty) forests,
one for each colour before forgetting the colour names. -/
def cutRoot (m n : ℕ) : Sized m (n+1) ≃ Layer m m n :=
  Equiv.ofBijective (project m n) (by
    constructor
    · intro x y h
      exact Subtype.ext (groups_inj (congrArg Subtype.val h))
    · intro s
      obtain ⟨t,ht⟩ := groups_surj s.val (s.property.2 m rfl)
      have e : size t = n+1 := by rw [← groups_weight,ht,s.property.1]
      exact ⟨⟨t,e⟩,Subtype.ext ht⟩)

#print axioms cutRoot
end Tree

/-- An indexed family of rooted trees before forgetting the order of its
components and the local edge colour names. -/
def RawForest (m : ℕ) := Σ b : ℕ, Fin b → Raw m

namespace RawForest
variable {m : ℕ}

def Local (x y : RawForest m) :=
  ∃ e : Fin x.1 ≃ Fin y.1, ∀ i, Raw.Local (x.2 i) (y.2 (e i))

def components (x : RawForest m) : Forest m := unordered (fun i => Tree.cls (x.2 i))

lemma same (x y : RawForest m) : components x = components y ↔ Local x y := by
  simp only [components,unordered_eq,Tree.cls_eq,Local]

instance localSetoid (m : ℕ) : Setoid (RawForest m) where
  r := Local
  iseqv := by
    constructor
    · intro x; exact (same x x).mp rfl
    · intro x y h; exact (same y x).mp ((same x y).mpr h).symm
    · intro x y z h k; exact (same x z).mp (((same x y).mpr h).trans ((same y z).mpr k))

def size (x : RawForest m) := ∑ i, (x.2 i).size
lemma size_eq (x : RawForest m) : Bag.total Tree.size (components x) = size x := by
  rw [components,total_unordered]
  rfl

end RawForest

def ForestClass (m : ℕ) := Quotient (RawForest.localSetoid m)

namespace ForestClass
variable {m : ℕ}

def size : ForestClass m → ℕ := Quotient.lift RawForest.size
  (fun x y h => by rw [← RawForest.size_eq,← RawForest.size_eq y,(RawForest.same x y).mpr h])

def forget : ForestClass m → Forest m := Quotient.lift RawForest.components
    fun x y h => (RawForest.same x y).mpr h

def unorder (m : ℕ) : ForestClass m ≃ Forest m :=
  Equiv.ofBijective forget (by
    constructor
    · intro x y
      obtain ⟨a,rfl⟩ := Quotient.exists_rep x
      obtain ⟨b,rfl⟩ := Quotient.exists_rep y
      exact fun h => Quotient.sound ((RawForest.same a b).mp h)
    · intro s
      obtain ⟨x,hx⟩ := Tree.forestRepresent s
      exact ⟨Quotient.mk _ (⟨s.card,x⟩ : RawForest m),hx⟩)

lemma weight (x : ForestClass m) : Bag.total Tree.size (unorder m x) = size x := by
  obtain ⟨a,rfl⟩ := Quotient.exists_rep x
  exact RawForest.size_eq a

abbrev Sized (m n : ℕ) := Bag.Atom (size (m:=m)) n

def decompose (m n : ℕ) : Sized m n ≃ Bag.Bags (Tree.size (m:=m)) none n :=
  Equiv.subtypeEquiv (unorder m) (fun x => by
    rw [weight]
    simp [Bag.Size])

#print axioms decompose
end ForestClass
end KimPark
