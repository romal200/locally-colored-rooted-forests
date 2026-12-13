import KimPark42.Colours
import KimPark42.Certify

noncomputable section
namespace KimPark
open Bag

/-- Numbers in Conjecture 4.2. Vertices are counted including the root. -/
def t (m n : ℕ) := Nat.card (Tree.Sized m n)
def f (m n : ℕ) := Nat.card (ForestClass.Sized m n)

namespace Count
abbrev Collection (m n : ℕ) := Bags (Tree.size (m:=m)) none n

def model (m : ℕ) : Rec.Model where
  f n := Nat.card (Collection m n)
  h j n := Nat.card (Tree.Layer m j n)

lemma countF (m n : ℕ) : f m n = (model m).f n :=
  Nat.card_congr (ForestClass.decompose m n)

lemma countT (m n : ℕ) : t m (n+1) = (model m).h m n :=
  Nat.card_congr (Tree.cutRoot m n)

def plain (m n : ℕ) :
    Atom (total (Tree.size (m:=m))) n ≃ Collection m n :=
  Equiv.subtypeEquiv (Equiv.refl _) (by simp [Size])

lemma weighted_zero {α : Type} {w : α → ℕ} {s : Multiset α} (h : total w s = 0)
    (x : α) (hx : x ∈ s) : w x = 0 :=
  Multiset.sum_eq_zero_iff.mp h _ (Multiset.mem_map.mpr ⟨x,hx,rfl⟩)

lemma empty {m : ℕ} {s : Forest m} (h : total Tree.size s = 0) : s = 0 :=
  Multiset.eq_zero_of_forall_notMem fun x hx =>
    (Tree.size_pos x).ne' (weighted_zero h x hx)

lemma card0 (m : ℕ) : Nat.card (Collection m 0) = 1 := by
  apply Nat.card_eq_one_iff_exists.mpr
  exact ⟨⟨0,map_zero _,by simp [Size]⟩, fun y => Subtype.ext (empty y.property.1)⟩

lemma layer0 (m j : ℕ) : Nat.card (Tree.Layer m j 0) = 1 := by
  apply Nat.card_eq_one_iff_exists.mpr
  refine ⟨⟨Multiset.replicate j 0,by simp,by simp [Size]⟩,?_⟩
  intro y
  apply Subtype.ext
  exact Multiset.eq_replicate.mpr ⟨y.property.2 j rfl,fun s hs =>
    empty (weighted_zero y.property.1 s hs)⟩

variable {m n : ℕ}

lemma finiteOfOne {α : Type} (h : Nat.card α = 1) : Finite α :=
  (Nat.card_pos_iff.mp (h.symm ▸ Nat.zero_lt_one)).2

lemma congrConv {u : ℕ} {a a' : ℕ → ℕ} {b b' : ℕ → ℕ → ℕ}
    (ha : ∀ k, 0 < k → k ≤ n → a k = a' k)
    (hb : ∀ i, 0 < i → i ≤ u → ∀ d < n, b i d = b' i d) :
    Rec.conv n u a b = Rec.conv n u a' b' :=
  le_antisymm (Rec.conv_mono le_rfl (fun k hk h => (ha k hk h).le)
    (fun i hi h d hd => (hb i hi h d hd).le))
    (Rec.conv_mono le_rfl (fun k hk h => (ha k hk h).ge)
    (fun i hi h d hd => (hb i hi h d hd).ge))

def Correct (m n : ℕ) :=
  Finite (Collection m n) ∧
  (∀ j ≤ m, Finite (Tree.Layer m j n)) ∧
  Rec.Point (model m) m n


theorem correct (hm : 0 < m) (n : ℕ) : Correct m n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with e|hn
    · subst n
      exact ⟨finiteOfOne (card0 m),fun j _ => finiteOfOne (layer0 m j),
        by rw [ite_eq_left rfl]; exact card0 m,
        fun j _ => by rw [ite_eq_left rfl]; exact layer0 m j⟩
    have a (k : ℕ) (hk : 0 < k) (h : k ≤ n) :
        Finite (Atom (Tree.size (m:=m)) k) := by
      cases k with
      | zero => omega
      | succ l =>
        have := (ih l (by omega)).2.1 m le_rfl
        exact Finite.of_equiv _ (Tree.cutRoot m l).symm
    obtain ⟨fs,ef⟩ := recurrence (Tree.size (m:=m)) none hn a
      (fun _ _ _ d hd => (ih d hd).1)
    have fe : n * (model m).f n = Rec.forest (model m) m n := by
      rw [show (model m).f n = Nat.card (Collection m n) by rfl,ef]
      rw [show upper none n = n by simp [upper]]
      apply congrConv
      · intro k hk _
        cases k with
        | zero => omega
        | succ l => exact countT m l
      · intros; rfl
    have b (k : ℕ) (_ : 0 < k) (h : k ≤ n) :
        Finite (Atom (total (Tree.size (m:=m))) k) := by
      have fk : Finite (Collection m k) := by
        rcases h.eq_or_lt with q|q
        · subst k; exact fs
        exact (ih k q).1
      exact Finite.of_equiv _ (plain m k).symm
    have gr (j : ℕ) (hj : j ≤ m) : Finite (Tree.Layer m j n) ∧
        n * (model m).h j n = Rec.groups (model m) m j n := by
      obtain ⟨fg,eg⟩ := recurrence (total (Tree.size (m:=m))) (some j) hn b
        (fun i _ _ d hd => (ih d hd).2.1 (j-i) (by omega))
      refine ⟨fg,eg.trans ?_⟩
      unfold Rec.groups Rec.width
      rw [ite_eq_right hm.ne']
      apply congrConv
      · exact fun k _ _ => Nat.card_congr (plain m k)
      · intros; rfl
    exact ⟨fs,fun j hj => (gr j hj).1,
      by simpa only [ite_eq_right hn.ne'] using fe,
      fun j hj => by simpa only [ite_eq_right hn.ne'] using (gr j hj).2⟩

theorem valid (hm : 0 < m) (n : ℕ) : Rec.Point (model m) m n :=
  (correct hm n).2.2

theorem forestFinite (hm : 0 < m) (n : ℕ) : Finite (ForestClass.Sized m n) := by
  have := (correct hm n).1
  exact Finite.of_equiv _ (ForestClass.decompose m n).symm

theorem treeFinite (hm : 0 < m) (n : ℕ) : Finite (Tree.Sized m (n+1)) := by
  have := (correct hm n).2.1 m le_rfl
  exact Finite.of_equiv _ (Tree.cutRoot m n).symm

#print axioms valid
end Count


/-- Conjecture 4.2 of Kim and Park, arXiv:2612.15972v1, p. 16.
Both counts are cardinalities of quotients by independent local colour
permutations, with one choice of permutation per parent. -/
theorem conjecture42 (m : ℕ) (hm : 3 ≤ m) :
    (∀ n : ℕ, 1 ≤ n → t m n < 3 * f m (n-1)) ∧
    (∀ n : ℕ, 12 ≤ n → 2 * f m (n-1) < t m n) := by
  have e (n : ℕ) (hn : 1 ≤ n) : Rec.Desired (f m (n-1)) (t m n) (n-1) := by
    cases n with
    | zero => omega
    | succ k =>
      rw [Nat.succ_sub_one,Count.countT,Count.countF]
      exact Rec.allDegrees hm (Count.valid (by omega)) k
  exact ⟨fun n hn => (e n hn).1,fun n hn => (e n (by omega)).2 (by omega)⟩

/-- A smaller uniform threshold for the lower bound would fail. -/
theorem sharpThreshold :
    f 3 10 = 17200 ∧ t 3 11 = 34395 ∧ f 3 11 = 61403 ∧ t 3 12 = 123998 ∧
    t 3 11 + 5 = 2 * f 3 10 ∧ t 3 12 = 2 * f 3 11 + 1192 := by
  obtain ⟨a,b,c,d⟩ := Rec.sharp (Count.valid (by decide))
  rw [Count.countF,Count.countF,Count.countT 3 10,Count.countT 3 11,a,b,c,d]
  decide

#print axioms conjecture42
#print axioms sharpThreshold
end KimPark
