import KimPark42.Rational
import KimPark42.Germs
import KimPark42.Tail

noncomputable section
namespace KimPark.Table
open Growth Poly Finset

lemma lowerPart {a b : ℕ → ℕ} {N : ℕ} {x : ℝ}
    (h : ∀ k ≤ 4, b k ≤ a k) (hn : 4 ≤ N) (hx : 0 ≤ x) (i : ℕ) :
    part b 4 i x ≤ part a N i x := by
  unfold part
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (s:=Icc 1 4)
    (Icc_subset_Icc le_rfl hn) (by intros; positivity))
  exact sum_le_sum (fun k hk =>
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (h k (mem_Icc.mp hk).2)) (pow_nonneg hx _))

lemma lowerPack {a b : ℕ → ℕ} {N : ℕ} {x : ℝ}
    (h : ∀ k ≤ 4, b k ≤ a k) (hn : 7 ≤ N) (hx : 0 ≤ x) :
    pack b 4 7 x ≤ pack a N (N+1) x := by
  unfold pack
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (s:=Icc 2 7)
    (Icc_subset_Icc le_rfl (by omega)) (fun i _ _ =>
      div_nonneg (Poly.pos _ _ _ hx) (Nat.cast_nonneg _)))
  apply sum_le_sum
  intro i _
  exact div_le_div_of_nonneg_right (lowerPart h (by omega) hx i) (Nat.cast_nonneg _)

def seed (M : Rec.Model) (N : ℕ) {m : ℕ} (hm : 3 ≤ m) : Seed where
  F := M.f
  T := trees M m
  N := N
  m := m
  m3 := hm

theorem certify {M : Rec.Model} {m N : ℕ} (hm : 3 ≤ m) (hn : 40 ≤ N)
    (v : Rec.Valid M m N) (p : Prior M m N) : Certified (seed M N hm) := by
  have vu := top_ok
  have vl := bot_ok
  have a := Rec.comparison (a:=m) (by omega) (Or.inr rfl)
    (fun i hi => v i (hi.trans hn)) vu
  have b := Rec.comparison (a:=3) (by decide) (Or.inl hm)
    vl (fun i hi => v i (by omega))
  have fu (k : ℕ) (hk : k ≤ 40) := (a k hk).1
  have fl (k : ℕ) (hk : k ≤ 4) := (b k (by omega)).1
  have tu (k : ℕ) (hk : k ≤ 40) : trees M m k ≤ trees top 0 k :=
    (a (k-1) (by omega)).2 m le_rfl 0 le_rfl (Or.inr rfl)
  have tl (k : ℕ) (hk : k ≤ 4) : trees bot 3 k ≤ trees M m k :=
    (b (k-1) (by omega)).2 3 le_rfl m le_rfl (Or.inl hm)
  have fm : (∑ k ∈ Icc 1 N, mass M.f k) ≤ 1.25 := by
    refine le_trans ?_ (forestBound v p)
    rw [separate]
    exact le_add_of_nonneg_left (Nat.cast_nonneg _)
  have tm := treeBound v p
  obtain ⟨u1,u2,u3,u4⟩ := upper
  obtain ⟨l1,l2,l3,l4⟩ := lower
  constructor <;> dsimp only [seed]
  · exact (maxPack tm tu _).trans u1
  · exact (maxPack fm fu _).trans u2
  · exact (maxWt tm tu _).trans u3
  · exact (maxWt fm fu _).trans u4
  · exact l1.trans (lowerPack (N:=N) tl (by omega) (by norm_num))
  · exact l2.trans (lowerPart (N:=N) fl (by omega) (by norm_num) _)
  · exact l3.trans (lowerPart (N:=N) fl (by omega) (by norm_num) _)
  · exact l4.trans (lowerPart (N:=N) fl (by omega) (by norm_num) _)


#print axioms certify
end KimPark.Table

namespace KimPark.Rec

/-- Conjecture 4.2 at the level of the two multiset recurrences.
Here n counts all vertices except the root of the tree. -/
theorem allDegrees {M : Model} {m : ℕ} (hm : 3 ≤ m)
    (v : ∀ n, Point M m n) (n : ℕ) : Desired (M.f n) (M.h m n) n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases small : n ≤ 1023
    · exact finiteRange hm M (fun i _ => v i) n small
    cases n with
    | zero => omega
    | succ N =>
      have prior : Growth.Prior M m N := fun k hk => (ih k (by omega)).1
      have c := Table.certify hm (by omega : 40 ≤ N) (fun i _ => v i) prior
      exact c.transfer (M:=M) rfl rfl (fun i _ => v i) (show 1024 ≤ N+1 by omega)

theorem sharp {M : Model} (v : ∀ n, Point M 3 n) :
    M.f 10 = 17200 ∧ M.h 3 10 = 34395 ∧ M.f 11 = 61403 ∧ M.h 3 11 = 123998 := by
  have vb := Table.bot_ok
  have up := comparison (by decide : 3 ≠ 0) (Or.inl le_rfl) (fun i _ => v i) vb
  have lo := comparison (by decide : 3 ≠ 0) (Or.inl le_rfl) vb (fun i _ => v i)
  have e (n : ℕ) (hn : n ≤ 11) :
      M.f n = Table.bot.f n ∧ M.h 3 n = Table.bot.h 3 n :=
    ⟨le_antisymm (up n hn).1 (lo n hn).1,
      le_antisymm ((up n hn).2 3 le_rfl 3 le_rfl (Or.inl le_rfl))
        ((lo n hn).2 3 le_rfl 3 le_rfl (Or.inl le_rfl))⟩
  obtain ⟨a,b⟩ := e 10 (by decide)
  obtain ⟨d,f⟩ := e 11 le_rfl
  rw [a,b,d,f]
  exact Table.sharpTable

#print axioms allDegrees
#print axioms sharp
end KimPark.Rec
