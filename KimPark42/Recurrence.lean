import Std

/- Division-free specification for the two logarithmic derivative recurrences.
   Positive m is the colour cap. The special cap 0 represents unlimited colours
   in the comparison theorem. Its only auxiliary row is indexed by 0. -/
namespace KimPark.Rec

structure Model where
  f : Nat → Nat
  h : Nat → Nat → Nat

def sumPos (g : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => sumPos g n + g (n+1)

def conv (n width : Nat) (a : Nat → Nat) (b : Nat → Nat → Nat) : Nat :=
  sumPos (fun i => sumPos (fun k => k * a k * b i (n-i*k)) (n/i)) width

def width (m j n : Nat) := if m = 0 then n else min j n

def forest (A : Model) (m n : Nat) :=
  conv n n (fun k => A.h m (k-1)) (fun _ => A.f)

def groups (A : Model) (m j n : Nat) :=
  conv n (width m j n) A.f (fun i => A.h (j-i))

def Point (A : Model) (m n : Nat) : Prop :=
  (if n = 0 then A.f 0 = 1 else n * A.f n = forest A m n) ∧
  ∀ j ≤ m, if n = 0 then A.h j 0 = 1 else n * A.h j n = groups A m j n

def Valid (A : Model) (m N : Nat) : Prop := ∀ n ≤ N, Point A m n

theorem sum_mono {g h : Nat → Nat} {u v : Nat} (le : u ≤ v)
    (step : ∀ i, 0 < i → i ≤ u → g i ≤ h i) :
    sumPos g u ≤ sumPos h v := by
  have main : sumPos g u ≤ sumPos h u := by
    clear le
    induction u with
    | zero => exact Nat.le_refl _
    | succ n ih =>
      exact Nat.add_le_add (ih (fun i hi hi' => step i hi (by omega)))
        (step _ (by omega) (by omega))
  exact Nat.le_trans main (by
    clear main step
    induction le with
    | refl => exact Nat.le_refl _
    | step _ ih => exact Nat.le_trans ih (Nat.le_add_right _ _))

theorem conv_mono {n u v : Nat} {a c : Nat → Nat} {b d : Nat → Nat → Nat}
    (w : u ≤ v) (ha : ∀ k, 0 < k → k ≤ n → a k ≤ c k)
    (hb : ∀ i, 0 < i → i ≤ u → ∀ t, t < n → b i t ≤ d i t) :
    conv n u a b ≤ conv n v c d := by
  apply sum_mono w
  intro i hi hu
  apply sum_mono (Nat.le_refl _)
  intro k hk hk'
  have small := Nat.le_trans hk' (Nat.div_le_self n i)
  have pos := Nat.mul_pos hi hk
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (ha k hk small))
    (hb i hi hu _ (by omega))

def Below (A B : Model) (a b n : Nat) :=
  A.f n ≤ B.f n ∧
  ∀ j ≤ a, ∀ l ≤ b, (j ≤ l ∨ b = 0) → A.h j n ≤ B.h l n

/-- Includes uniqueness at a fixed finite cap, monotonicity in the cap and
    the bound by the unlimited endpoint. -/
theorem comparison {A B : Model} {a b N : Nat}
    (ca : a ≠ 0) (cap : a ≤ b ∨ b = 0)
    (va : Valid A a N) (vb : Valid B b N) :
    ∀ n ≤ N, Below A B a b n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    obtain ⟨af,ah⟩ := va n hn
    obtain ⟨bf,bh⟩ := vb n hn
    by_cases zero : n = 0
    · subst n
      simp only [ite_true] at af ah bf bh
      exact ⟨by omega, fun j hj l hl _ => by simp [ah j hj, bh l hl]⟩
    simp only [ite_eq_right zero] at af ah bf bh
    have hf : A.f n ≤ B.f n := by
      apply Nat.le_of_mul_le_mul_left _ (show 0 < n by omega)
      rw [af,bf]
      apply conv_mono (Nat.le_refl _)
      · exact fun k hk h => (ih (k-1) (by omega) (by omega)).2 a
          (Nat.le_refl _) b (Nat.le_refl _) cap
      · exact fun _ _ _ t ht => (ih t ht (by omega)).1
    refine ⟨hf, ?_⟩
    intro j hj l hl rel
    apply Nat.le_of_mul_le_mul_left _ (show 0 < n by omega)
    rw [ah j hj, bh l hl]
    apply conv_mono
    · unfold width
      split <;> split <;> omega
    · intro k _ hk
      by_cases e : k = n
      · exact e ▸ hf
      · exact (ih k (by omega) (by omega)).1
    · intro i _ _ t ht
      exact (ih t ht (by omega)).2 (j-i) (by omega) (l-i) (by omega) (by omega)

def Desired (f h n : Nat) : Prop := h < 3*f ∧ (11 ≤ n → 2*f < h)

#print axioms comparison
end KimPark.Rec
