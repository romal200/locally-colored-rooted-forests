import KimPark42.Jet

noncomputable section
namespace KimPark.Growth
open Finset
open Rec (Model Valid Point)

def mass (a : ℕ → ℕ) (k : ℕ) := (a k:ℝ) * 0.1^k
def total (a : ℕ → ℕ) (N : ℕ) := ∑ k ∈ Icc 0 N, mass a k
def jump (a : ℕ → ℕ) (s d : ℕ) := if s ≤ d then mass a (d-s) else 0

variable {N m i k d : ℕ} {M : Model}

lemma pos (a : ℕ → ℕ) (k : ℕ) : 0 ≤ mass a k := by unfold mass; positivity
lemma posTotal (a : ℕ → ℕ) (N : ℕ) : 0 ≤ total a N :=
  sum_nonneg fun k _ => pos _ k
lemma posJump (a : ℕ → ℕ) (s d : ℕ) : 0 ≤ jump a s d := by
  unfold jump; split
  · exact pos _ _
  · exact le_rfl

lemma separate (a : ℕ → ℕ) (N : ℕ) :
    total a N = (a 0:ℝ) + ∑ k ∈ Icc 1 N, mass a k := by
  have e : Icc 0 N = insert 0 (Icc 1 N) := by ext k; simp; omega
  rw [total,e,sum_insert (by simp)]; simp [mass]

lemma shifted (a : ℕ → ℕ) (N : ℕ) :
    ∑ k ∈ Icc 1 (N+1), mass a (k-1) = total a N := by
  apply sum_bij (fun k _ => k-1)
  · intro k hk; simp at hk ⊢; omega
  · intro k hk l hl; simp at hk hl; omega
  · intro j hj
    exact ⟨j+1,mem_Icc.mpr ⟨by omega,by have := mem_Icc.mp hj; omega⟩,by omega⟩
  · intros; rfl

lemma sumJump (a : ℕ → ℕ) (N : ℕ) {s : ℕ} (hs : 1 ≤ s) :
    ∑ d ∈ Icc 1 (N+1), jump a s d ≤ total a N := by
  let S := (Icc 1 (N+1)).filter (fun d => s ≤ d)
  have sub : S.image (fun d => d-s) ⊆ Icc 0 N := by
    intro b hb
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hb
    have e := mem_Icc.mp (mem_filter.mp hd).1
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  have u : Set.InjOn (fun d => d-s) (S : Set ℕ) := by
    intro x hx y hy he
    have h1 := (mem_filter.mp hx).2
    have h2 := (mem_filter.mp hy).2
    dsimp at he; omega
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f:=mass a) sub (fun i _ _ => pos _ i))
  rw [sum_image u]
  unfold S
  rw [sum_filter]
  exact le_rfl

lemma geom (N : ℕ) : ∑ i ∈ Icc 1 N, (0.1:ℝ)^i ≤ 1/9 := by
  have e : Icc 1 N = Ico 1 (N+1) := by ext k; simp
  rw [e,sum_Ico_eq_sum_range,Nat.add_sub_cancel]
  simp only [pow_add,pow_one,← mul_sum]
  linarith only [geom_sum_mul (0.1:ℝ) N, show (0:ℝ) ≤ 0.1^N by positivity]

def term (M : Model) (m d i k : ℕ) :=
  (0.1:ℝ)^i * mass (M.h m) (k-1) * jump M.f (i*k) d

lemma posTerm (M : Model) (m d i k : ℕ) : 0 ≤ term M m d i k :=
  mul_nonneg (mul_nonneg (by positivity) (pos _ _)) (posJump _ _ _)


lemma single (M : Model) (m : ℕ) (hi : 1 ≤ i) (hk : 1 ≤ k) (h : k ≤ d/i) :
    ((k * M.h m (k-1) * M.f (d-i*k) : ℕ):ℝ) * 0.1^d ≤ d * term M m d i k := by
  have hd := (Nat.le_div_iff_mul_le hi).mp h
  rw [mul_comm] at hd
  have kd : k ≤ d := h.trans (Nat.div_le_self _ _)
  have e : i + (k-1) ≤ i*k := by nlinarith [Nat.sub_add_cancel hk]
  have p : (0.1:ℝ)^d ≤ 0.1^i * 0.1^(k-1) * 0.1^(d-i*k) := by
    rw [← pow_add,← pow_add]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have kd' : (k:ℝ) ≤ d := by exact_mod_cast kd
  unfold term jump mass
  rw [ite_eq_left hd]
  push_cast
  refine (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right kd'
    (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) p (by positivity) (by positivity)).trans ?_
  exact le_of_eq (by ring)

lemma step (v : Point M m d) (hd : 1 ≤ d) (h : d ≤ N+1) :
    mass M.f d ≤ ∑ i ∈ Icc 1 (N+1), ∑ k ∈ Icc 1 (N+1), term M m d i k := by
  have f := v.1
  rw [ite_eq_right (by omega : d ≠ 0),Rec.forest,Rec.conv,Jet.posSum] at f
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (s:=Icc 1 d) (Icc_subset_Icc le_rfl h) (fun i _ _ => sum_nonneg fun k _ => posTerm _ _ _ _ _))
  apply le_of_mul_le_mul_left _ (show 0 < (d:ℝ) by exact_mod_cast hd)
  rw [mass,← mul_assoc,← Nat.cast_mul,f,Nat.cast_sum,sum_mul,mul_sum]
  refine sum_le_sum ?_
  intro i hi
  rw [Jet.posSum,Nat.cast_sum,sum_mul,mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (s:=Icc 1 (d/i)) (Icc_subset_Icc le_rfl ((Nat.div_le_self _ _).trans h))
    (fun k _ _ => mul_nonneg (Nat.cast_nonneg _) (posTerm _ _ _ _ _)))
  exact sum_le_sum fun k hk => single _ _ (mem_Icc.mp hi).1 (mem_Icc.mp hk).1 (mem_Icc.mp hk).2


lemma boundStep (v : Valid M m (N+1)) :
    total M.f (N+1) ≤ 1 + 1/9 * total (M.h m) N * total M.f N := by
  have f : M.f 0 = 1 := by simpa using (v 0 (by omega)).1
  rw [separate,f,Nat.cast_one]
  apply add_le_add le_rfl
  apply (sum_le_sum fun d hd => step (v d (mem_Icc.mp hd).2)
    (mem_Icc.mp hd).1 (mem_Icc.mp hd).2).trans
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (geom (N+1)) (posTotal _ _)) (posTotal _ _))
  rw [sum_comm,sum_mul,sum_mul]
  apply sum_le_sum
  intro i hi
  rw [sum_comm,← shifted (M.h m),mul_sum,sum_mul]
  apply sum_le_sum
  intro k hk
  unfold term
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (sumJump _ _ (Nat.mul_pos (mem_Icc.mp hi).1
    (mem_Icc.mp hk).1)) (mul_nonneg (by positivity) (pos _ _))

def Prior (M : Model) (m N : ℕ) := ∀ k ≤ N, M.h m k < 3 * M.f k

lemma hBound (v : Valid M m N) (p : Prior M m N) :
    total (M.h m) N ≤ 3 * total M.f N - 2 := by
  obtain ⟨f,h⟩ := v 0 (by omega)
  simp only [ite_true] at f h
  have z : (∑ i ∈ Icc 1 N, mass (M.h m) i) ≤ 3 * ∑ i ∈ Icc 1 N, mass M.f i := by
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    unfold mass
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact_mod_cast (p i (mem_Icc.mp hi).2).le
  rw [separate,separate,f,h _ le_rfl,Nat.cast_one]
  linarith only [z]

theorem forestBound (v : Valid M m N) (p : Prior M m N) : total M.f N ≤ 1.25 := by
  induction N with
  | zero =>
    have f : M.f 0 = 1 := by simpa using (v 0 le_rfl).1
    norm_num [separate,f]
  | succ N ih =>
    have v' : Valid M m N := fun i hi => v i (by omega)
    have p' : Prior M m N := fun i hi => p i (by omega)
    have b := ih v' p'
    have a : total (M.h m) N ≤ 1.75 := by linarith only [hBound v' p', b]
    apply (boundStep v).trans
    exact (add_le_add le_rfl (mul_le_mul (mul_le_mul_of_nonneg_left a
      (show (0:ℝ) ≤ 1/9 by norm_num)) b (posTotal _ _) (by norm_num))).trans (by norm_num)

def trees (M : Model) (m k : ℕ) := M.h m (k-1)

lemma treeBound (v : Valid M m N) (p : Prior M m N) :
    (∑ k ∈ Icc 1 N, mass (trees M m) k) ≤ 1.25 := by
  have a : total (M.h m) N ≤ 1.75 := by linarith only [hBound v p,forestBound v p]
  refine le_trans ?_ (show 0.1 * total (M.h m) N ≤ 1.25 by linarith only [a])
  rw [← shifted,mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (s:=Icc 1 N)
    (Icc_subset_Icc le_rfl (Nat.le_succ N)) (fun i _ _ => mul_nonneg (by norm_num) (pos _ _)))
  apply sum_le_sum
  intro i hi
  have e := (mem_Icc.mp hi).1
  unfold mass trees
  rw [← mul_assoc,mul_comm (0.1:ℝ),mul_assoc,← pow_succ',Nat.sub_add_cancel e]

#print axioms forestBound
#print axioms treeBound
end KimPark.Growth
