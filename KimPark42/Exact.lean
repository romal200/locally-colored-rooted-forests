import KimPark42.PackedDigits
import KimPark42.Poly

noncomputable section
namespace KimPark.Exact
open Fast Poly Finset

/- Natural-number numerators with a single common denominator.
For the divided sums the extra factor J! clears every i in [2,J]. -/
def pw (p q E e : ℕ) := p^e * q^(E-e)
def num (a : ℕ → ℕ) (N i p q E : ℕ) :=
  sPos (fun k => a k * pw p q E (i*k)) N
def fromTwo (f : ℕ → ℕ) (J : ℕ) := sPos (fun i => if 2 ≤ i then f i else 0) J
def ordNum (a : ℕ → ℕ) (N J p q : ℕ) :=
  fromTwo (fun i => (J.factorial / i) * num a N i p q (J*N)) J
def wtNum (a : ℕ → ℕ) (N J p q : ℕ) :=
  fromTwo (fun i => num (fun k => k*a k) N i p q (J*N)) J

lemma fromTwo_eq (f : ℕ → ℕ) (J : ℕ) :
    fromTwo f J = ∑ i ∈ Icc 2 J, f i := by
  have h : Icc 2 J = (Icc 1 J).filter (fun i => 2 ≤ i) := by ext; simp; omega
  rw [h,sum_filter,fromTwo,sPos_eq]

lemma pw_eq {p q E e : ℕ} (hq : 0 < q) (he : e ≤ E) :
    (pw p q E e:ℝ) = ((p:ℝ)/q)^e * q^E := by
  have z : (q:ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  rw [pw,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,div_pow,
    show (q:ℝ)^E = (q:ℝ)^e * q^(E-e) by rw [← pow_add,Nat.add_sub_of_le he],
    ← mul_assoc,div_mul_cancel₀ _ (pow_ne_zero _ z)]

lemma num_eq (a : ℕ → ℕ) {N i p q E : ℕ} (hq : 0 < q) (h : i*N ≤ E) :
    (num a N i p q E : ℝ) = part a N i ((p:ℝ)/q) * (q:ℝ)^E := by
  rw [num,sPos_eq,Nat.cast_sum,part,sum_mul]
  apply sum_congr rfl
  intro k hk
  rw [Nat.cast_mul,pw_eq hq ((Nat.mul_le_mul_left i (mem_Icc.mp hk).2).trans h),mul_assoc]

lemma ord_eq (a : ℕ → ℕ) {N J p q : ℕ} (hq : 0 < q) :
    (ordNum a N J p q : ℝ) =
      pack a N J ((p:ℝ)/q) * ((J.factorial:ℝ)*q^(J*N)) := by
  rw [ordNum,fromTwo_eq,Nat.cast_sum,pack,sum_mul]
  apply sum_congr rfl
  intro i hi
  have h := mem_Icc.mp hi
  have ip : 0 < i := by omega
  rw [Nat.cast_mul,Nat.cast_div (Nat.dvd_factorial ip h.2)
    (show (i:ℝ) ≠ 0 by exact_mod_cast ip.ne'),
    num_eq _ hq (Nat.mul_le_mul_right _ h.2)]
  ring

lemma wt_eq (a : ℕ → ℕ) {N J p q : ℕ} (hq : 0 < q) :
    (wtNum a N J p q : ℝ) = wt a N J ((p:ℝ)/q) * q^(J*N) := by
  rw [wtNum,fromTwo_eq,Nat.cast_sum,wt,sum_mul]
  apply sum_congr rfl
  intro i hi
  rw [num_eq _ hq (Nat.mul_le_mul_right _ (mem_Icc.mp hi).2)]
  simp only [part,Nat.cast_mul]


lemma upper {a b c d : ℕ} {v : ℝ} (hb : 0 < b) (hd : 0 < d)
    (eq : (a:ℝ) = v*b) (h : a*d ≤ c*b) : v ≤ (c:ℝ)/d := by
  have bd : 0 < (b:ℝ) := by positivity
  have q := Nat.cast_le (α:=ℝ) |>.mpr h
  rw [Nat.cast_mul,Nat.cast_mul,eq,mul_right_comm] at q
  exact (le_div_iff₀ (by positivity)).mpr (le_of_mul_le_mul_right q bd)

lemma lower {a b c d : ℕ} {v : ℝ} (hb : 0 < b) (hd : 0 < d)
    (eq : (a:ℝ) = v*b) (h : c*b ≤ a*d) : (c:ℝ)/d ≤ v := by
  have bd : 0 < (b:ℝ) := by positivity
  have q := Nat.cast_le (α:=ℝ) |>.mpr h
  rw [Nat.cast_mul,Nat.cast_mul,eq,mul_right_comm v] at q
  exact (div_le_iff₀ (by positivity)).mpr (le_of_mul_le_mul_right q bd)

lemma pack_up (a : ℕ → ℕ) (c : ℕ)
    (h : ordNum a 40 24 31 125 * 10000000 ≤ c * ((24:ℕ).factorial * 125^(24*40))) :
    pack a 40 24 (0.248:ℝ) ≤ (c:ℝ)/10000000 := by
  have h' := ord_eq a (N:=40) (J:=24) (p:=31) (q:=125) (by decide)
  rw [← Nat.cast_pow,← Nat.cast_mul] at h'
  have e := upper (by have := Nat.factorial_pos 24; positivity) (by decide) h' h
  rw [show (↑(31:ℕ):ℝ) / ↑(125:ℕ) = 0.248 by norm_num] at e
  exact e

lemma wt_up (a : ℕ → ℕ) (c : ℕ)
    (h : wtNum a 40 24 31 125 * 10000000 ≤ c * (125^(24*40))) :
    wt a 40 24 (0.248:ℝ) ≤ (c:ℝ)/10000000 := by
  have h' := wt_eq a (N:=40) (J:=24) (p:=31) (q:=125) (by decide)
  rw [← Nat.cast_pow] at h'
  have e := upper (by positivity) (by decide) h' h
  rw [show (↑(31:ℕ):ℝ) / ↑(125:ℕ) = 0.248 by norm_num] at e
  exact e

lemma pack_lo (a : ℕ → ℕ)
    (h : 375 * ((7:ℕ).factorial * 1000^(7*4)) ≤ ordNum a 4 7 243 1000 * 10000) :
    0.0375 ≤ pack a 4 7 (0.243:ℝ) := by
  have h' := ord_eq a (N:=4) (J:=7) (p:=243) (q:=1000) (by decide)
  rw [← Nat.cast_pow,← Nat.cast_mul] at h'
  have e := lower (by decide) (by decide) h' h
  norm_num at e ⊢
  exact e

lemma part_lo (a : ℕ → ℕ) (i p c : ℕ)
    (h : c*1000^(i*4) ≤ num a 4 i p 1000 (i*4) * 10000) :
    (c:ℝ)/10000 ≤ part a 4 i ((p:ℝ)/1000) := by
  have h' := num_eq a (N:=4) (i:=i) (p:=p) (q:=1000) (by decide) le_rfl
  rw [← Nat.cast_pow] at h'
  exact lower (by positivity) (by decide) h' h

#print axioms pack_up
#print axioms wt_up
end KimPark.Exact
