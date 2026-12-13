import KimPark42.Seed

noncomputable section
namespace KimPark.Jet
open Finset Filter Topology

def coeff (f : ℂ → ℂ) (n : ℕ) := iteratedDeriv n f 0 / (n.factorial : ℂ)
def euler (f : ℂ → ℂ) (z : ℂ) := z * deriv f z

variable {f g : ℂ → ℂ} {n t i k : ℕ}

lemma fact (n : ℕ) : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero

@[simp] lemma zero (f : ℂ → ℂ) : coeff f 0 = f 0 := by simp [coeff]

lemma recover (f : ℂ → ℂ) (n : ℕ) :
    iteratedDeriv n f 0 = (n.factorial : ℂ)*coeff f n := by
  unfold coeff; rw [mul_div_cancel₀ _ (fact n)]

lemma congr (h : f =ᶠ[𝓝 0] g) (n : ℕ) : coeff f n = coeff g n := by
  unfold coeff; rw [h.iteratedDeriv_eq]

lemma sum {ι : Type*} {s : Finset ι} {p : ι → ℂ → ℂ}
    (h : ∀ i ∈ s, AnalyticAt ℂ (p i) 0) (n : ℕ) :
    coeff (fun z => ∑ i ∈ s, p i z) n = ∑ i ∈ s, coeff (p i) n := by
  simp only [coeff,iteratedDeriv_fun_sum (f:=p) (fun i hi => (h i hi).contDiffAt),sum_div]

lemma prod (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) (n : ℕ) :
    coeff (fun z => f z*g z) n =
      ∑ t ∈ range (n+1), coeff f t * coeff g (n-t) := by
  unfold coeff
  rw [iteratedDeriv_fun_mul hf.contDiffAt hg.contDiffAt,sum_div]
  refine sum_congr rfl ?_
  intro t ht
  have he : (n.choose t:ℂ) * t.factorial * (n-t).factorial = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial
      (show t ≤ n by simpa using mem_range.mp ht)
  have h1 := fact t
  have h2 := fact (n-t)
  have h3 := fact n
  field_simp
  linear_combination iteratedDeriv t f 0 * iteratedDeriv (n-t) g 0 * he

lemma shift (hf : AnalyticAt ℂ f 0) (hn : 0 < n) :
    coeff (fun z => z*f z) n = coeff f (n-1) := by
  change coeff (fun z => id z * f z) n = _
  rw [prod (f:=id) analyticAt_id hf]
  rw [sum_eq_single_of_mem 1 (mem_range.mpr (by omega))]
  · simp [coeff,iteratedDeriv_id]
  · intro t _ ht
    simp [coeff,iteratedDeriv_id,ht]

lemma eulerCoeff (hf : AnalyticAt ℂ f 0) (n : ℕ) : coeff (euler f) n = n*coeff f n := by
  cases n with
  | zero => simp [euler]
  | succ k =>
    unfold euler
    rw [shift hf.deriv (Nat.succ_pos k),Nat.succ_sub_one,coeff,coeff,
      iteratedDeriv_succ',Nat.factorial_succ]
    push_cast
    have h := fact k
    field_simp

lemma div (f : ℂ → ℂ) (c : ℂ) (n : ℕ) :
    coeff (fun z => f z / c) n = coeff f n / c := by
  unfold coeff; rw [iteratedDeriv_div_const]; ring

lemma monomial (c : ℂ) (k n : ℕ) :
    coeff (fun z => c*z^k) n = if n = k then c else 0 := by
  unfold coeff
  rw [iteratedDeriv_const_mul_field,iteratedDeriv_pow]
  rcases lt_trichotomy n k with h|h|h
  · simp [h.ne,zero_pow (show k-n ≠ 0 by omega)]
  · subst k
    simp [Nat.descFactorial_self,mul_div_cancel_right₀ _ (fact n)]
  · simp [h.ne',Nat.descFactorial_eq_zero_iff_lt.mpr h]


/-- Only positive coefficients up to the target degree matter after the
Euler derivative. The constant coefficient is unrestricted. -/
def Matches (f : ℂ → ℂ) (a : ℕ → ℕ) (i n : ℕ) : Prop :=
  (∀ k, 0 < k → i*k ≤ n → coeff f (i*k) = a k) ∧
  ∀ t, 0 < t → t ≤ n → ¬i ∣ t → coeff f t = 0

lemma matchesOne {a : ℕ → ℕ} (h : ∀ k, 0 < k → k ≤ n → coeff f k = a k) :
    Matches f a 1 n := by
  constructor
  · simpa only [one_mul] using h
  · exact fun t _ _ ht => False.elim (ht (one_dvd t))

lemma partAnalytic (a : ℕ → ℕ) (N i : ℕ) (z : ℂ) : AnalyticAt ℂ (Poly.part a N i) z := by
  apply Finset.analyticAt_fun_sum
  intro k _
  exact analyticAt_const.mul (analyticAt_id.pow _)

lemma partMatches {N : ℕ} (a : ℕ → ℕ) (hi : 0 < i) (hn : n/i ≤ N) :
    Matches (Poly.part a N i) a i n := by
  have e (t : ℕ) : coeff (Poly.part a N i) t =
      ∑ k ∈ Icc 1 N, if t = i*k then (a k:ℂ) else 0 := by
    unfold Poly.part
    rw [sum (p:=fun k z => (a k:ℂ) * z^(i*k))
      (fun _ _ => analyticAt_const.mul (analyticAt_id.pow _))]
    simp only [monomial]
  constructor
  · intro k hk hk'
    have u : k ≤ n/i := (Nat.le_div_iff_mul_le hi).mpr (by rwa [Nat.mul_comm])
    rw [e,sum_eq_single_of_mem k (mem_Icc.mpr ⟨hk,u.trans hn⟩),ite_eq_left_iff]
    · simp
    · intro b _ hb; exact ite_eq_right (fun he => hb (Nat.mul_left_cancel hi he.symm))
  · intro t _ _ h
    rw [e]
    exact sum_eq_zero (fun k _ => ite_eq_right (fun he => h ⟨k,he⟩))

lemma addConstMatches {a : ℕ → ℕ} (c : ℂ) (hi : 0 < i)
    (hf : AnalyticAt ℂ f 0) (ma : Matches f a i n) :
    Matches (fun z => c + f z) a i n := by
  have e (t : ℕ) (ht : 0 < t) : coeff (fun z => c + f z) t = coeff f t := by
    unfold coeff
    rw [iteratedDeriv_fun_add contDiffAt_const hf.contDiffAt,iteratedDeriv_const,ite_eq_right ht.ne',zero_add]
  exact ⟨fun k hk h => (e _ (Nat.mul_pos hi hk)).trans (ma.1 k hk h),
    fun t ht h h' => (e t ht).trans (ma.2 t ht h h')⟩

lemma posSum (g : ℕ → ℕ) (m : ℕ) : Rec.sumPos g m = ∑ i ∈ Icc 1 m, g i := by
  induction m with
  | zero => simp [Rec.sumPos]
  | succ m ih =>
    have e : Icc 1 (m+1) = insert (m+1) (Icc 1 m) := by ext k; simp; omega
    rw [e,sum_insert (by simp),Rec.sumPos,ih,add_comm]


lemma eulerAnalytic (hf : AnalyticAt ℂ f 0) : AnalyticAt ℂ (euler f) 0 :=
  analyticAt_id.mul hf.deriv

lemma line {a b : ℕ → ℕ} (hi : 0 < i) (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (ma : Matches f a i n) (mb : ∀ t, t < n → coeff g t = b t) :
    coeff (fun z => euler f z / (i:ℂ) * g z) n =
      ↑(Rec.sumPos (fun k => k * a k * b (n-i*k)) (n/i)) := by
  rw [prod (eulerAnalytic hf).div_const hg,posSum]
  push_cast
  let s := (range (n+1)).filter (fun t => 0 < t ∧ i ∣ t)
  have hsub : s ⊆ range (n+1) := filter_subset _ _
  rw [← sum_subset hsub (by
    intro t ht ht'
    rw [div,eulerCoeff hf]
    by_cases z : t = 0
    · simp [z]
    have q : ¬i ∣ t := fun w => ht' (mem_filter.mpr ⟨ht,by omega,w⟩)
    rw [ma.2 t (by omega) (by simpa using mem_range.mp ht) q]
    simp)]
  symm
  apply sum_bij (fun k _ => i*k)
  · intro k hk
    obtain ⟨hk1,hk2⟩ := mem_Icc.mp hk
    have h := (Nat.le_div_iff_mul_le hi).mp hk2
    rw [mul_comm] at h
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), Nat.mul_pos hi hk1, dvd_mul_right _ _⟩
  · intro k _ l _ he; exact Nat.mul_left_cancel hi he
  · intro t ht
    obtain ⟨ht',htp,k,rfl⟩ := mem_filter.mp ht
    have hk := mem_range.mp ht'
    have pos : 0 < k := Nat.pos_of_mul_pos_left htp
    exact ⟨k,mem_Icc.mpr ⟨pos,(Nat.le_div_iff_mul_le hi).mpr (by
      rw [mul_comm]; omega)⟩,rfl⟩
  · intro k hk
    obtain ⟨hk1,hk2⟩ := mem_Icc.mp hk
    have h := (Nat.le_div_iff_mul_le hi).mp hk2
    rw [mul_comm] at h
    have e := Nat.mul_pos hi hk1
    rw [div,eulerCoeff hf,ma.1 k hk1 h,mb _ (by omega)]
    have h0 : (i:ℂ) ≠ 0 := by exact_mod_cast hi.ne'
    push_cast; field_simp


/-- Coefficient equation for a sum of logarithmic derivatives. The second
index of the counting recurrence is allowed to exceed the target degree. -/
theorem convolution {J : ℕ} {a : ℕ → ℕ} {b : ℕ → ℕ → ℕ} {P H : ℕ → ℂ → ℂ}
    (hf : AnalyticAt ℂ f 0)
    (eq : euler f =ᶠ[𝓝 0] fun z =>
      ∑ i ∈ Icc 1 J, euler (P i) z / (i:ℂ) * H i z)
    (hp : ∀ i, 1 ≤ i → i ≤ J → AnalyticAt ℂ (P i) 0)
    (hh : ∀ i, 1 ≤ i → i ≤ J → AnalyticAt ℂ (H i) 0)
    (ma : ∀ i, 1 ≤ i → i ≤ J → Matches (P i) a i n)
    (mb : ∀ i, 1 ≤ i → i ≤ J → ∀ t, t < n → coeff (H i) t = b i t) :
    n * coeff f n = (Rec.conv n (min J n) a b : ℂ) := by
  have hag (i : ℕ) (h : i ∈ Icc 1 J) :
      AnalyticAt ℂ (fun z => euler (P i) z / (i:ℂ) * H i z) 0 := by
    obtain ⟨h1,h2⟩ := mem_Icc.mp h
    exact (eulerAnalytic (hp i h1 h2)).div_const.mul (hh i h1 h2)
  rw [← eulerCoeff hf,congr eq,sum hag,Rec.conv,posSum,Nat.cast_sum]
  have s : Icc 1 (min J n) ⊆ Icc 1 J := Icc_subset_Icc le_rfl (min_le_left _ _)
  rw [sum_subset s (by
    intro i hi h
    have m := mem_Icc.mp hi
    have z : n < i := by simp at h; omega
    simp [Nat.div_eq_of_lt z,Rec.sumPos])]
  apply sum_congr rfl
  intro i h
  obtain ⟨h1,h2⟩ := mem_Icc.mp h
  exact line h1 (hp i h1 h2) (hh i h1 h2) (ma i h1 h2) (mb i h1 h2)

#print axioms convolution
end KimPark.Jet
