import KimPark42.Growth

noncomputable section
namespace KimPark.Growth
open Finset

variable {i k N J : ℕ}

/-- The exponential factor lost by taking a logarithmic derivative. -/
lemma roll {b : ℕ} (hb : 2 ≤ b) (hk : b ≤ k) :
    (k:ℝ) * 0.625^k ≤ (b:ℝ) * 0.625^b := by
  induction hk with
  | refl => exact le_rfl
  | @step k hk ih =>
    refine le_trans ?_ ih
    rw [pow_succ,Nat.cast_succ,← mul_assoc,mul_right_comm]
    have v : (2:ℝ) ≤ k := by exact_mod_cast hb.trans hk
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

lemma unit (hk : 1 ≤ k) :
    (k:ℝ) * 0.625^k ≤ 1 := by
  rcases hk.eq_or_lt with h|h
  · subst k; norm_num
  · exact (roll (b:=2) le_rfl h).trans (by norm_num)

lemma decay (hk : 1 ≤ k) (e : ¬(i ≤ 24 ∧ k ≤ 40)) :
    ((k:ℝ) * 0.625^k) * 0.5^(i-2) ≤ 0.000001 := by
  by_cases h : k ≤ 40
  · have q : 23 ≤ i-2 := by omega
    exact (mul_le_mul (unit hk) (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 0.5)
      (by norm_num) q) (by positivity) (by norm_num)).trans (by norm_num)
  · have q : 41 ≤ k := by omega
    exact (mul_le_mul (roll (by norm_num) q)
      (pow_le_one₀ (by norm_num : (0:ℝ) ≤ 0.5) (by norm_num) (n:=i-2))
      (by positivity) (by positivity)).trans (by norm_num)

lemma sr (hi : 2 ≤ i) (hk : 1 ≤ k) :
    (0.248:ℝ)^(i*k) ≤ (0.1*0.625)^k * (0.5*0.5)^(i-2) := by
  have e : 2*k + (i-2) ≤ i*k := by nlinarith [Nat.sub_add_cancel hi]
  refine (pow_le_pow_left₀ (by norm_num) (by norm_num : (0.248:ℝ) ≤ 0.25) _).trans
    ((pow_le_pow_of_le_one (by norm_num) (by norm_num) e).trans ?_)
  rw [pow_add,pow_mul]
  norm_num

lemma tailTerm (a : ℕ → ℕ) {w : ℝ} (hi : 2 ≤ i) (hk : 1 ≤ k)
    (hw : w ≤ k) (e : ¬(i ≤ 24 ∧ k ≤ 40)) :
    w * a k * 0.248^(i*k) ≤ mass a k * (0.000001 * 0.5^(i-2)) := by
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hw (Nat.cast_nonneg _)) (by positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_left (sr hi hk) (by positivity)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (decay hk e) (by positivity)) (pos a k))
  rw [mul_pow,mul_pow,mass]
  exact le_of_eq (by ring)

lemma geomHalf (J : ℕ) : ∑ i ∈ Icc 2 J, (0.5:ℝ)^(i-2) ≤ 2 := by
  have e : Icc 2 J = Ico 2 (J+1) := by ext k; simp
  rw [e,sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel_left]
  linarith only [geom_sum_mul (0.5:ℝ) (J+1-2),show (0:ℝ) ≤ 0.5^(J+1-2) by positivity]


lemma trim (p q u : ℕ) (g : ℕ → ℝ) (hg : ∀ k, 0 ≤ g k) :
    (∑ k ∈ Icc p u, if k ≤ q then g k else 0) ≤ ∑ k ∈ Icc p q, g k := by
  rw [← sum_filter]
  apply sum_le_sum_of_subset_of_nonneg
  · intro k hk
    have h := mem_filter.mp hk
    exact mem_Icc.mpr ⟨(mem_Icc.mp h.1).1,h.2⟩
  · exact fun k _ _ => hg k

def box (a : ℕ → ℕ) (N J : ℕ) (w : ℕ → ℕ → ℝ) :=
  ∑ i ∈ Icc 2 J, ∑ k ∈ Icc 1 N, w i k * a k * 0.248^(i*k)

lemma maxBox {a b : ℕ → ℕ} {w : ℕ → ℕ → ℝ}
    (hm : (∑ k ∈ Icc 1 N, mass a k) ≤ 1.25)
    (hc : ∀ k ≤ 40, a k ≤ b k) (hw : ∀ i k, 0 ≤ w i k)
    (hu : ∀ i k, 2 ≤ i → 1 ≤ k → w i k ≤ k) (J : ℕ) :
    box a N J w ≤ box b 40 24 w + 0.0000025 := by
  let g (i k : ℕ) := w i k * b k * 0.248^(i*k)
  have pg (i k : ℕ) : 0 ≤ g i k := by unfold g; have := hw i k; positivity
  have h (i : ℕ) (hi : i ∈ Icc 2 J) :
      (∑ k ∈ Icc 1 N, w i k * a k * 0.248^(i*k)) ≤
      (if i ≤ 24 then (∑ k ∈ Icc 1 40, g i k) else 0) +
      1.25 * (0.000001 * 0.5^(i-2)) := by
    have point (k : ℕ) (hk : k ∈ Icc 1 N) :
        w i k * a k * 0.248^(i*k) ≤
        (if i ≤ 24 then (if k ≤ 40 then g i k else 0) else 0) +
        mass a k * (0.000001 * 0.5^(i-2)) := by
      by_cases e : i ≤ 24 ∧ k ≤ 40
      · rw [ite_eq_left e.1,ite_eq_left e.2]
        refine le_add_of_le_of_nonneg ?_ (mul_nonneg (pos a k) (by positivity))
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hc k e.2)) (hw i k)) (by positivity)
      · have ii := (mem_Icc.mp hi).1
        have kk := (mem_Icc.mp hk).1
        refine le_add_of_nonneg_of_le ?_ (tailTerm a ii kk (hu i k ii kk) e)
        split
        · split
          · exact pg i k
          · exact le_rfl
        · exact le_rfl
    apply (sum_le_sum point).trans
    rw [sum_add_distrib,← sum_mul]
    apply add_le_add _ (mul_le_mul_of_nonneg_right hm (by positivity))
    split
    · exact trim 1 40 N (g i) (pg i)
    · simp
  refine (sum_le_sum h).trans ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  apply add_le_add (trim 2 24 J (fun i => ∑ k ∈ Icc 1 40, g i k)
    (fun i => sum_nonneg fun k _ => pg i k))
  linarith only [geomHalf J]

lemma maxWt {a b : ℕ → ℕ} (hm : (∑ k ∈ Icc 1 N, mass a k) ≤ 1.25)
    (hc : ∀ k ≤ 40, a k ≤ b k) (J : ℕ) :
    Poly.wt a N J (0.248:ℝ) ≤ Poly.wt b 40 24 (0.248:ℝ) + 0.0000025 :=
  maxBox (w:=fun _ k => k) hm hc (by intros; positivity) (by intros; exact le_rfl) J

lemma packBox (a : ℕ → ℕ) (N J : ℕ) :
    Poly.pack a N J (0.248:ℝ) = box a N J (fun i _ => 1/i) := by
  unfold Poly.pack Poly.part box
  apply sum_congr rfl
  intro i _
  rw [sum_div]
  apply sum_congr rfl
  intros; ring

lemma maxPack {a b : ℕ → ℕ} (hm : (∑ k ∈ Icc 1 N, mass a k) ≤ 1.25)
    (hc : ∀ k ≤ 40, a k ≤ b k) (J : ℕ) :
    Poly.pack a N J (0.248:ℝ) ≤ Poly.pack b 40 24 (0.248:ℝ) + 0.0000025 := by
  rw [packBox,packBox]
  apply maxBox hm hc (by intros; positivity)
  intro i k hi hk
  have h : (1:ℝ) ≤ i := by exact_mod_cast (show 1 ≤ i by omega)
  have v : (1:ℝ) ≤ k := by exact_mod_cast hk
  have q := one_le_mul_of_one_le_of_one_le v h
  exact (div_le_iff₀ (by linarith : (0:ℝ) < i)).mpr q

#print axioms maxPack
#print axioms maxWt
end KimPark.Growth
