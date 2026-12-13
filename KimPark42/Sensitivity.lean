import KimPark42.Limits

noncomputable section
namespace KimPark.Certified
open Poly Finset Complex
variable {A : Seed} (c : Certified A) {z w y : ℂ} {j : ℕ} {r s u : ℝ}
include c

lemma absG (hz : ‖z‖ ≤ 0.248) (hy : y.re ≤ 0.675) (hj : j ≤ A.m) :
    ‖A.G j z y‖ ≤ 2.75 :=
  (A.magG _ _ _).trans (c.g (norm_nonneg _) hz hy hj)

lemma lipG (hz : ‖z‖ ≤ 0.248) (hw : ‖w‖ ≤ 0.248) (hy : y.re ≤ 0.675)
    (hj : j ≤ A.m) :
    ‖A.G j z y - A.G j w y‖ ≤ 1.16 * ‖z-w‖ := by
  let h := ‖z-w‖/0.248
  have hp : 0 ≤ h := by unfold h; positivity
  let b (i : ℕ) := if i = 1 then 0 else (i:ℝ)*(line A.F A.N i*h)
  have u : (∑ i ∈ Icc 1 j, b i/i) ≤ 0.104*h := by
    have sub : Icc 1 j ⊆ Icc 1 A.m := Icc_subset_Icc (le_refl _) hj
    apply le_trans (sum_le_sum_of_subset_of_nonneg sub ?_)
    · have e : Icc 1 A.m = insert 1 (Icc 2 A.m) := by
        ext i; simp; have := A.m3; omega
      rw [e,sum_insert (by simp),show b 1 = 0 by simp [b],zero_div,zero_add]
      apply le_trans _ (mul_le_mul_of_nonneg_right c.DS hp)
      unfold wt
      rw [sum_mul]
      exact le_of_eq (sum_congr rfl fun i hi => by
        have p := (mem_Icc.mp hi).1
        have ne : (i:ℝ) ≠ 0 := by exact_mod_cast (by omega : i ≠ 0)
        unfold b
        rw [ite_eq_right (by omega : i ≠ 1),mul_div_cancel_left₀ _ ne]
        rfl)
    · intro i _ _
      have pl := line_pos A.F A.N i
      apply div_nonneg _ (Nat.cast_nonneg _)
      unfold b
      split <;> positivity
  have bd (i : ℕ) (_ : 1 ≤ i) : ‖A.W z y i - A.W w y i‖ ≤ b i := by
    unfold Seed.W b
    by_cases e : i=1
    · simp [e]
    rw [ite_eq_right e,ite_eq_right e,ite_eq_right e,add_sub_add_left_eq_sub]
    exact part_lip _ _ _ hz hw
  have a := Cycle.variation' (U:=A.V 0.248 0.675)
    (fun i _ => (A.magW z y i).trans (A.monoV (norm_nonneg _) hz hy i))
    (fun i _ => (A.magW w y i).trans (A.monoV (norm_nonneg _) hw hy i))
    bd (fun i _ => A.oneV (by norm_num) (by norm_num) i) j
  apply a.trans
  apply (mul_le_mul u (c.maxG hj) (A.nonneg_g (by norm_num) _ _) (by positivity)).trans
  unfold h
  have g := norm_nonneg (z-w)
  rw [div_eq_mul_inv]
  norm_num
  linarith

lemma lipR (hz : ‖z‖ ≤ 0.248) (hw : ‖w‖ ≤ 0.248) :
    ‖pack A.T A.N (A.N+1) z - pack A.T A.N (A.N+1) w‖ ≤ 0.375 * ‖z-w‖ := by
  apply (pack_lip _ _ _ hz hw).trans
  apply (mul_le_mul_of_nonneg_right c.DR (by positivity : 0 ≤ ‖z-w‖/0.248)).trans
  exact le_of_eq (by ring)

lemma lipProduct (hz : ‖z‖ ≤ 0.248) (hw : ‖w‖ ≤ 0.248) (hy : y.re ≤ 0.675)
    (hj : j ≤ A.m) :
    ‖z*A.G j z y-w*A.G j w y‖ ≤ 3.04*‖z-w‖ := by
  rw [show z*A.G j z y-w*A.G j w y =
       z*(A.G j z y - A.G j w y) + (z-w)*A.G j w y by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  have b := mul_le_mul hz (c.lipG hz hw hy hj) (norm_nonneg _) (by norm_num)
  have d := mul_le_mul_of_nonneg_left (c.absG hw hy hj) (norm_nonneg (z-w))
  linarith only [b,d,norm_nonneg (z-w)]

omit c in
lemma expHi (hy : y.re ≤ 0.675) : ‖Complex.exp y‖ ≤ 1.965 := by
  rw [Complex.norm_exp]
  exact (Real.exp_monotone hy).trans (Rect.expBounds (by norm_num) (le_refl _)).2


lemma lipP (hz : ‖z‖ ≤ 0.248) (hw : ‖w‖ ≤ 0.248) (hy : y.re ≤ 0.675) :
    ‖A.P z y - A.P w y‖ ≤ 3.5 * ‖z-w‖ := by
  unfold Seed.P
  rw [add_sub_add_comm]
  apply (norm_add_le _ _).trans
  linarith only [c.lipR hz hw,c.lipProduct hz hw hy (le_refl _),norm_nonneg (z-w)]

lemma lipD (hz : ‖z‖ ≤ 0.248) (hw : ‖w‖ ≤ 0.248) (hy : y.re ≤ 0.675) :
    ‖A.D z y - A.D w y‖ ≤ 6 * ‖z-w‖ := by
  unfold Seed.D
  rw [mul_left_comm z,mul_left_comm w,← mul_sub,norm_mul]
  exact (mul_le_mul (expHi hy) (c.lipProduct hz hw hy (Nat.sub_le A.m 1))
    (norm_nonneg _) (by norm_num)).trans (by linarith [norm_nonneg (z-w)])

lemma rise (hr : 0 ≤ r) (rs : r ≤ s) (b : s ≤ 0.248) (h : u ≤ 0.675) :
    A.val s u - A.val r u ≤ 3.5*(s-r) := by
  have a := c.lipP (z:=s) (w:=r) (y:=u)
    (by simpa [abs_of_nonneg (hr.trans rs)] using b)
    (by simpa [abs_of_nonneg hr] using rs.trans b) h
  rw [A.realP,A.realP, ← ofReal_sub,← ofReal_sub,norm_real,norm_real,
    Real.norm_eq_abs,Real.norm_of_nonneg (sub_nonneg.mpr rs)] at a
  exact (le_abs_self _).trans a

lemma riseD (hr : 0 ≤ r) (rs : r ≤ s) (b : s ≤ 0.248) (h : u ≤ 0.675) :
    A.slope s u - A.slope r u ≤ 6*(s-r) := by
  have a := c.lipD (z:=s) (w:=r) (y:=u)
    (by simpa [abs_of_nonneg (hr.trans rs)] using b)
    (by simpa [abs_of_nonneg hr] using rs.trans b) h
  rw [A.realD,A.realD, ← ofReal_sub,← ofReal_sub,norm_real,norm_real,
    Real.norm_eq_abs,Real.norm_of_nonneg (sub_nonneg.mpr rs)] at a
  exact (le_abs_self _).trans a

lemma angleG (hr : 0 ≤ r) (b : r ≤ 0.248) (hw : ‖w‖ = 1) (h : y.re ≤ 0.675)
    (hj : j ≤ A.m) :
    ‖A.G j (r*w) y - A.G j r y‖ ≤ 0.29*‖w-1‖ := by
  have a := c.lipG (z:=r*w) (w:=r) (by simpa [abs_of_nonneg hr,hw] using b)
    (by simpa [abs_of_nonneg hr] using b) h hj
  rw [← mul_sub_one, norm_mul,norm_real,Real.norm_of_nonneg hr] at a
  linarith only [a,mul_le_mul_of_nonneg_right b (norm_nonneg (w-1)),norm_nonneg (w-1)]

lemma angle (hr : 0 ≤ r) (b : r ≤ 0.248) (hw : ‖w‖ = 1) (h : y.re ≤ 0.675) :
    ‖A.P (r*w) y - w * A.P r y‖ ≤ 0.67*r*‖w-1‖ := by
  have q := pack_angle A.T A.N (A.N+1) hr b hw
  have q' := q.trans (mul_le_mul_of_nonneg_right c.DR (by positivity))
  have g := mul_le_mul_of_nonneg_left (c.angleG hr b hw h (le_refl _)) hr
  unfold Seed.P
  rw [mul_add w,add_sub_add_comm,mul_comm (r:ℂ) w,← mul_assoc w (r:ℂ),← mul_sub]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,hw,one_mul,norm_real,Real.norm_of_nonneg hr]
  rw [show 0.093*(r/0.248*‖w-1‖) = 0.375*r*‖w-1‖ by ring] at q'
  rw [mul_comm (r:ℂ) w] at q' g
  linarith only [q',g,mul_nonneg hr (norm_nonneg (w-1))]

lemma angleD (hr : 0 ≤ r) (b : r ≤ 0.248) (hw : ‖w‖ = 1) (h : y.re ≤ 0.675) :
    ‖A.D (r*w) y - w * A.D r y‖ ≤ 0.67*r*‖w-1‖ := by
  have g := mul_le_mul (expHi h) (c.angleG hr b hw h (Nat.sub_le A.m 1))
    (norm_nonneg _) (by norm_num)
  unfold Seed.D
  rw [mul_comm (r:ℂ) w,← mul_assoc w (r:ℂ),← mul_sub,← mul_sub,
    norm_mul,norm_mul,norm_mul,hw,one_mul,norm_real,Real.norm_of_nonneg hr]
  rw [mul_comm (r:ℂ) w] at g
  linarith only [mul_le_mul_of_nonneg_left g hr,mul_nonneg hr (norm_nonneg (w-1))]

#print axioms angle
#print axioms rise
end KimPark.Certified
