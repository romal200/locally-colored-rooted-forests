import KimPark42.Limits

noncomputable section
namespace KimPark
open Complex Set

/-- Second order remainder on a half-plane. Compare along the straight segment,
including its endpoints, with the real quadratic barrier. -/
lemma remainder2 {f d q : ℂ → ℂ} {a b : ℂ} {M L : ℝ}
    (df : ∀ y, HasDerivAt f (d y) y) (dd : ∀ y, HasDerivAt d (q y) y)
    (bound : ∀ y : ℂ, y.re ≤ L → ‖q y‖ ≤ M) (ha : a.re ≤ L) (hb : b.re ≤ L) :
    ‖f b - (f a + d a * (b-a))‖ ≤ M/2 * ‖b-a‖^2 := by
  let w := b-a
  let h (t : ℂ) := a + t*w
  let g (t : ℂ) := f (h t) - (f a + d a * (t*w))
  let dg (t : ℂ) := (d (h t)-d a) * w
  have hd (t : ℂ) : HasDerivAt h w t := by
    simpa only [h,one_mul] using (((hasDerivAt_id' t).mul_const w).const_add a)
  have hg (t : ℝ) : HasDerivAt (fun s : ℝ => g s) (dg t) t := by
    apply HasDerivAt.comp_ofReal
    have eq := ((df (h t)).comp (t:ℂ) (hd t)).sub
      ((((hasDerivAt_id' (t:ℂ)).mul_const w).const_mul (d a)).const_add (f a))
    unfold dg
    rw [sub_mul]
    simp only [one_mul] at eq
    exact eq
  have hp (t : ℝ) : HasDerivAt (fun s : ℝ => M/2 * ‖w‖^2 * s^2)
      (M * ‖w‖^2 * t) t := by
    convert ((hasDerivAt_id' t).pow 2).const_mul (M/2 * ‖w‖^2) using 1
    norm_num
    ring
  have he (t : ℝ) (ht : t ∈ Ico (0:ℝ) 1) : ‖dg t‖ ≤ M * ‖w‖^2 * t := by
    have cv : Convex ℝ {y : ℂ | y.re ≤ L} := convex_halfSpace_le reLm.isLinear L
    have hle : (h t).re ≤ L := by
      simp only [h,w,add_re,re_ofReal_mul,sub_re]
      nlinarith only [mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr ht.2.le),
        mul_le_mul_of_nonneg_left hb ht.1]
    have dh : ‖d (h t) - d a‖ ≤ M * ‖h t - a‖ := cv.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun y _ => (dd y).hasDerivWithinAt) bound ha hle
    unfold dg
    rw [norm_mul]
    refine (mul_le_mul_of_nonneg_right dh (norm_nonneg w)).trans ?_
    unfold h
    rw [add_sub_cancel_left,norm_mul,norm_real,Real.norm_of_nonneg ht.1]
    exact le_of_eq (by ring)
  have h0 : ‖g 0‖ ≤ M/2 * ‖w‖^2 * (0:ℝ)^2 := by simp [g,h]
  have z := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (f:=fun s : ℝ => g s) (f':=fun s : ℝ => dg s)
    (continuous_iff_continuousAt.mpr (fun t => (hg t).continuousAt)).continuousOn
    (fun t _ => (hg t).hasDerivWithinAt) (by simpa using h0 :
      ‖g (↑(0:ℝ))‖ ≤ M/2 * ‖w‖^2 * (0:ℝ)^2) hp he (right_mem_Icc.mpr zero_le_one)
  simpa [g,h,w] using z


namespace Certified
variable {A : Seed} (c : Certified A) {r u v : ℝ} {y : ℂ}
include c

lemma maxTerm {j k : ℕ} (hj : j ≤ A.m) (hr : 0 ≤ r) (hs : r ≤ 0.248)
    (hy : y.re ≤ 0.675) :
    ‖(r:ℂ) * (Complex.exp y ^ k * A.G j r y)‖ ≤ 0.248 * (1.965^k * 2.75) := by
  have e := (Real.exp_monotone hy).trans
    (Rect.expBounds (by norm_num) (le_refl _)).2
  have h := A.magG j r y
  rw [norm_real,Real.norm_of_nonneg hr] at h
  simp only [norm_mul,norm_pow,norm_exp,norm_real,Real.norm_of_nonneg hr]
  apply mul_le_mul hs _ (by positivity) (by norm_num)
  exact mul_le_mul (pow_le_pow_left₀ (Real.exp_pos _).le e k)
    (h.trans (c.g hr hs hy hj)) (norm_nonneg _) (by positivity)

lemma maxD (hr : 0 ≤ r) (hs : r ≤ 0.248) (hy : y.re ≤ 0.675) :
    ‖A.D r y‖ ≤ 0.248 * (1.965 * 2.75) := by
  simpa only [Seed.D,pow_one] using c.maxTerm (k:=1) (Nat.sub_le A.m 1) hr hs hy

lemma maxQ (hr : 0 ≤ r) (hs : r ≤ 0.248) (hy : y.re ≤ 0.675) :
    ‖A.Q r y‖ ≤ 4 := by
  unfold Seed.Q
  refine (norm_add_le _ _).trans ((add_le_add (c.maxD hr hs hy)
    (c.maxTerm (k:=2) (Nat.sub_le A.m 2) hr hs hy)).trans ?_)
  norm_num

lemma maxU (hr : 0 ≤ r) (hs : r ≤ 0.248) (hy : y.re ≤ 0.675) :
    ‖A.U r y‖ ≤ 15 := by
  unfold Seed.U
  rw [mul_assoc 3]
  apply (norm_add_le _ _).trans
  apply (add_le_add ((norm_add_le _ _).trans (add_le_add (c.maxD hr hs hy)
      (norm_mul_le _ _))) (c.maxTerm (k:=3) (Nat.sub_le A.m 3) hr hs hy)).trans
  have s := c.maxTerm (k:=2) (Nat.sub_le A.m 2) hr hs hy
  norm_num at s ⊢
  linarith only [s]

lemma taylor (hr : 0 ≤ r) (hs : r ≤ 0.248) (hy : y.re ≤ 0.675) :
    ‖A.P r y - (A.val r y.re + ↑(A.slope r y.re * y.im) * I)‖ ≤ 2*y.im^2 := by
  have h := remainder2 (a:=(y.re:ℂ)) (A.dyP r) (A.dyD r) (fun _ => c.maxQ hr hs)
    (by exact hy) hy
  rw [A.realP,A.realD,show y - (y.re:ℂ) = ↑y.im*I by linear_combination -(re_add_im y),
    norm_mul,norm_I,mul_one,norm_real,Real.norm_eq_abs,sq_abs,← mul_assoc,← ofReal_mul] at h
  norm_num at h ⊢
  exact h

lemma taylorD (hr : 0 ≤ r) (hs : r ≤ 0.248) (hy : y.re ≤ 0.675) :
    ‖A.D r y - (A.slope r y.re + ↑(A.curv r y.re * y.im) * I)‖ ≤ 7.5*y.im^2 := by
  have h := remainder2 (a:=(y.re:ℂ)) (A.dyD r) (A.dyQ r) (fun _ => c.maxU hr hs)
    (by exact hy) hy
  rw [A.realD,A.realQ,show y - (y.re:ℂ) = ↑y.im*I by linear_combination -(re_add_im y),
    norm_mul,norm_I,mul_one,norm_real,Real.norm_eq_abs,sq_abs,← mul_assoc,← ofReal_mul] at h
  norm_num at h ⊢
  exact h

lemma parabola (hr : 0 ≤ r) (hs : r ≤ 0.248) (hu : u ≤ 0.675) (hv : v ≤ 0.675) :
    A.val r v ≤ A.val r u + A.slope r u*(v-u) + 2*(v-u)^2 := by
  have h := remainder2 (a:=(u:ℂ)) (b:=(v:ℂ)) (A.dyP r) (A.dyD r)
    (fun _ => c.maxQ hr hs) hu hv
  rw [A.realP,A.realP,A.realD,← ofReal_sub,← ofReal_mul,← ofReal_add,
    ← ofReal_sub,norm_real,norm_real,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs] at h
  linarith only [(abs_le.mp h).2]


omit c in
lemma real_compare {f g df dg : ℝ → ℝ} (h : 0 ≤ v)
    (hf : ∀ t, HasDerivAt f (df t) t) (hg : ∀ t, HasDerivAt g (dg t) t)
    (h0 : f 0 ≤ g 0) (e : ∀ t, df t ≤ dg t) : f v ≤ g v :=
  image_le_of_deriv_right_le_deriv_boundary (f:=f) (f':=df)
    (continuous_iff_continuousAt.mpr (fun t => (hf t).continuousAt)).continuousOn
    (fun t _ => (hf t).hasDerivWithinAt) h0
    (continuous_iff_continuousAt.mpr (fun t => (hg t).continuousAt)).continuousOn
    (fun t _ => (hg t).hasDerivWithinAt) (fun t _ => e t) (right_mem_Icc.mpr h)

lemma sine (hr : 0 ≤ r) (hs : r ≤ 0.248) (hy : y.re ≤ 0.675) (hi : 0 ≤ y.im) :
    A.slope r y.re*y.im - 2.5*y.im^3 ≤ (A.P r y).im ∧
    (A.P r y).im ≤ A.slope r y.re*y.im := by
  let z (t : ℂ) := (y.re:ℂ) + t*I
  let f (t : ℝ) := (A.P r (z t)).im
  let d (t : ℝ) := (A.D r (z t)).re
  let a := A.slope r y.re
  have hf (t : ℝ) : HasDerivAt f (d t) t := by
    have h : HasDerivAt z I (t:ℂ) := by
      simpa only [z,one_mul] using (((hasDerivAt_id' (t:ℂ)).mul_const I).const_add ↑y.re)
    have e := imCLM.hasFDerivAt.comp_hasDerivAt t
      (((A.dyP r (z t)).comp (t:ℂ) h).comp_ofReal)
    have q : imCLM (A.D r (z t) * I) = d t := by simp [d]
    rw [q] at e
    exact e
  have h0 : f 0 = 0 := by simp [f,z,A.realP]
  have hz (t : ℝ) : (z t).re ≤ 0.675 := by simpa [z] using hy
  have up (t : ℝ) : d t ≤ a := by
    have e := (re_le_norm _).trans (A.magD r (z t))
    rw [norm_real,Real.norm_of_nonneg hr] at e
    simpa [z,d,a] using e
  have lo (t : ℝ) : a - 7.5*t^2 ≤ d t := by
    have e := (abs_re_le_norm _).trans (c.taylorD hr hs (hz t))
    have e' : |d t - a| ≤ 7.5*t^2 := by simpa [z,d,a] using e
    linarith only [(abs_le.mp e').1]
  have u (t : ℝ) : HasDerivAt (fun t => a*t) a t := by
    simpa only [mul_one] using (hasDerivAt_id' t).const_mul a
  have l (t : ℝ) : HasDerivAt (fun t => a*t - 2.5*t^3) (a - 7.5*t^2) t := by
    convert (u t).sub (((hasDerivAt_id' t).pow 3).const_mul 2.5) using 1
    norm_num
    ring
  have h1 := real_compare hi l hf (by simp [h0]) lo
  have h2 := real_compare hi hf u (by simp [h0]) up
  simpa only [f,z,a,re_add_im] using And.intro h1 h2

#print axioms sine
#print axioms parabola
end Certified
end KimPark
