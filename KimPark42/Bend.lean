import KimPark42.Taylor
import KimPark42.Sensitivity

noncomputable section
namespace KimPark
open Set

lemma real_mvt {f d : ℝ → ℝ} {u v : ℝ} (h : ∀ t, HasDerivAt f (d t) t) (hu : u ≤ v) :
    ∃ w ∈ Icc u v, f v - f u = d w * (v-u) := by
  rcases hu.eq_or_lt with he|he
  · subst v; exact ⟨u,by simp,by ring⟩
  obtain ⟨w,hw,hw'⟩ := exists_hasDerivAt_eq_slope f d he
    (continuous_iff_continuousAt.mpr (fun t => (h t).continuousAt)).continuousOn
    (fun t _ => h t)
  exact ⟨w,⟨hw.1.le,hw.2.le⟩,((eq_div_iff (sub_pos.mpr he).ne').mp hw').symm⟩

namespace Seed
variable (A : Seed) {r s u v : ℝ}

lemma valDer (r u : ℝ) : HasDerivAt (A.val r) (A.slope r u) u := by
  simpa only [A.realP,A.realD,Complex.ofReal_re] using (A.dyP r u).real_of_complex
lemma slopeDer (r u : ℝ) : HasDerivAt (A.slope r) (A.curv r u) u := by
  simpa only [A.realD,A.realQ,Complex.ofReal_re] using (A.dyD r u).real_of_complex

lemma tilt (hr : 0 ≤ r) : A.val r u + A.slope r u*(v-u) ≤ A.val r v := by
  rcases le_total u v with h|h
  · obtain ⟨w,hw,e⟩ := real_mvt (A.valDer r) h
    linarith only [e,mul_le_mul_of_nonneg_right (A.monoSlope hr le_rfl hw.1) (sub_nonneg.mpr h)]
  · obtain ⟨w,hw,e⟩ := real_mvt (A.valDer r) h
    linarith only [e,mul_le_mul_of_nonneg_right (A.monoSlope hr le_rfl hw.2) (sub_nonneg.mpr h)]

lemma riseLow (hr : 0 ≤ r) (hs : r ≤ s) (hu : 0.55 ≤ u) :
    2*(s-r) ≤ A.val s u - A.val r u := by
  unfold val
  linarith only [Poly.pack_mono A.T A.N (A.N+1) hr hs,
    mul_le_mul_of_nonneg_left (A.monoG hr hs (le_refl u) A.m) (hr.trans hs),
    mul_le_mul_of_nonneg_right (Certified.largeG (A:=A) hr hu) (sub_nonneg.mpr hs)]

lemma riseDLow (hr : 0 ≤ r) (hs : r ≤ s) (hu : 0.55 ≤ u) :
    s-r ≤ A.slope s u - A.slope r u := by
  have h : 0 ≤ u := by linarith
  have e := Real.one_le_exp h
  have g := A.g_lower hr h (show 1 ≤ A.m-1 by have := A.m3; omega)
  have b : 1 ≤ Real.exp u * A.g (A.m-1) r u := one_le_mul_of_one_le_of_one_le e (e.trans g)
  unfold slope
  linarith only [mul_le_mul_of_nonneg_right b (sub_nonneg.mpr hs),
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (A.monoG hr hs (le_refl u) (A.m-1)) (Real.exp_pos u).le) (hr.trans hs)]

lemma bend (hr : 0.234 ≤ r) (hu : 0.55 ≤ u) :
    1.05 ≤ A.curv r u ∧ A.slope r u + 1.2 ≤ A.curv r u := by
  have h : 0 ≤ r := by linarith
  have q : 0 ≤ u := by linarith
  have e := (Rect.expBounds (le_refl _) (show (0.55:ℝ) ≤ 0.675 by norm_num)).1.trans
    (Real.exp_monotone hu)
  have m := A.m3
  have g := e.trans (A.g_lower h q (show 1 ≤ A.m-2 by omega))
  have a := mul_le_mul hr (mul_le_mul (pow_le_pow_left₀ (by norm_num) e 2) g
    (by norm_num) (sq_nonneg _)) (by norm_num) h
  have b : 0.234*(1.73*1.73) ≤ A.slope r u :=
    mul_le_mul hr (mul_le_mul e (e.trans (A.g_lower h q (by omega)))
      (by norm_num) (Real.exp_pos _).le) (by norm_num) h
  unfold curv
  constructor <;> linarith only [a,b]

lemma curve (hr : 0.234 ≤ r) (hu : 0.55 ≤ u) (h : 1 ≤ A.slope r u) : 2.2 ≤ A.curv r u := by
  linarith only [h,(A.bend hr hu).2]

lemma convexLow (hr : 0.234 ≤ r) (hu : 0.55 ≤ u) (h : u ≤ v) :
    1.05*(v-u) ≤ A.slope r v - A.slope r u := by
  obtain ⟨w,hw,e⟩ := real_mvt (A.slopeDer r) h
  rw [e]
  exact mul_le_mul_of_nonneg_right (A.bend hr (hu.trans hw.1)).1 (sub_nonneg.mpr h)

lemma convexStrong (hr : 0.234 ≤ r) (hu : 0.55 ≤ u) (h : u ≤ v) (s : 1 ≤ A.slope r u) :
    2.2*(v-u) ≤ A.slope r v - A.slope r u := by
  obtain ⟨w,hw,e⟩ := real_mvt (A.slopeDer r) h
  rw [e]
  exact mul_le_mul_of_nonneg_right (A.curve hr (hu.trans hw.1)
    (s.trans (A.monoSlope (by linarith) le_rfl hw.1))) (sub_nonneg.mpr h)
end Seed

namespace Certified
variable {A : Seed} (c : Certified A) {r s u v : ℝ}
include c

lemma convexHi (hr : 0 ≤ r) (hs : r ≤ 0.248) (h : u ≤ v) (hv : v ≤ 0.675) :
    A.slope r v - A.slope r u ≤ 4*(v-u) := by
  obtain ⟨w,hw,e⟩ := real_mvt (A.slopeDer r) h
  rw [e]
  apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr h)
  have b := c.maxQ (y:=(w:ℂ)) hr hs (hw.2.trans hv)
  rw [A.realQ,Complex.norm_real,Real.norm_eq_abs] at b
  exact (le_abs_self _).trans b

def kernel : Kernel where
  p := A.P
  d := A.D
  val := A.val
  slope := A.slope
  curv := A.curv
  hol := A.smoothP.differentiable one_ne_zero
  deriv := A.dyP
  real := A.realP
  realD := A.realD
  star := A.starP
  origin := A.origin
  mag := A.magP
  magD := A.magD
  mono := A.mono
  monoD := A.monoSlope
  zero := A.zero
  low := A.low
  upper := c.big
  nonpos := c.neg
  tilt := A.tilt
  rise := c.rise
  riseD := c.riseD
  riseLow := A.riseLow
  riseDLow := A.riseDLow
  convexLow := A.convexLow
  convexHi := c.convexHi
  convexStrong := A.convexStrong
  curve := A.curve
  parabola := c.parabola
  angle := c.angle
  angleD := c.angleD
  taylor := c.taylor
  taylorD := c.taylorD
  sine := c.sine

lemma minimizer (hr : r ∈ Icc (0.238:ℝ) 0.243) :
    ∃ l ∈ Icc (0.58:ℝ) 0.625, A.slope r l = 1 := by
  have hc : Continuous (A.slope r) := continuous_iff_continuousAt.mpr
    (fun t => (A.slopeDer r t).continuousAt)
  apply intermediate_value_Icc (by norm_num) hc.continuousOn
  exact ⟨(A.monoSlope (by linarith [hr.1]) hr.2 le_rfl).trans c.smallSlope.le,
    c.largeSlope.le.trans (A.monoSlope (by norm_num) hr.1 le_rfl)⟩


/-- A continuous minimum value gives the critical pair. This avoids any
regularity assumption on a choice of minimizer. -/
lemma critical : Nonempty (Critical c.kernel) := by
  choose! l hl hu using fun x hx => c.minimizer (r:=x) hx
  let f (x : ℝ) := A.val x (l x) - l x
  have approx (x : ℝ) (hx : x ∈ Icc (0.238:ℝ) 0.243) (v : ℝ) :
      f x ≤ A.val x v - v := by
    have z := A.tilt (r:=x) (u:=l x) (v:=v) (by linarith [hx.1])
    rw [hu x hx] at z
    unfold f; linarith only [z]
  have b (x : ℝ) (hx : x ∈ Icc (0.238:ℝ) 0.243) (y : ℝ)
      (hy : y ∈ Icc (0.238:ℝ) 0.243) : f x - f y ≤ 3.5 * |x-y| := by
    have h := approx x hx (l y)
    have t : ‖A.P x (l y) - A.P y (l y)‖ ≤ 3.5 * ‖(x:ℂ)-↑y‖ := by
      apply c.lipP
      · rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_le.mpr
          ⟨by linarith [hx.1], by linarith [hx.2]⟩
      · rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_le.mpr
          ⟨by linarith [hy.1], by linarith [hy.2]⟩
      · rw [Complex.ofReal_re]; linarith [(hl y hy).2]
    rw [A.realP,A.realP,← Complex.ofReal_sub,← Complex.ofReal_sub,
      Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs] at t
    unfold f at h ⊢
    linarith only [h,(abs_le.mp t).2]
  have hc : ContinuousOn f (Icc (0.238:ℝ) 0.243) := by
    apply LipschitzOnWith.continuousOn (K:=⟨3.5,by norm_num⟩)
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [Real.dist_eq,Real.dist_eq]
    have q := b y hy x hx
    rw [abs_sub_comm y x] at q
    exact abs_le.mpr ⟨by change -(3.5*|x-y|) ≤ _; linarith only [q], b x hx y hy⟩
  have hm : (0:ℝ) ∈ Icc (f 0.238) (f 0.243) := by
    constructor
    · have h := approx 0.238 (by constructor <;> norm_num) 0.59
      linarith only [h,c.subcrit]
    · exact sub_nonneg.mpr (c.supercrit (hl 0.243 (by constructor <;> norm_num)).1).le
  obtain ⟨x,hx,hx'⟩ := intermediate_value_Icc (by norm_num) hc hm
  exact ⟨⟨x,l x,hx.1,hx.2,(hl x hx).1,(hl x hx).2,sub_eq_zero.mp hx',hu x hx⟩⟩

def family : Family where
  k := c.kernel
  c := Classical.choice c.critical
  smooth := A.smoothP
  dstar := A.starD
  G := A.G A.m
  analytic := (A.smoothG A.m).differentiable one_ne_zero
  bound := fun _ _ hz hy => c.absG hz hy le_rfl
  project := A.project

#print axioms family
end Certified
end KimPark
