import KimPark42.Kernel

noncomputable section
namespace KimPark
open Complex Set

variable {K : Kernel} {C : Critical K} {r : ℝ} {w y : ℂ}

structure Polar (C : Critical K) (r : ℝ) (w : ℂ) : Prop where
  positive : 0 < r
  outer : r ≤ C.r + 0.005
  unit : ‖w‖ = 1

structure Root (C : Critical K) (r : ℝ) (w y : ℂ) : Prop extends Polar C r w where
  root : K.p (r*w) y = y
  cap : y.re ≤ C.l + 0.05

lemma Polar.hi (a : Polar C r w) : r ≤ 0.248 := by linarith [a.outer, C.rhi]
lemma Polar.rad (a : Polar C r w) : ‖↑r*w‖ = r := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos a.positive, a.unit, mul_one]

namespace Root
variable (a : Root C r w y)
include a

lemma top : y.re ≤ 0.675 := by linarith [a.cap,C.lhi]

lemma abs : ‖y‖ ≤ K.val r y.re := by
  simpa only [a.root, a.toPolar.rad] using K.mag (r*w) y

lemma absD : ‖K.d (r*w) y‖ ≤ K.slope r y.re := by
  simpa only [a.toPolar.rad] using K.magD (r*w) y

lemma bound : ‖y‖ ≤ 0.73 :=
  a.abs.trans ((K.mono a.positive.le a.hi a.top).trans K.upper)

lemma radial : y.re ≤ K.val r y.re := (re_le_norm y).trans a.abs

lemma lower : -0.3 ≤ y.re := by
  by_cases c : y.re ≤ 0
  · have z := a.abs.trans ((K.mono a.positive.le a.hi c).trans K.nonpos)
    exact (abs_le.mp ((abs_re_le_norm y).trans z)).1
  · linarith

lemma level (h : 1 ≤ K.slope r y.re) : C.l - 0.03 ≤ y.re := by
  by_contra! he
  have ha := K.monoD a.positive.le a.outer he.le
  have lb : 0.55 ≤ C.l - 0.03 := by linarith [C.llo]
  have b := K.convexLow (by linarith [C.rlo] : 0.234 ≤ C.r+0.005) lb
    (show C.l-0.03 ≤ C.l by linarith)
  have s := K.riseD (by linarith [C.rlo] : 0 ≤ C.r) (show C.r ≤ C.r+0.005 by linarith)
    (by linarith [C.rhi]) (by linarith [C.lhi] : C.l ≤ 0.675)
  linarith [C.unit]

lemma levelD (h : K.d (r*w) y = 1) : C.l - 0.03 ≤ y.re := by
  apply a.level
  simpa [h] using a.absD

lemma realMag : ‖K.p r y‖ ≤ 0.73 := by
  have t := K.mag r y
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos a.positive] at t
  exact t.trans ((K.mono a.positive.le a.hi a.top).trans K.upper)

end Root

structure Near (C : Critical K) (r : ℝ) (w y : ℂ) : Prop extends Root C r w y where
  near : C.l - 0.03 ≤ y.re

namespace Near
variable (a : Near C r w y)
include a

lemma lo : 0.55 ≤ y.re := by linarith [a.near,C.llo]

lemma pbound : K.val C.r y.re ≤ y.re + 2*(y.re-C.l)^2 := by
  have h := K.parabola (by linarith [C.rlo] : 0 ≤ C.r) (by linarith [C.rhi])
    (by linarith [C.lhi] : C.l ≤ 0.675) a.top
  rw [C.value,C.unit] at h
  linarith

lemma offset : (y.re-C.l)^2 ≤ 0.05^2 := by
  rw [sq_le_sq, abs_of_pos (by norm_num : (0:ℝ) < 0.05)]
  exact abs_le.mpr ⟨by linarith [a.near], by linarith [a.cap]⟩

lemma rmin : C.r-0.0025 ≤ r := by
  by_cases h : r ≤ C.r
  · have b := K.riseLow a.positive.le h a.lo
    linarith [a.pbound,a.offset,a.radial]
  · linarith

lemma radLo : 0.234 ≤ r := by linarith [a.rmin,C.rlo]

lemma excess : K.val r y.re ≤ y.re+0.025 := by
  have z := K.mono a.positive.le a.outer (le_refl y.re)
  have h := K.rise (by linarith [C.rlo] : 0 ≤ C.r) (by linarith : C.r ≤ C.r+0.005)
    (by linarith [C.rhi]) a.top
  linarith [a.pbound,a.offset]

lemma small : |y.im| ≤ 0.19 := by
  have s := a.abs.trans a.excess
  have x := pow_le_pow_left₀ (norm_nonneg _) s 2
  rw [← abs_of_pos (by norm_num : (0:ℝ) < 0.19), ← sq_le_sq]
  nlinarith [a.top, sq_norm_sub_sq_re y]

lemma slope : |K.slope r y.re - 1| ≤ 0.23 := by
  have h1 := K.riseD (by linarith [C.rlo] : 0 ≤ C.r) (show C.r ≤ C.r+0.005 by linarith)
    (by linarith [C.rhi]) (show C.l ≤ 0.675 by linarith [C.lhi])
  have h2 := K.riseD (by linarith [C.rlo] : 0 ≤ C.r-0.0025)
    (show C.r-0.0025 ≤ C.r by linarith) (by linarith [C.rhi])
    (show C.l ≤ 0.675 by linarith [C.lhi])
  have m1 := K.monoD a.positive.le a.outer (le_refl C.l)
  have m2 := K.monoD (show 0 ≤ C.r-0.0025 by linarith [C.rlo]) a.rmin (le_refl C.l)
  have h5 := K.convexHi a.positive.le a.hi
    (show C.l ≤ C.l+0.05 by linarith) (by linarith [C.lhi])
  have h6 := K.convexHi a.positive.le a.hi
    (show C.l-0.03 ≤ C.l by linarith) (by linarith [C.lhi])
  have g1 := K.monoD a.positive.le (le_refl _) a.cap
  have g2 := K.monoD a.positive.le (le_refl _) a.near
  rw [abs_le]
  constructor <;> linarith [C.unit]

lemma small2 : y.im^2 ≤ 0.19^2 := by
  exact sq_le_sq.mpr (a.small.trans (le_abs_self _))

lemma close : ‖K.p r y - y‖ ≤ 0.15 := by
  let q : ℂ := K.val r y.re + ↑(K.slope r y.re*y.im) * I
  have hq : ‖K.p r y - q‖ ≤ 2*y.im^2 := K.taylor a.positive.le a.hi a.top
  have hr : |(q-y).re| ≤ 0.025 := by
    simp [q]
    exact abs_le.mpr ⟨by linarith [a.radial],by linarith [a.excess]⟩
  have hi : |(q-y).im| ≤ 0.23*0.19 := by
    have h : (q-y).im = (K.slope r y.re - 1)*y.im := by simp [q,sub_mul]
    rw [h,abs_mul]
    exact mul_le_mul a.slope a.small (abs_nonneg _) (by norm_num)
  have h1 := dist_triangle (K.p r y) q y
  simp only [dist_eq_norm] at h1
  have h2 := norm_le_abs_re_add_abs_im (q-y)
  linarith only [h1,h2,hq,hr,hi,a.small2]

lemma sector : ‖w-1‖ < 0.5 := by
  have ang := K.angle (w:=w) a.positive.le a.hi a.unit a.top
  rw [a.root] at ang
  have tri := dist_triangle y (w*K.p r y) (w*y)
  simp only [dist_eq_norm] at tri
  rw [← mul_sub, norm_mul, a.unit, one_mul,
      show y - w*y = -((w-1)*y) by ring, norm_neg, norm_mul] at tri
  have h1 := mul_le_mul_of_nonneg_left (a.lo.trans (re_le_norm y)) (norm_nonneg (w-1))
  have h2 := mul_le_mul_of_nonneg_right a.hi (norm_nonneg (w-1))
  linarith only [h1,h2,tri,ang,a.close]

end Near

lemma unitPhase (hw : ‖w‖ = 1) (hu : 0 ≤ w.im) (hd : ‖w-1‖ ≤ 0.5) :
    0.96*‖w-1‖ ≤ w.im ∧ 0 ≤ w.re ∧ 0 ≤ 1-w.re ∧ 1-w.re ≤ 0.25*‖w-1‖ := by
  have hs := sq_norm_sub_sq_re w
  rw [hw] at hs
  have he := sq_norm_sub_sq_re (w-1)
  rw [sub_re,sub_im,one_re,one_im,sub_zero] at he
  have d := norm_nonneg (w-1)
  have h : 1-w.re = ‖w-1‖^2/2 := by linarith
  have h1 : 0 ≤ 1-w.re := by rw [h]; positivity
  have h2 : 1-w.re ≤ 0.25*‖w-1‖ := by nlinarith
  have h3 := pow_le_pow_left₀ h1 h2 2
  exact ⟨by nlinarith, by linarith, h1, h2⟩



/-- Above the real axis, rotation increases the imaginary part of a
prospective root near the critical point. -/
lemma Near.up (a : Near C r w y) (h : 0 ≤ w.im) :
    (K.p r y).im + 0.09*‖w-1‖ ≤ y.im := by
  obtain ⟨im,_,hp,hq⟩ := unitPhase a.unit h a.sector.le
  have z := (abs_le.mp ((abs_re_le_norm _).trans
    (K.taylor a.positive.le a.hi a.top))).1
  simp only [sub_re, add_re,ofReal_re,mul_re,ofReal_im,I_im,I_re,mul_zero,
    zero_mul,sub_zero,add_zero] at z
  have lo : 0.47 ≤ (K.p r y).re := by linarith only [z,a.radial,a.lo,a.small2]
  have ub := (im_le_norm _).trans a.realMag
  have x := mul_le_mul im lo (by norm_num) h
  have b := mul_le_mul_of_nonneg_left ub hp
  have q := mul_le_mul_of_nonneg_right a.hi (norm_nonneg (w-1))
  have v := (abs_le.mp ((abs_im_le_norm _).trans
    (K.angle a.positive.le a.hi a.unit a.top))).1
  rw [a.root, sub_im, mul_im] at v
  linarith only [q, b, v, x, hq, norm_nonneg (w-1)]

lemma Near.imSlope (a : Near C r w y) (h : 0 ≤ w.im) (v : 0 < y.im) :
    K.slope r y.re ≤ 1 + 2.5*y.im^2 := by
  have x := (K.sine a.positive.le a.hi a.top v.le).1
  apply le_of_mul_le_mul_right _ v
  linarith only [x,a.up h,norm_nonneg (w-1)]

lemma Near.wall (a : Near C r w y) (h : 0 ≤ w.im) (v : 0 < y.im) :
    y.re < C.l+0.05 := by
  by_contra! big
  have hs := K.convexStrong (show 0.234 ≤ C.r by linarith [C.rlo])
    (show 0.55 ≤ C.l by linarith [C.llo]) (show C.l ≤ y.re by linarith) C.unit.ge
  have hr := K.riseD (by linarith [C.rlo] : 0 ≤ C.r-0.0025)
    (show C.r-0.0025 ≤ C.r by linarith) (by linarith [C.rhi]) a.top
  have hm := K.monoD (by linarith [C.rlo] : 0 ≤ C.r-0.0025) a.rmin (le_refl y.re)
  linarith only [hs,hr,hm,C.unit,a.small2,a.imSlope h v,big]

lemma Near.interior (a : Near C r w y) (h : 0 ≤ w.im) (v : 0 < y.im) :
    K.d (r*w) y ≠ 1 := by
  intro he
  have hs : 1 ≤ K.slope r y.re := by simpa [he] using a.absD
  have q := K.curve a.radLo a.lo hs
  have tt := K.taylorD a.positive.le a.hi a.top
  have x := (abs_le.mp ((abs_re_le_norm _).trans tt)).1
  have z := (abs_le.mp ((abs_im_le_norm _).trans tt)).1
  simp only [sub_re, sub_im, add_re, add_im, ofReal_re, ofReal_im, mul_re,
    mul_im, I_im, I_re, mul_zero, mul_one, sub_zero, add_zero,zero_add] at x z
  have lo : 0.72 ≤ (K.d r y).re := by linarith only [x,hs,a.small2]
  have ip : 0 < (K.d r y).im := by
    have sm := (le_abs_self _).trans a.small
    linarith only [z,v,mul_le_mul_of_nonneg_right sm v.le,mul_le_mul_of_nonneg_right q v.le]
  obtain ⟨im,_,_,hq⟩ := unitPhase a.unit h a.sector.le
  have yp := mul_pos (show 0 < w.re by linarith [a.sector]) ip
  have yp' := mul_le_mul im lo (by norm_num) h
  have ub := mul_le_mul_of_nonneg_right a.hi (norm_nonneg (w-1))
  have ang := (abs_le.mp ((abs_im_le_norm _).trans
    (K.angleD a.positive.le a.hi a.unit a.top))).1
  rw [he, sub_im, mul_im, one_im] at ang
  linarith only [yp,yp',ang,ub,norm_nonneg (w-1)]



lemma Kernel.imagPositive (K : Kernel) {x u : ℝ} {ζ : ℂ}
    (hx : 0 < x) (h : x ≤ 0.248) (he : ‖ζ‖ = 1)
    (hu : -0.3 ≤ u) (ht : u ≤ 0.675)
    (hp : 0 < ζ.im) (hd : ‖ζ-1‖ ≤ 0.5) : 0 < (K.p (x*ζ) u).im := by
  have q := (abs_le.mp ((abs_im_le_norm _).trans
    (K.angle (y:=↑u) hx.le h he (by simpa using ht)))).1
  rw [K.real, sub_im, mul_im, ofReal_im, ofReal_re, mul_zero, zero_add] at q
  have hp' := (unitPhase he hp.le hd).1
  have lo : 0.7*x ≤ K.val x u := by nlinarith [K.low (u:=u) hx.le]
  have b := mul_le_mul_of_nonneg_left lo hp.le
  have c := mul_le_mul_of_nonneg_left hp' hx.le
  linarith only [b,c,q,mul_pos hx hp]

lemma Root.nonreal (a : Root C r w y) (hw : 0 < w.im) (hd : ‖w-1‖ ≤ 0.5) :
    y.im ≠ 0 := by
  intro eq
  have h := K.imagPositive a.positive a.hi a.unit a.lower a.top hw hd
  have u : (y.re:ℂ) = y := by apply Complex.ext <;> simp [eq]
  rw [u,a.root,eq] at h
  exact lt_irrefl _ h

lemma Critical.strict (c : Critical K) {u : ℝ} (hu : u ≠ c.l) :
    u < K.val c.r u := by
  let t := (max 0.55 u+c.l)/2
  have t0 : 0.55 ≤ t := by unfold t; linarith [le_max_left (0.55:ℝ) u,c.llo]
  have hr : 0 ≤ c.r := by linarith [c.rlo]
  have base : t ≤ K.val c.r t := by
    have z := K.tilt (u:=c.l) (v:=t) hr
    rw [c.value,c.unit] at z
    linarith
  have z := K.tilt (u:=t) (v:=u) hr
  rcases lt_or_gt_of_ne hu with a|a
  · have h : max 0.55 u < c.l := max_lt (by linarith [c.llo]) a
    have mt : u < t := by unfold t; linarith [le_max_right (0.55:ℝ) u]
    have tc : t < c.l := by unfold t; linarith
    have sl := K.convexLow (show 0.234 ≤ c.r by linarith [c.rlo]) t0 tc.le
    have lt : K.slope c.r t < 1 := by linarith [c.unit]
    linarith only [base,z,mul_lt_mul_of_neg_right lt (sub_neg.mpr mt)]
  · have h : max 0.55 u = u := max_eq_right (by linarith [c.llo])
    have mt : t < u := by unfold t; rw [h]; linarith
    have tc : c.l < t := by unfold t; rw [h]; linarith
    have sl := K.convexLow (show 0.234 ≤ c.r by linarith [c.rlo])
      (by linarith [c.llo] : 0.55 ≤ c.l) tc.le
    have lt : 1 < K.slope c.r t := by linarith [c.unit]
    linarith only [base,z,mul_lt_mul_of_pos_right lt (sub_pos.mpr mt)]

lemma Root.realCritical (a : Root C r 1 y) (hr : C.r ≤ r) (v : y.im = 0) :
    y.re = C.l ∧ r = C.r := by
  have z := a.root
  have e : (y.re : ℂ) = y := by apply Complex.ext <;> simp [v]
  rw [mul_one, ← e, K.real,ofReal_inj] at z
  have h := K.mono (by linarith [C.rlo] : 0 ≤ C.r) hr (le_refl y.re)
  have eu : y.re = C.l := by
    by_contra bad
    exact (C.strict bad).not_ge (h.trans_eq z)
  rw [eu] at z
  have h2 := K.riseLow (by linarith [C.rlo] : 0 ≤ C.r) hr
    (show 0.55 ≤ C.l by linarith [C.llo])
  exact ⟨eu, by linarith only [hr,h2,z,C.value]⟩
lemma Root.inner (a : Root C r w y) (hw : 0 ≤ w.im) (v : 0 < y.im)
    (hr : r ≤ C.r) : y.re ≤ C.l := by
  by_contra! big
  have b : Near C r w y := ⟨a,by linarith⟩
  have delta : 0 < y.re-C.l := sub_pos.mpr big
  have hi := K.mono a.positive.le hr (le_refl y.re)
  have lower := K.riseLow a.positive.le hr b.lo
  have rlb : C.r-r ≤ (y.re-C.l)^2 := by linarith only [a.radial,hi,b.pbound,lower]
  have bound : y.im^2 ≤ 3*(y.re-C.l)^2 := by
    have h1 : ‖y‖ - y.re ≤ 2*(y.re-C.l)^2 := by linarith only [hi,b.pbound,a.abs]
    have h2 : ‖y‖ + y.re ≤ 1.5 := by linarith only [a.bound,a.top]
    have h3 := mul_le_mul h1 h2 (show 0 ≤ ‖y‖+y.re by linarith [b.lo,norm_nonneg y])
      (by positivity)
    linarith only [h3,sq_norm_sub_sq_re y]
  have inc := K.convexStrong (show 0.234 ≤ C.r by linarith [C.rlo])
    (show 0.55 ≤ C.l by linarith [C.llo]) big.le C.unit.ge
  have drop := K.riseD a.positive.le hr (by linarith [C.rhi]) a.top
  have small := mul_le_mul_of_nonneg_right (show y.re-C.l ≤ 0.05 by linarith [a.cap]) delta.le
  linarith only [rlb,bound,inc,drop,small,b.imSlope hw v,delta,C.unit]

lemma Root.jump (a : Root C r 1 y) (hr : C.r < r) (hv : 0 ≤ y.im) :
    0 < y.im ∧ y.im ≤ 0.19 ∧ 0.55 ≤ y.re ∧ r-C.r ≤ y.im^2 := by
  have v : 0 < y.im := lt_of_le_of_ne hv (fun e =>
    hr.ne (a.realCritical hr.le e.symm).2.symm)
  have hz := a.root
  rw [mul_one] at hz
  have si := (K.sine a.positive.le a.hi a.top hv).2
  rw [hz] at si
  have hs : 1 ≤ K.slope r y.re := le_of_mul_le_mul_right (by rwa [one_mul]) v
  have b : Near C r 1 y := ⟨a,a.level hs⟩
  have g := K.riseLow (show 0 ≤ C.r by linarith [C.rlo]) hr.le b.lo
  have q := K.tilt (u:=C.l) (v:=y.re) (show 0 ≤ C.r by linarith [C.rlo])
  rw [C.value,C.unit] at q
  have t := (abs_le.mp ((abs_re_le_norm _).trans (K.taylor a.positive.le a.hi a.top))).1
  rw [hz] at t
  simp at t
  exact ⟨v,(le_abs_self _).trans b.small,b.lo,by linarith only [g,q,t]⟩

end KimPark

#print axioms KimPark.Root.jump
#print axioms KimPark.Near.interior
