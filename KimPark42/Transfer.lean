import KimPark42.Selection
import KimPark42.Recurrence

noncomputable section
namespace KimPark
open Complex Set Topology
open Rect (period width)

structure Family where
  k : Kernel
  c : Critical k
  smooth : k.Smooth
  dstar : ∀ z y, k.d (star z) (star y) = star (k.d z y)
  G : ℂ → ℂ → ℂ
  analytic : Differentiable ℂ (Function.uncurry G)
  bound : ∀ z y, ‖z‖ ≤ 0.248 → y.re ≤ 0.675 → ‖G z y‖ ≤ 2.75
  project : ∀ (r : ℝ) y, r*(G r y).im = (k.p r y).im

/-- The two linear forms in the conjecture. -/
def Weights (a b : ℝ) := (a = 1 ∧ b = -2) ∨ (a = -1 ∧ b = 3)

namespace Family
set_option maxHeartbeats 65000
variable (T : Family) {a b : ℝ} {t : ℝ}

def lin (a b : ℝ) (z y : ℂ) : ℂ := ↑a * T.G z y + ↑b * Complex.exp y
def inner (a b : ℝ) (z : ℂ) := T.lin a b z (T.c.germ T.smooth z)
def outer (a b : ℝ) (z : ℂ) := T.lin a b (T.c.point z) (T.c.branch T.smooth z)

lemma dlin : Differentiable ℂ (Function.uncurry (T.lin a b)) :=
  ((differentiable_const (a:ℂ)).mul T.analytic).add
    ((differentiable_const (b:ℂ)).mul (Complex.differentiable_exp.comp differentiable_snd))

lemma dInner : DifferentiableOn ℂ (T.inner a b) (Metric.ball 0 T.c.r) :=
  (T.dlin (a:=a) (b:=b)).comp_differentiableOn
    (differentiableOn_id.prodMk (T.c.germHol T.smooth))

lemma dOuter : DifferentiableOn ℂ (T.outer a b) inside := by
  have dp : Differentiable ℂ T.c.point := (differentiable_const (T.c.r:ℂ)).mul Complex.differentiable_exp
  exact (T.dlin (a:=a) (b:=b)).comp_differentiableOn
    (dp.differentiableOn.prodMk (T.c.diffBranch T.smooth T.dstar))

lemma cOuter : ContinuousOn (T.outer a b) box := by
  have cp : Continuous T.c.point := continuous_const.mul Complex.continuous_exp
  change ContinuousOn ((Function.uncurry (T.lin a b)) ∘
    (fun z => (T.c.point z, T.c.branch T.smooth z))) box
  have hl : Continuous (Function.uncurry (T.lin a b)) := (T.dlin (a:=a) (b:=b)).continuous
  have hp := (cp.continuousOn (s:=box)).prodMk (T.c.continuousBranch T.smooth)
  exact hl.comp_continuousOn hp

lemma outerBound (ab : Weights a b) (h : t ∈ Icc 0 period) :
    ‖T.outer a b (width+t*I)‖ ≤ 12 := by
  let z : ℂ := width+t*I
  have hz : z ∈ box := by
    refine ⟨?_,?_⟩
    · simp [z]; linarith [Rect.bw.1]
    · simpa [z] using h
  have y := T.c.rootValid hz (T.c.valid T.smooth hz)
  have xr : ‖T.c.point z‖ ≤ 0.248 := by rw [T.c.pointNorm]; exact y.hi
  have u := T.bound _ _ xr y.top
  have e : ‖Complex.exp (T.c.branch T.smooth z)‖ ≤ 2 :=
    (Complex.norm_exp _).trans_le ((Real.exp_monotone y.top).trans
      ((Rect.expBounds (by norm_num) (le_refl _)).2.trans (by norm_num)))
  unfold outer lin
  apply le_trans (norm_add_le _ _)
  rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
  change |a| * ‖T.G (T.c.point z) (T.c.branch T.smooth z)‖ +
    |b| * ‖Complex.exp (T.c.branch T.smooth z)‖ ≤ 12
  rcases ab with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num <;> linarith

lemma trace (h : t ∈ Icc (-2) width) :
    let y := T.c.branch T.smooth t
    let r := T.c.rad t
    Rect.gap (T.outer a b) period t =
      2*(a*(y.im/r)+b*Real.exp y.re * Real.sin y.im) := by
  let y := T.c.branch T.smooth t
  let r := T.c.rad t
  have eq := (T.c.realSol T.smooth h).1.1
  have pr : 0 < r := (T.c.range (Critical.onCut h)).positive
  have h1 : (T.G r y).im = y.im/r := by
    apply (eq_div_iff pr.ne').2
    rw [mul_comm,T.project]
    exact congrArg Complex.im eq
  have h2 : (T.G r (star y)).im = -y.im/r := by
    apply (eq_div_iff pr.ne').2
    rw [mul_comm,T.project]
    have he : T.k.p r (star y) = star y := by
      have q := T.k.star r y
      change T.k.p r y = y at eq
      rw [eq] at q
      simpa using q
    rw [he]
    simp
  unfold Rect.gap outer lin
  rw [T.c.realPoint, T.c.realPoint', T.c.conjugate T.smooth h]
  simp only [sub_im,add_im,im_ofReal_mul,Complex.exp_im]
  change a*(T.G r y).im + b*(Real.exp y.re * Real.sin y.im) -
    (a*(T.G r (star y)).im+b*(Real.exp (star y).re * Real.sin (star y).im)) = _
  rw [h1,h2]
  simp only [Complex.star_def,Complex.conj_re,Complex.conj_im,Real.sin_neg]
  dsimp only [r,y]
  ring

lemma gapRight (ab : Weights a b) (ht : t ∈ Ioc 0 width) :
    ∃ v : ℝ, 0 < v ∧ T.c.r*Real.exp t-T.c.r ≤ v^2 ∧
      0.2*v ≤ Rect.gap (T.outer a b) period t := by
  have h : t ∈ Icc (-2) width := ⟨by linarith [ht.1],ht.2⟩
  obtain ⟨pv,sv,lo,vs⟩ := T.c.cutEst T.smooth ht
  have top := (T.c.rootValid (Critical.onCut h) (T.c.valid T.smooth (Critical.onCut h))).top
  obtain ⟨x0,x1,_⟩ := Rect.rangeShift T.c.rlo T.c.rhi ht.1.le ht.2
  have j := Rect.jumpBound x0 x1 lo top pv (by linarith only [sv])
  refine ⟨_,pv,vs,?_⟩
  rw [T.trace h]
  simp only [Critical.rad,ofReal_re]
  rcases ab with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> linarith only [j.1,j.2]

def sheet (ab : Weights a b) : Rect.Sheet T.c.r where
  germ := T.inner a b
  lift := T.outer a b
  hol := T.dInner.mono (Metric.closedBall_subset_ball (mul_lt_of_lt_one_right T.c.rp
    (Real.exp_lt_one_iff.mpr (by norm_num))))
  cont := T.cOuter
  diff := T.dOuter
  start := by
    intro y h
    have u : (-2:ℂ)+y*I ∈ box := by
      constructor
      · simp; linarith [Rect.bw.1]
      · simpa using h
    have he : T.c.point (-2+y*I) = circleMap 0 (Rect.radius T.c.r) y := by
      unfold Critical.point circleMap Rect.radius
      rw [Complex.exp_add,zero_add,ofReal_mul,ofReal_exp,ofReal_neg,ofReal_ofNat,mul_assoc]
    unfold outer inner
    rw [T.c.start T.smooth u (by simp),he]
  limit := fun _ h => T.outerBound ab h
  left := by
    intro t h
    unfold Rect.gap outer
    rw [T.c.realPoint,T.c.realPoint',T.c.same T.smooth h,sub_self,zero_im]
  right := fun _ h => T.gapRight ab h

def trees (z : ℂ) := T.G z (T.c.germ T.smooth z)
def forests (z : ℂ) := exp (T.c.germ T.smooth z)

lemma sign {n f h : ℕ} (hn : 1024 ≤ n)
    (ht : iteratedDeriv n T.trees 0 = (n.factorial : ℂ)*(h:ℂ))
    (hf : iteratedDeriv n T.forests 0 = (n.factorial : ℂ)*(f:ℂ))
    (ab : Weights a b) : 0 < a*(h:ℝ)+b*(f:ℝ) := by
  apply Rect.coefficient hn T.c.rlo T.c.rhi (T.sheet ab)
  have m := T.c.germHol T.smooth
  have ht' : DifferentiableOn ℂ T.trees (Metric.ball 0 T.c.r) :=
    T.analytic.comp_differentiableOn (differentiableOn_id.prodMk m)
  have hf' : DifferentiableOn ℂ T.forests (Metric.ball 0 T.c.r) :=
    Complex.differentiable_exp.comp_differentiableOn m
  have ct : ContDiffAt ℂ n (fun z => (a:ℂ)*T.trees z) 0 :=
    contDiffAt_const.mul (ht'.analyticAt (Metric.ball_mem_nhds 0 T.c.rp)).contDiffAt
  have cf : ContDiffAt ℂ n (fun z => (b:ℂ)*T.forests z) 0 :=
    contDiffAt_const.mul (hf'.analyticAt (Metric.ball_mem_nhds 0 T.c.rp)).contDiffAt
  change iteratedDeriv n (fun z => (a:ℂ)*T.trees z+(b:ℂ)*T.forests z) 0 = _
  rw [iteratedDeriv_fun_add ct cf,iteratedDeriv_const_mul_field,
    iteratedDeriv_const_mul_field,ht,hf]
  push_cast
  ring

theorem large {n f h : ℕ} (hn : 1024 ≤ n)
    (ht : iteratedDeriv n T.trees 0 = (n.factorial : ℂ)*(h:ℂ))
    (hf : iteratedDeriv n T.forests 0 = (n.factorial : ℂ)*(f:ℂ)) :
    Rec.Desired f h n := by
  have l := T.sign (a:=1) (b:=-2) hn ht hf (Or.inl ⟨rfl,rfl⟩)
  have u := T.sign (a:=-1) (b:=3) hn ht hf (Or.inr ⟨rfl,rfl⟩)
  exact ⟨by exact_mod_cast (show (h:ℝ) < 3*f by linarith),
    fun _ => by exact_mod_cast (show 2*(f:ℝ) < h by linarith)⟩

#print axioms large
end Family
end KimPark
