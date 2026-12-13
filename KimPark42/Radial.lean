import KimPark42.Propagation
import KimPark42.RootEstimates

noncomputable section
namespace KimPark
open Set Filter Topology Complex
variable {K : Kernel} {r : ℝ} {w z y : ℂ}

namespace Critical
variable (C : Critical K)

def left : Set ℂ := {u | u.re ≤ C.l}
def right : Set ℂ := {u | u.re ≤ C.l + 0.05 ∧ 0 ≤ u.im}

lemma leftClosed : IsClosed C.left :=
  isClosed_le continuous_re continuous_const
lemma rightClosed : IsClosed C.right :=
  (isClosed_le continuous_re continuous_const).inter (isClosed_le continuous_const continuous_im)
lemma leftOpen (h : y.re < C.l) : C.left ∈ 𝓝 y :=
  mem_of_superset ((isOpen_lt continuous_re continuous_const).mem_nhds h)
    (fun x (hx : x.re < C.l) => hx.le)
lemma rightOpen (h : y.re < C.l+0.05) (v : 0 < y.im) : C.right ∈ 𝓝 y := by
  have op : IsOpen {u : ℂ | u.re < C.l+0.05 ∧ 0 < u.im} :=
    (isOpen_lt continuous_re continuous_const).inter (isOpen_lt continuous_const continuous_im)
  exact mem_of_superset (op.mem_nhds ⟨h,v⟩) (fun x hx => ⟨hx.1.le,hx.2.le⟩)

lemma rp : 0 < C.r := by linarith [C.rlo]
lemma lp : 0 < C.l := by linarith [C.llo]

lemma innerSlope (h : ‖z‖ < C.r) : K.slope ‖z‖ C.l < 1 := by
  have b := K.riseDLow (norm_nonneg _) h.le (show 0.55 ≤ C.l by linarith [C.llo])
  linarith only [C.unit,b,h]

lemma innerGood (h : ‖z‖ < C.r) (a : K.Sol C.left z y) :
    ‖y‖ ≤ 1 ∧ C.left ∈ 𝓝 y ∧ K.d z y ≠ 1 := by
  have fi := a.1
  have hy : y.re ≤ C.l := a.2
  have h1 := K.riseLow (norm_nonneg _) h.le (show 0.55 ≤ C.l by linarith [C.llo])
  have b := (K.mag z y).trans (K.mono (norm_nonneg _) (le_refl _) hy)
  rw [fi] at b
  have w : ‖y‖ < C.l := by linarith only [C.value,b,h1,h]
  refine ⟨by linarith only [w,C.lhi], C.leftOpen ((re_le_norm y).trans_lt w), ?_⟩
  intro e
  have d := (K.magD z y).trans (K.monoD (norm_nonneg _) (le_refl _) hy)
  rw [e,norm_one] at d
  exact (C.innerSlope h).not_ge d

lemma innerExists (hs : K.Smooth) (h : ‖z‖ < C.r) : ∃! y, K.Sol C.left z y := by
  let S := Metric.ball (0:ℂ) C.r
  have hz : z ∈ S := by simpa [S] using h
  have hz0 : 0 ∈ S := Metric.mem_ball_self C.rp
  have h0 : ∃! y, K.Sol C.left (0:ℂ) y := by
    refine ⟨0,⟨K.origin _,show (0:ℂ).re ≤ C.l by simpa using C.lp.le⟩,?_⟩
    exact fun v hv => hv.1.symm.trans (K.origin v)
  exact Kernel.propagate (z:=id) hs C.leftClosed
    (convex_ball (0:ℂ) C.r).isPreconnected continuousOn_id
    (fun x hx _ hy => C.innerGood (by simpa [S] using hx) hy) hz0 h0 z hz

def germ (hs : K.Smooth) (z : ℂ) : ℂ :=
  if h : ‖z‖ < C.r then (C.innerExists hs h).choose else 0

lemma germSol (hs : K.Smooth) (h : ‖z‖ < C.r) : K.Sol C.left z (C.germ hs z) := by
  rw [germ, dite_eq_left h]
  exact (C.innerExists hs h).choose_spec.1

lemma germHol (hs : K.Smooth) : DifferentiableOn ℂ (C.germ hs) (Metric.ball (0:ℂ) C.r) := by
  let B := Metric.ball (0:ℂ) C.r
  have hb (x : ℂ) (hx : x ∈ B) : ‖x‖ < C.r := by simpa [B] using hx
  intro z hz
  have home := C.innerExists hs (hb z hz)
  have eq (x : ℂ) (hx : x ∈ B) := C.germSol hs (hb x hx)
  have cont : ContinuousWithinAt (C.germ hs) B z := by
    apply K.solContinuous C.leftClosed (v:=id) (continuousWithinAt_id)
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact ⟨eq x hx,(C.innerGood (hb x hx) (eq x hx)).1⟩
    · exact fun _ hu => home.unique hu (eq z hz)
  exact Kernel.solDiff (v:=id) hs hz differentiableWithinAt_id cont
    (fun x hx => (eq x hx).1) (C.innerGood (hb z hz) (eq z hz)).2.2

lemma innerPos (a : Polar C r w) (hr : r < C.r) (aw : 0 < w.im) (hw : ‖w-1‖ ≤ 0.5)
    (sol : K.Sol C.left (r*w) y) : 0 < y.im := by
  by_contra! v
  have b : Root C r w y := ⟨a,sol.1,(show y.re ≤ C.l from sol.2).trans
      (by linarith)⟩
  have h := K.imagPositive a.positive a.hi a.unit b.lower b.top aw hw
  have dec := C.innerSlope (show ‖(r:ℂ)*w‖ < C.r by rw [a.rad]; exact hr)
  have lip : ‖K.p (r*w) y - K.p (r*w) y.re‖ ≤ K.slope ‖(r:ℂ)*w‖ C.l * ‖y-↑y.re‖ := by
    apply Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f':=K.d (r*w)) (s:=C.left) (fun v _ => (K.deriv _ v).hasDerivWithinAt)
    · exact fun x hx => (K.magD (r*w) x).trans (K.monoD (norm_nonneg _) (le_refl _) hx)
    · exact convex_halfSpace_le (reLm.isLinear) _
    · simpa [left] using sol.2
    · exact sol.2
  have norm : ‖y - ↑y.re‖ = -y.im := by
    rw [show y - ↑y.re = y.im * I by rw [sub_eq_iff_eq_add,add_comm,re_add_im],
       norm_mul,norm_I,mul_one,norm_real,Real.norm_eq_abs,abs_of_nonpos v]
  rw [norm,sol.1] at lip
  have l := (abs_le.mp ((abs_im_le_norm _).trans lip)).1
  rw [sub_im] at l
  linarith only [l, h, mul_le_mul_of_nonneg_right dec.le (neg_nonneg.mpr v)]

lemma leftRoot (a : Polar C r w) (s : K.Sol C.left (r*w) y) : Root C r w y :=
  ⟨a,s.1,(show y.re ≤ C.l from s.2).trans (by linarith)⟩

lemma rightRoot (a : Polar C r w) (s : K.Sol C.right (r*w) y) : Root C r w y :=
  ⟨a,s.1,s.2.1⟩


lemma leftGood (a : Polar C r w) (hw : 0.5 ≤ ‖w-1‖)
    (sol : K.Sol C.left (r*w) y) :
    ‖y‖ ≤ 1 ∧ C.left ∈ 𝓝 y ∧ K.d (r*w) y ≠ 1 := by
  have b := C.leftRoot a sol
  have h : y.re < C.l - 0.03 := by
    by_contra! bad
    exact hw.not_gt (Near.sector ⟨b,bad⟩)
  exact ⟨by linarith [b.bound], C.leftOpen (by linarith),
    fun e => h.not_ge (b.levelD e)⟩

lemma rightGood (a : Polar C r w) (v : 0 < y.im)
    (hw : 0 ≤ w.im) (sol : K.Sol C.right (r*w) y) :
    ‖y‖ ≤ 1 ∧ C.right ∈ 𝓝 y ∧ K.d (r*w) y ≠ 1 := by
  have b := C.rightRoot a sol
  have h : y.re < C.l+0.05 := by
    by_contra! bad
    exact bad.not_gt (Near.wall (C:=C) (w:=w) (r:=r) (y:=y) ⟨b,by linarith⟩ hw v)
  exact ⟨by linarith [b.bound], C.rightOpen h v,
    fun e => Near.interior ⟨b,b.levelD e⟩ hw v e⟩

lemma leftUnique (hs : K.Smooth) (a : Polar C r w) (hw : 0.5 ≤ ‖w-1‖) :
    ∃! y, K.Sol C.left (r*w) y := by
  have b : Polar C (C.r/2) w := ⟨by linarith [C.rlo],by linarith [C.rlo],a.unit⟩
  have h : ‖(↑(C.r/2):ℂ)*w‖ < C.r := by rw [b.rad]; linarith [C.rlo]
  exact Kernel.propagate hs C.leftClosed isPreconnected_Ioc
    (z:=fun t : ℝ => t*w) (by fun_prop)
    (fun t ht _ hy => C.leftGood ⟨ht.1,ht.2,a.unit⟩ hw hy)
    (show C.r/2 ∈ Ioc 0 (C.r+0.005) from ⟨b.positive,b.outer⟩)
    (C.innerExists hs h) r ⟨a.positive,a.outer⟩


lemma rightUnique (hs : K.Smooth) (a : Polar C r w)
    (hw : ‖w-1‖ ≤ 0.5) (hu : 0 < w.im) : ∃! y, K.Sol C.right (r*w) y := by
  have b : Polar C (C.r/2) w := ⟨by linarith [C.rlo],by linarith [C.rlo],a.unit⟩
  have lb : C.r/2 < C.r := by linarith [C.rlo]
  have h : ‖(↑(C.r/2):ℂ)*w‖ < C.r := by rw [b.rad]; exact lb
  have home := C.innerExists hs h
  obtain ⟨y,hy⟩ := home.exists
  have v := C.innerPos b lb hu hw hy
  have init : ∃! y, K.Sol C.right (↑(C.r/2)*w) y := by
    refine ⟨y,⟨hy.1,(C.leftRoot b hy).cap,v.le⟩,?_⟩
    intro u f
    have c := C.rightRoot b f
    have p := f.2.2.lt_of_ne (c.nonreal hu hw).symm
    exact home.unique ⟨f.1,c.inner hu.le p lb.le⟩ hy
  apply Kernel.propagate hs C.rightClosed isPreconnected_Ioc
    (z:=fun t : ℝ => t*w) (by fun_prop) _
    (show C.r/2 ∈ Ioc 0 (C.r+0.005) from ⟨b.positive,b.outer⟩)
    init r ⟨a.positive,a.outer⟩
  intro t ht u sol
  have p : Polar C t w := ⟨ht.1,ht.2,a.unit⟩
  have nz := (C.rightRoot p sol).nonreal hu hw
  exact C.rightGood p (sol.2.2.lt_of_ne nz.symm) hu.le sol

lemma realInner (hs : K.Smooth) (hr : 0 < r) (h : r < C.r) :
    (C.germ hs r).im = 0 := by
  have e : ‖(r:ℂ)‖ < C.r := by simpa [Real.norm_eq_abs,abs_of_pos hr] using h
  have a := C.germSol hs e
  have s : K.Sol C.left r (star (C.germ hs r)) := by
    have b := K.star r (C.germ hs r)
    rw [a.1] at b
    exact ⟨by simpa using b, by simpa [left] using a.2⟩
  have b := congrArg Complex.im ((C.innerExists hs e).unique s a)
  simp at b
  linarith

lemma criticalUnique : ∃! y, K.Sol C.right C.r y := by
  have fixed : K.p C.r C.l = ↑C.l := by rw [K.real,C.value]
  refine ⟨↑C.l,⟨fixed,?_⟩,?_⟩
  · show (↑C.l:ℂ).re ≤ C.l+0.05 ∧ 0 ≤ (↑C.l:ℂ).im
    norm_num
  intro y h
  have a : Polar C C.r 1 := ⟨C.rp,by linarith,norm_one⟩
  have rt := C.rightRoot (y:=y) a (by simpa using h)
  rcases h.2.2.eq_or_lt with v|v
  · exact Complex.ext (rt.realCritical (le_refl _) v.symm).1 v.symm
  have ub := rt.inner (by simp) v (le_refl _)
  have t := (K.sine C.rp.le a.hi rt.top v.le).2
  rw [h.1] at t
  have sl : 1 ≤ K.slope C.r y.re := le_of_mul_le_mul_right (by rwa [one_mul]) v
  have low : 0.55 ≤ y.re := by linarith [rt.level sl,C.llo]
  have inc := K.convexLow (show 0.234 ≤ C.r by linarith [C.rlo]) low ub
  have same : y.re = C.l := by linarith only [sl,inc,C.unit,ub]
  have t1 := rt.abs
  rw [same, C.value] at t1
  have sq := pow_le_pow_left₀ (norm_nonneg _) t1 2
  have nv := sq_norm_sub_sq_re y
  rw [same] at nv
  exfalso
  linarith [sq_pos_of_pos v]

lemma cutUnique (hs : K.Smooth) (a : Polar C r 1) (hr : C.r ≤ r) :
    ∃! y, K.Sol C.right r y := by
  rcases hr.eq_or_lt with eq|lt
  · subst r
    exact C.criticalUnique
  let v := fun θ : ℝ => (r:ℂ) * exp (θ * I)
  have t : Tendsto (fun θ : ℝ => exp (θ*I)) (𝓝[>] 0) (𝓝 1) := by
    have u : Continuous (fun θ : ℝ => exp (θ * I)) := by fun_prop
    simpa using (u.continuousWithinAt (x:=0) (s:=Ioi 0)).tendsto
  have vt : Tendsto v (𝓝[>] 0) (𝓝 (r:ℂ)) := by
    simpa [v] using (tendsto_const_nhds (x:=(r:ℂ))).mul t
  have d : ∀ᶠ θ : ℝ in 𝓝[>] (0:ℝ), ‖exp (θ*I) - 1‖ < 0.5 := by
    have z := (t.sub_const 1).norm
    simpa using z.eventually (gt_mem_nhds (show ‖(1:ℂ)-1‖ < 0.5 by norm_num))
  have uniq : ∀ᶠ θ in 𝓝[>] (0:ℝ), ∃! y, K.Sol C.right (v θ) y := by
    filter_upwards [d,Ioo_mem_nhdsGT Real.pi_pos] with θ hd hθ
    exact C.rightUnique hs ⟨a.positive,a.outer,norm_exp_ofReal_mul_I θ⟩ hd.le
      (by rw [exp_ofReal_mul_I_im]; exact Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)
  have ex : ∃ y, K.Sol C.right r y := by
    apply K.solExists C.rightClosed vt
    filter_upwards [uniq] with θ h
    obtain ⟨b,hb⟩ := h.exists
    have p : Polar C r (exp (θ*I)) := ⟨a.positive,a.outer,norm_exp_ofReal_mul_I θ⟩
    exact ⟨b,hb,(C.rightRoot p hb).bound.trans (by norm_num)⟩
  obtain ⟨u,hu⟩ := ex
  refine ⟨u,hu,fun b hb => Kernel.solUnique hs vt uniq ?_ b u hb hu⟩
  intro t ht
  have ht' : K.Sol C.right (↑r*1) t := by simpa using ht
  have pos := ((C.rightRoot a ht').jump lt ht.2.2).1
  simpa using (C.rightGood a pos (by simp) ht').2


/-- Near the positive axis we impose the extra selection y.re ≤ l for
    radii strictly inside the critical circle. -/
def Pick (r : ℝ) (w y : ℂ) :=
  K.Sol C.right (r*w) y ∧ (C.r ≤ r ∨ y ∈ C.left)

lemma pickUnique (hs : K.Smooth) (a : Polar C r w) (hw : ‖w-1‖ ≤ 0.5)
    (hu : 0 < w.im ∨ w = 1) : ∃! y, C.Pick r w y := by
  rcases hu with hu|rfl
  · have uniq := C.rightUnique hs a hw hu
    obtain ⟨y,hy⟩ := uniq.exists
    refine ⟨y,⟨hy,?_⟩,fun u h => uniq.unique h.1 hy⟩
    by_cases hr : C.r ≤ r
    · exact Or.inl hr
    have b := C.rightRoot a hy
    exact Or.inr (b.inner hu.le (hy.2.2.lt_of_ne (b.nonreal hu hw).symm)
      (le_of_not_ge hr))
  by_cases hr : C.r ≤ r
  · simpa [Pick,hr] using C.cutUnique hs a hr
  have he : ‖(r:ℂ)‖ < C.r := by simpa [abs_of_pos a.positive] using lt_of_not_ge hr
  have uniq := C.innerExists hs he
  have g := C.germSol hs he
  have hb : (C.germ hs r).re ≤ C.l := g.2
  refine ⟨C.germ hs r,⟨⟨by simpa using g.1,by
    exact ⟨by linarith, (C.realInner hs a.positive (lt_of_not_ge hr)).ge⟩⟩,Or.inr g.2⟩,?_⟩
  intro u q
  exact uniq.unique ⟨by simpa using q.1.1,q.2.resolve_left hr⟩ g

lemma pickSimple (a : Polar C r w) (hw : ‖w-1‖ ≤ 0.5) (hu : 0 < w.im)
    (s : C.Pick r w y) : K.d (r*w) y ≠ 1 := by
  have nz := (C.rightRoot a s.1).nonreal hu hw
  exact (C.rightGood a (s.1.2.2.lt_of_ne nz.symm) hu.le s.1).2.2

#print axioms pickUnique
end Critical
end KimPark
