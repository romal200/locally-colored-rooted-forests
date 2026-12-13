import KimPark42.Radial
import KimPark42.Shore

noncomputable section
namespace KimPark
open Set Filter Topology Complex
open Rect (width period)

def box : Set ℂ := Icc (-2) width ×ℂ Icc 0 period
def inside : Set ℂ := Ioo (-2) width ×ℂ Ioo 0 period

def phase (z : ℂ) := exp (z.im * I)

lemma phaseUnit (z : ℂ) : ‖phase z‖ = 1 := norm_exp_ofReal_mul_I _

lemma phasePos {z : ℂ} (l : 0 < z.im) (h : z.im < Real.pi) : 0 < (phase z).im := by
  rw [phase, exp_ofReal_mul_I_im]
  exact Real.sin_pos_of_pos_of_lt_pi l h

lemma phaseNeg {z : ℂ} (l : Real.pi < z.im) (h : z.im < period) :
    0 < (star (phase z)).im := by
  have a := Real.sin_pos_of_pos_of_lt_pi
    (show 0 < z.im - Real.pi by linarith)
    (show z.im-Real.pi < Real.pi by unfold period at h; linarith)
  simpa [phase,Real.sin_sub_pi] using a

lemma phaseZero {z : ℂ} (l : z.im = 0) : phase z = 1 := by simp [phase,l]
lemma phaseEnd {z : ℂ} (l : z.im = period) : phase z = 1 := by
  simp [phase,l,period,exp_two_pi_mul_I]

lemma offMid {z : ℂ} (h : ‖phase z-1‖ ≤ 0.5) : z.im ≠ Real.pi := by
  intro e
  rw [phase,e,exp_pi_mul_I,show (-1:ℂ)-1 = -(2:ℂ) by ring,norm_neg] at h
  norm_num at h

lemma mirror (w : ℂ) : ‖star w - 1‖ = ‖w-1‖ := by
  rw [← norm_star (w-1), star_sub, star_one]

namespace Critical

variable {K : Kernel} (C : Critical K) {z y : ℂ}

def rad (z : ℂ) : ℝ := C.r * Real.exp z.re
def point (z : ℂ) : ℂ := C.r * exp z

lemma pointEq (z : ℂ) : C.point z = C.rad z * phase z := by
  unfold point rad phase
  rw [ofReal_mul,ofReal_exp,mul_assoc,← Complex.exp_add, re_add_im]

lemma range (h : z ∈ box) : Polar C (C.rad z) (phase z) := by
  have hr := C.rp
  refine ⟨mul_pos hr (Real.exp_pos _),?_,phaseUnit _⟩
  have b := (Real.exp_monotone h.1.2).trans_eq Rect.ew
  unfold rad
  linarith [mul_le_mul_of_nonneg_left b hr.le,C.rhi]

lemma reflection (h : z ∈ box) : Polar C (C.rad z) (star (phase z)) :=
  ⟨(C.range h).positive,(C.range h).outer,by rw [norm_star,phaseUnit]⟩

def region (z : ℂ) : Set ℂ := {y |
  (0.5 ≤ ‖phase z-1‖ ∧ y ∈ C.left) ∨
  (‖phase z-1‖ ≤ 0.5 ∧ (C.r ≤ C.rad z ∨ y ∈ C.left) ∧
    ((z.im ≤ Real.pi ∧ y ∈ C.right) ∨ (Real.pi ≤ z.im ∧ star y ∈ C.right)))}

def ValidAt (z y : ℂ) : Prop := K.Sol (C.region z) (C.point z) y

lemma closedGraph : IsClosed {p : ℂ × ℂ | C.ValidAt p.1 p.2} := by
  have c : Continuous (fun p : ℂ × ℂ => ‖phase p.1 - 1‖) := by unfold phase; fun_prop
  have l := C.leftClosed.preimage (continuous_snd (X:=ℂ))
  have r := C.rightClosed.preimage (continuous_snd (X:=ℂ))
  have s := C.rightClosed.preimage (continuous_snd (X:=ℂ)).star
  have e := continuous_im.comp (continuous_fst (Y:=ℂ))
  have d : Continuous (fun p : ℂ × ℂ => C.rad p.1) := by unfold rad; fun_prop
  have j : Continuous (fun p : ℂ × ℂ => (C.point p.1,p.2)) := by unfold point; fun_prop
  exact (isClosed_eq (K.hol.continuous.comp j) continuous_snd).inter
    (((isClosed_le continuous_const c).inter l).union
      ((isClosed_le c continuous_const).inter
        (((isClosed_le continuous_const d).union l).inter
          (((isClosed_le e continuous_const).inter r).union
            ((isClosed_le continuous_const e).inter s)))))

lemma fixed (h : C.ValidAt z y) : K.p (C.rad z * phase z) y = y := by
  rw [← C.pointEq]
  exact h.1

lemma reflected {r : ℝ} {w : ℂ} (h : K.p (r*w) y = y) :
    K.p (r*star w) (star y) = star y := by
  have e := K.star (r*w) y
  rw [h] at e
  simpa [mul_comm] using e

lemma capValid (s : C.ValidAt z y) : y.re ≤ C.l + 0.05 := by
  rcases s.2 with ⟨_,h⟩|⟨_,_,e⟩
  · exact (show y.re ≤ C.l from h).trans (by linarith)
  rcases e with ⟨_,h⟩|⟨_,h⟩
  · exact h.1
  simpa using h.1

lemma rootValid (h : z ∈ box) (s : C.ValidAt z y) :
    Root C (C.rad z) (phase z) y :=
  ⟨C.range h,C.fixed s,C.capValid s⟩

lemma solLeft (h : z ∈ box) (s : C.ValidAt z y) (hd : 0.5 ≤ ‖phase z-1‖) :
    K.Sol C.left (C.rad z * phase z) y := by
  refine ⟨C.fixed s,?_⟩
  have b := C.rootValid h s
  have ub : y.re < C.l-0.03 := by
    by_contra! u
    exact hd.not_gt (Near.sector ⟨b,u⟩)
  exact (show y.re ≤ C.l by linarith)


lemma picks (s : C.ValidAt z y) (d : ‖phase z-1‖ < 0.5) (t : z.im < Real.pi) :
    C.Pick (C.rad z) (phase z) y := by
  obtain ⟨_,b,c⟩ := s.2.resolve_left (fun h => d.not_ge h.1)
  exact ⟨⟨C.fixed s,(c.resolve_right (fun h => t.not_ge h.1)).2⟩,b⟩

lemma picksStar (s : C.ValidAt z y) (d : ‖phase z-1‖ < 0.5) (t : Real.pi < z.im) :
    C.Pick (C.rad z) (star (phase z)) (star y) := by
  obtain ⟨_,b,c⟩ := s.2.resolve_left (fun h => d.not_ge h.1)
  exact ⟨⟨reflected (C.fixed s),(c.resolve_left (fun h => t.not_ge h.1)).2⟩,
    by simpa [left] using b⟩

lemma unique (hs : K.Smooth) (h : z ∈ box) : ∃! y, C.ValidAt z y := by
  by_cases d : 0.5 ≤ ‖phase z-1‖
  · have a := C.leftUnique hs (C.range h) d
    obtain ⟨y,hy⟩ := a.exists
    exact ⟨y,⟨by rw [C.pointEq]; exact hy.1,Or.inl ⟨d,hy.2⟩⟩,
      fun _ s => a.unique (C.solLeft h s d) hy⟩
  have hd := lt_of_not_ge d
  rcases lt_or_gt_of_ne (offMid hd.le) with t|t
  · have wh : 0 < (phase z).im ∨ phase z = 1 :=
      h.2.1.eq_or_lt.elim (fun e => Or.inr (phaseZero e.symm)) (fun a => Or.inl (phasePos a t))
    have a := C.pickUnique hs (C.range h) hd.le wh
    obtain ⟨y,hy⟩ := a.exists
    exact ⟨y,⟨by rw [C.pointEq]; exact hy.1.1,Or.inr ⟨hd.le,hy.2,Or.inl ⟨t.le,hy.1.2⟩⟩⟩,
      fun _ s => a.unique (C.picks s hd t) hy⟩
  · have wh : 0 < (star (phase z)).im ∨ star (phase z) = 1 :=
      h.2.2.eq_or_lt.elim (fun e => Or.inr (by rw [phaseEnd e,star_one]))
        (fun a => Or.inl (phaseNeg t a))
    have a := C.pickUnique hs (C.reflection h) (by rw [mirror]; exact hd.le) wh
    obtain ⟨y,hy⟩ := a.exists
    refine ⟨star y,⟨?_,Or.inr ⟨hd.le,?_,Or.inr ⟨t.le,by rw [star_star]; exact hy.1.2⟩⟩⟩,?_⟩
    · rw [C.pointEq]
      simpa only [star_star] using reflected hy.1.1
    · simpa [left] using hy.2
    · intro v hv
      exact (star_star v).symm.trans (congrArg star (a.unique (C.picksStar hv hd t) hy))

open scoped Classical in
def branch (hs : K.Smooth) (z : ℂ) :=
  if h : z ∈ box then (C.unique hs h).choose else 0

lemma valid (hs : K.Smooth) (h : z ∈ box) : C.ValidAt z (C.branch hs z) := by
  rw [branch,dite_eq_left h]
  exact (C.unique hs h).choose_spec.1

lemma continuousBranch (hs : K.Smooth) : ContinuousOn (C.branch hs) box := by
  intro x hx
  apply tendsto_nhds.mpr
  intro U o h
  let B := Metric.closedBall (0:ℂ) 1
  let R := {p : ℂ × ℂ | ¬ C.ValidAt p.1 p.2 ∨ p.2 ∈ U}
  have op : IsOpen R := C.closedGraph.isOpen_compl.union (o.preimage continuous_snd)
  have inc : ({x} : Set ℂ) ×ˢ B ⊆ R := by
    rintro ⟨w,y⟩ ⟨(rfl : w=x),_⟩
    by_cases q : C.ValidAt w y
    · exact Or.inr (show y ∈ U by rw [(C.unique hs hx).unique q (C.valid hs hx)]; exact h)
    exact Or.inl q
  obtain ⟨s,t,os,_,a,b,c⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_closedBall _ _) op inc
  filter_upwards [mem_nhdsWithin_of_mem_nhds (os.mem_nhds (a (mem_singleton x))),
    self_mem_nhdsWithin] with z hz hb
  have p := C.valid hs hb
  have q : ‖C.branch hs z‖ ≤ 1 := (C.rootValid hb p).bound.trans (by norm_num)
  have m : (z,C.branch hs z) ∈ R := c ⟨hz,b (by simpa [B] using q)⟩
  exact m.resolve_left (not_not.mpr p)

lemma simple (hs : K.Smooth)
    (ds : ∀ z y, K.d (star z) (star y) = star (K.d z y))
    (h : z ∈ inside) :
    K.d (C.point z) (C.branch hs z) ≠ 1 := by
  have hz : z ∈ box := ⟨Ioo_subset_Icc_self h.1, Ioo_subset_Icc_self h.2⟩
  have v := C.valid hs hz
  rw [C.pointEq]
  by_cases d : 0.5 ≤ ‖phase z-1‖
  · exact (C.leftGood (C.range hz) d (C.solLeft hz v d)).2.2
  have hd := lt_of_not_ge d
  rcases lt_or_gt_of_ne (offMid hd.le) with t|t
  · exact C.pickSimple (C.range hz) hd.le (phasePos h.2.1 t) (C.picks v hd t)
  · intro eq
    have m := ds (C.rad z * phase z) (C.branch hs z)
    rw [eq,star_one,star_mul] at m
    apply C.pickSimple (C.reflection hz) (by rw [mirror]; exact hd.le)
      (phaseNeg t h.2.2) (C.picksStar v hd t)
    simpa [mul_comm] using m

lemma diffBranch (hs : K.Smooth)
    (ds : ∀ z y, K.d (star z) (star y) = star (K.d z y)) :
    DifferentiableOn ℂ (C.branch hs) inside := by
  have s : inside ⊆ box :=
    fun _ h => ⟨Ioo_subset_Icc_self h.1,Ioo_subset_Icc_self h.2⟩
  intro x hx
  have df : Differentiable ℂ C.point := (differentiable_const (C.r:ℂ)).mul Complex.differentiable_exp
  exact Kernel.solDiff (v:=C.point) (w:=C.branch hs) hs hx (df.differentiableOn x hx)
    ((C.continuousBranch hs).mono s x hx)
    (fun _ h => (C.valid hs (s h)).1) (C.simple hs ds hx)

#print axioms diffBranch

lemma pointNorm (z : ℂ) : ‖C.point z‖ = C.rad z := by
  simp [point,rad,abs_of_pos C.rp,Complex.norm_exp]

lemma radSmall {z : ℂ} (h : z.re < 0) : C.rad z < C.r := by
  have e := Real.exp_lt_one_iff.mpr h
  exact mul_lt_of_lt_one_right C.rp e

lemma start (hs : K.Smooth) (h : z ∈ box) (lt : z.re < 0) :
    C.branch hs z = C.germ hs (C.point z) := by
  have le : ‖C.point z‖ < C.r := by rw [C.pointNorm]; exact C.radSmall lt
  have b := C.valid hs h
  apply (C.innerExists hs le).unique _ (C.germSol hs le)
  refine ⟨b.1,?_⟩
  rcases b.2 with e|e
  · exact e.2
  · exact e.2.1.resolve_left (C.radSmall lt).not_ge

lemma onCut {t : ℝ} (h : t ∈ Icc (-2) width) : (t:ℂ) ∈ box :=
  ⟨by simpa using h,by simp [period,Real.pi_pos.le]⟩

lemma onCut' {t : ℝ} (h : t ∈ Icc (-2) width) : ((t:ℂ)+period*I) ∈ box := by
  have hp : 0 ≤ period := by unfold period; positivity
  exact ⟨by simpa using h, by simp [hp]⟩

lemma realPoint (t : ℝ) : C.point t = C.rad t := by
  rw [C.pointEq,phaseZero (ofReal_im _),mul_one]

lemma realPoint' (t : ℝ) : C.point (t+period*I) = C.rad t := by
  rw [C.pointEq,phaseEnd (by simp),mul_one]
  simp [rad]

lemma realSol (hs : K.Smooth) {t : ℝ} (h : t ∈ Icc (-2) width) :
    K.Sol C.right (C.rad t) (C.branch hs t) ∧ (C.r ≤ C.rad t ∨ C.branch hs t ∈ C.left) := by
  have p := C.picks (C.valid hs (onCut h)) (by rw [phaseZero (ofReal_im _)]; norm_num)
    (by simpa using Real.pi_pos)
  simpa [Pick,phaseZero (ofReal_im t)] using p

lemma conjugate (hs : K.Smooth) {t : ℝ} (h : t ∈ Icc (-2) width) :
    C.branch hs (t+period*I) = star (C.branch hs t) := by
  obtain ⟨s,u⟩ := C.realSol hs h
  have a := onCut' h
  apply (C.unique hs a).unique (C.valid hs a)
  refine ⟨?_,Or.inr ⟨?_,?_,Or.inr ⟨?_,?_⟩⟩⟩
  · rw [C.realPoint']
    have x := K.star (C.rad t) (C.branch hs t)
    rw [s.1] at x
    simpa using x
  · rw [phaseEnd (by simp)]
    norm_num
  · simpa [rad,left] using u
  · simp [period]
    linarith [Real.pi_pos]
  · rw [star_star]
    exact s.2

lemma same (hs : K.Smooth) {t : ℝ} (h : t ∈ Icc (-2) 0) :
    C.branch hs (t+period*I) = C.branch hs t := by
  have b : t ∈ Icc (-2) width := ⟨h.1,by linarith [Rect.bw.1,h.2]⟩
  rw [C.conjugate hs b]
  have sm : (C.branch hs t).im = 0 := by
    rcases h.2.eq_or_lt with ht|ht
    · have s := (C.realSol hs b).1
      have eq : C.rad t = C.r := by simp [rad,ht]
      rw [eq] at s
      have fixed : K.Sol C.right C.r C.l :=
        ⟨by rw [K.real,C.value],show (↑C.l:ℂ).re ≤ C.l+0.05 ∧ 0 ≤ (↑C.l:ℂ).im by norm_num⟩
      rw [C.criticalUnique.unique s fixed,ofReal_im]
    · have lt : (t:ℂ).re < 0 := ht
      rw [C.start hs (onCut b) lt,C.realPoint]
      exact C.realInner hs (C.range (onCut b)).positive (C.radSmall lt)
  apply Complex.ext <;> simp [sm]

lemma cutEst (hs : K.Smooth) {t : ℝ} (h : t ∈ Ioc 0 width) :
    let y := C.branch hs t
    0 < y.im ∧ y.im ≤ 0.19 ∧ 0.55 ≤ y.re ∧ C.rad t - C.r ≤ y.im^2 := by
  have b : t ∈ Icc (-2) width := ⟨by linarith [h.1],h.2⟩
  have j := C.rootValid (onCut b) (C.valid hs (onCut b))
  rw [phaseZero (ofReal_im _)] at j
  have hR : C.r < C.rad t := lt_mul_of_one_lt_right C.rp (Real.one_lt_exp_iff.mpr h.1)
  exact j.jump hR (C.realSol hs b).1.2.2

#print axioms cutEst
end Critical
end KimPark
