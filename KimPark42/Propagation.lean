import KimPark42.Kernel
import Mathlib.Analysis.Calculus.ImplicitContDiff

noncomputable section
namespace KimPark
open Filter Topology Set Complex

def Kernel.Smooth (K : Kernel) := ContDiff ℂ 1 (Function.uncurry K.p)

variable {K : Kernel} {z y : ℂ}

lemma Kernel.chart (hs : K.Smooth) (fix : K.p z y = y) (simple : K.d z y ≠ 1) :
    ∃ g : ℂ → ℂ, g z = y ∧ DifferentiableAt ℂ g z ∧
      (∀ᶠ t in 𝓝 z, K.p t (g t) = g t) ∧
      ∀ᶠ v : ℂ × ℂ in 𝓝 (z,y), K.p v.1 v.2 = v.2 ↔ g v.1 = v.2 := by
  let f : ℂ × ℂ → ℂ := fun p => K.p p.1 p.2 - p.2
  have hf : ContDiffAt ℂ 1 f (z,y) :=
    (show ContDiff ℂ 1 (Function.uncurry K.p) from hs).contDiffAt.sub contDiffAt_snd
  have hd : HasFDerivAt f (fderiv ℂ f (z,y)) (z,y) :=
    (hf.differentiableAt (by norm_num)).hasFDerivAt
  have hcomp := hd.comp y (hasFDerivAt_prodMk_right (𝕜:=ℂ) z y)
  have hdiff := ((K.deriv z y).sub (hasDerivAt_id' y)).hasFDerivAt
  have nz := sub_ne_zero.mpr simple
  let c := K.d z y - 1
  let A : ℂ ≃L[ℂ] ℂ := {
    toFun := fun x => c*x
    invFun := fun x => c⁻¹*x
    left_inv := fun x => inv_mul_cancel_left₀ nz x
    right_inv := fun x => mul_inv_cancel_left₀ nz x
    map_add' := fun x y => mul_add c x y
    map_smul' := fun a b => by simp [smul_eq_mul]; ring
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop
  }
  have hi : (fderiv ℂ f (z,y) ∘L ContinuousLinearMap.inr ℂ ℂ ℂ).IsInvertible := by
    refine ⟨A, ?_⟩
    rw [hcomp.unique hdiff]
    exact ContinuousLinearMap.ext_ring (by simp [A,c])
  have ne : (1 : WithTop ℕ∞) ≠ 0 := by norm_num
  refine ⟨hf.implicitFunction ne hi,hf.implicitFunction_apply_self ne hi,
    (hf.contDiffAt_implicitFunction ne hi).differentiableAt (by norm_num), ?_, ?_⟩
  · simpa [f,fix,sub_eq_zero] using hf.eventually_apply_implicitFunction ne hi
  · simpa [f,fix,sub_eq_zero] using hf.eventually_apply_eq_iff_implicitFunction ne hi

#print axioms Kernel.chart

def Kernel.Sol (K : Kernel) (D : Set ℂ) (z y : ℂ) := K.p z y = y ∧ y ∈ D

variable {D : Set ℂ}

lemma Kernel.tube (K : Kernel) (hD : IsClosed D) {U : Set ℂ} (op : IsOpen U)
    (all : ∀ y, K.Sol D z y → y ∈ U) :
    ∀ᶠ t in 𝓝 z, ∀ y, K.Sol D t y → ‖y‖ ≤ 1 → y ∈ U := by
  let R : Set (ℂ × ℂ) := {v | K.p v.1 v.2 ≠ v.2 ∨ v.2 ∉ D ∨ v.2 ∈ U}
  have o : IsOpen R :=
    (isOpen_ne_fun K.hol.continuous continuous_snd).union
      ((hD.isOpen_compl.preimage continuous_snd).union (op.preimage continuous_snd))
  have inc : ({z} : Set ℂ) ×ˢ Metric.closedBall (0:ℂ) 1 ⊆ R := by
    rintro ⟨w,y⟩ ⟨(rfl : w=z),_⟩
    change K.p _ _ ≠ _ ∨ _ ∉ D ∨ _ ∈ U
    by_cases h : K.p w y = y
    · by_cases hy : y ∈ D
      · exact Or.inr (Or.inr (all y ⟨h,hy⟩))
      exact Or.inr (Or.inl hy)
    exact Or.inl h
  obtain ⟨s,t,os,_,a,b,c⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_closedBall _ _) o inc
  filter_upwards [os.mem_nhds (a (mem_singleton z))] with v hv y h hy
  have m : (v,y) ∈ R := c ⟨hv,b (by simpa using hy : y ∈ Metric.closedBall (0:ℂ) 1)⟩
  exact (m.resolve_left (not_not.mpr h.1)).resolve_left (not_not.mpr h.2)

lemma Kernel.persist (hs : K.Smooth) (sol : K.Sol D z y)
    (openD : D ∈ 𝓝 y) (simple : K.d z y ≠ 1) :
    ∃ g : ℂ → ℂ, g z = y ∧ ContinuousAt g z ∧
      (∀ᶠ t in 𝓝 z, K.Sol D t (g t)) ∧
      ∃ U ∈ 𝓝 y, ∀ᶠ t in 𝓝 z, ∀ v ∈ U, K.Sol D t v → g t = v := by
  obtain ⟨g,rfl,hg,h1,h2⟩ := Kernel.chart hs sol.1 simple
  refine ⟨g,rfl,hg.continuousAt,h1.and (hg.continuousAt.eventually openD),?_⟩
  rw [nhds_prod_eq, Filter.eventually_prod_iff] at h2
  obtain ⟨P,p,Q,q,r⟩ := h2
  refine ⟨{x | Q x},q,?_⟩
  filter_upwards [p] with t ht v hv h
  exact (r ht hv).mp h.1


lemma Kernel.stable (hs : K.Smooth) (hD : IsClosed D)
    (good : ∀ y, K.Sol D z y → D ∈ 𝓝 y ∧ K.d z y ≠ 1) :
    ∀ᶠ t in 𝓝 z, (∀ v, K.Sol D t v → ‖v‖ ≤ 1) →
      ((∃! y, K.Sol D z y) ↔ (∃! v, K.Sol D t v)) := by
  by_cases ex : ∃ y, K.Sol D z y
  · obtain ⟨a,ha⟩ := ex
    obtain ⟨g,hg,cg,pg,V,hV,uv⟩ := Kernel.persist hs ha (good a ha).1 (good a ha).2
    by_cases unique : ∀ y, K.Sol D z y → y = a
    · have b := K.tube hD isOpen_interior (U:=interior V) (z:=z)
        (fun y hy => (unique y hy).symm ▸ mem_interior_iff_mem_nhds.mpr hV)
      filter_upwards [pg,uv,b] with t h1 h2 h3 bound
      have e : ∃! v, K.Sol D t v :=
        ⟨g t,h1,fun v hv => (h2 v (interior_subset (h3 v hv (bound v hv))) hv).symm⟩
      exact iff_of_true ⟨a,ha,unique⟩ e
    push Not at unique
    obtain ⟨b,hb,hne⟩ := unique
    obtain ⟨f,hf,cf,pf,_⟩ := Kernel.persist hs hb (good b hb).1 (good b hb).2
    have hfg : ∀ᶠ t in 𝓝 z, f t ≠ g t :=
      (isOpen_ne_fun continuous_fst continuous_snd).eventually_mem
        (s:=_ ) (x:=(f z,g z)) (by simpa [hf,hg] using hne) |>.filter_mono
          (cf.prodMk_nhds cg)
    filter_upwards [pg,pf,hfg] with t h1 h2 h3 _
    exact iff_of_false (fun e => hne (e.unique hb ha)) (fun e => h3 (e.unique h2 h1))
  have b := K.tube hD isOpen_empty (z:=z) (fun y hy => (ex ⟨y,hy⟩).elim)
  filter_upwards [b] with t ht bound
  exact iff_of_false (fun e => ex e.exists) (fun e =>
    e.exists.elim (fun v hv => ht v hv (bound v hv)))

lemma Kernel.propagate {X : Type*} [TopologicalSpace X] {S : Set X} {z : X → ℂ}
    (hs : K.Smooth) (hD : IsClosed D) (conn : IsPreconnected S) (hz : ContinuousOn z S)
    (good : ∀ x ∈ S, ∀ y, K.Sol D (z x) y → ‖y‖ ≤ 1 ∧ D ∈ 𝓝 y ∧ K.d (z x) y ≠ 1)
    {x₀ : X} (base : x₀ ∈ S) (start : ∃! y, K.Sol D (z x₀) y) :
    ∀ x ∈ S, ∃! y, K.Sol D (z x) y := by
  let P := fun x => ∃! y, K.Sol D (z x) y
  have localIff : ∀ x ∈ S, ∀ᶠ t in 𝓝[S] x, P x ↔ P t := by
    intro x hx
    have e := Kernel.stable (z:=z x) hs hD (fun y hy => (good x hx y hy).2)
    filter_upwards [(hz x hx).eventually e, self_mem_nhdsWithin] with t ht h
    exact ht fun v hv => (good t h v hv).1
  intro x hx
  exact (conn.induction₂ (fun a b => P a ↔ P b) localIff
    (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm) base hx).mp start

#print axioms Kernel.propagate


lemma Kernel.solContinuous {X : Type*} {F : Filter X}
    {v w : X → ℂ} (K : Kernel) (hD : IsClosed D)
    (ht : Tendsto v F (𝓝 z)) (h : ∀ᶠ i in F, K.Sol D (v i) (w i) ∧ ‖w i‖ ≤ 1)
    (unique : ∀ u, K.Sol D z u → u = y) : Tendsto w F (𝓝 y) := by
  apply tendsto_nhds.mpr
  intro U op hy
  have all : ∀ u, K.Sol D z u → u ∈ U := fun u hu => (unique u hu).symm ▸ hy
  filter_upwards [h,ht.eventually (K.tube hD op all)] with i hi hq
  exact hq (w i) hi.1 hi.2

lemma Kernel.solExists {X : Type*} {F : Filter X} [F.NeBot] {v : X → ℂ}
    (K : Kernel) (hD : IsClosed D) (ht : Tendsto v F (𝓝 z))
    (h : ∀ᶠ i in F, ∃ u, K.Sol D (v i) u ∧ ‖u‖ ≤ 1) :
    ∃ u, K.Sol D z u := by
  by_contra bad
  have b := K.tube hD isOpen_empty (z:=z) (fun u hu => (bad ⟨u,hu⟩).elim)
  obtain ⟨i,⟨u,hu,hb⟩,hi⟩ := (h.and (ht.eventually b)).exists
  exact hi u hu hb

lemma Kernel.solUnique {X : Type*} {F : Filter X} [F.NeBot] {v : X → ℂ}
    (hs : K.Smooth) (ht : Tendsto v F (𝓝 z))
    (h : ∀ᶠ i in F, ∃! u, K.Sol D (v i) u)
    (good : ∀ u, K.Sol D z u → D ∈ 𝓝 u ∧ K.d z u ≠ 1) :
    ∀ a b, K.Sol D z a → K.Sol D z b → a = b := by
  intro a b ha hb
  obtain ⟨g,hg,cg,pg,_⟩ := Kernel.persist hs ha (good a ha).1 (good a ha).2
  obtain ⟨f,hf,cf,pf,_⟩ := Kernel.persist hs hb (good b hb).1 (good b hb).2
  have eq : g ∘ v =ᶠ[F] f ∘ v := by
    filter_upwards [h,ht.eventually pg,ht.eventually pf] with i hi h1 h2
    exact hi.unique h1 h2
  rw [← hg, ← hf]
  exact tendsto_nhds_unique (cg.tendsto.comp ht) ((cf.tendsto.comp ht).congr' eq.symm)

lemma Kernel.solDiff {S : Set ℂ} {v w : ℂ → ℂ} {x : ℂ} (hs : K.Smooth) (hx : x ∈ S)
    (dv : DifferentiableWithinAt ℂ v S x) (cw : ContinuousWithinAt w S x)
    (eq : ∀ u ∈ S, K.p (v u) (w u) = w u)
    (simplicity : K.d (v x) (w x) ≠ 1) : DifferentiableWithinAt ℂ w S x := by
  obtain ⟨g,hg,dg,_,hg'⟩ := Kernel.chart hs (eq x hx) simplicity
  have cv := dv.continuousWithinAt
  refine (dg.comp_differentiableWithinAt x dv).congr_of_eventuallyEq ?_ hg.symm
  filter_upwards [((cv.prodMk_nhds cw).eventually hg'),self_mem_nhdsWithin] with t ht h
  exact (ht.mp (eq t h)).symm

end KimPark
