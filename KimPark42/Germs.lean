import KimPark42.Bend
import KimPark42.Jet

noncomputable section
namespace KimPark.Certified
open Jet Finset Filter Topology
variable {A : Seed} (c : Certified A)

def L := c.family.c.germ c.family.smooth
def H (j : ℕ) (z : ℂ) := A.G j z (c.L z)
def F (z : ℂ) := Complex.exp (c.L z)
def E (i : ℕ) (z : ℂ) := if i = 1 then z*c.H A.m z else Poly.part A.T A.N i z
def B (i : ℕ) (z : ℂ) := A.W z (c.L z) i

lemma al : AnalyticAt ℂ c.L 0 :=
  (c.family.c.germHol c.family.smooth).analyticAt (Metric.ball_mem_nhds _ c.family.c.rp)

lemma ah (j : ℕ) : AnalyticAt ℂ (c.H j) 0 := by
  have d := ((A.smoothG j).differentiable one_ne_zero).comp_differentiableOn
    (differentiableOn_id.prodMk (c.family.c.germHol c.family.smooth))
  exact d.analyticAt (Metric.ball_mem_nhds _ c.family.c.rp)

lemma af : AnalyticAt ℂ c.F 0 := c.al.cexp

lemma ae (i : ℕ) : AnalyticAt ℂ (c.E i) 0 := by
  unfold E
  by_cases h : i = 1
  · simp only [ite_eq_left h]; exact analyticAt_id.mul (c.ah _)
  · simp only [ite_eq_right h]; exact partAnalytic _ _ _ _

lemma ab (i : ℕ) : AnalyticAt ℂ (c.B i) 0 := by
  unfold B Seed.W
  by_cases h : i = 1
  · simp only [ite_eq_left h]; exact c.af
  · simp only [ite_eq_right h]; exact analyticAt_const.add (partAnalytic _ _ _ _)

lemma solve : c.L =ᶠ[𝓝 0] fun z => A.P z (c.L z) := by
  filter_upwards [Metric.ball_mem_nhds 0 c.family.c.rp] with z hz
  have h : ‖z‖ < c.family.c.r := by simpa [Metric.mem_ball] using hz
  exact (c.family.c.germSol c.family.smooth h).1.symm

lemma l0 : c.L 0 = 0 := c.solve.self_of_nhds.trans (A.origin _)
lemma f0 : c.F 0 = 1 := by simp [F,c.l0]

lemma h0 (j : ℕ) : c.H j 0 = 1 := by
  have w (i : ℕ) (hi : 1 ≤ i) : c.B i 0 = 1 := by
    have q : Poly.part A.F A.N i (0:ℂ) = 0 := by
      apply sum_eq_zero
      intro k hk
      rw [zero_pow (Nat.mul_pos hi (mem_Icc.mp hk).1).ne',mul_zero]
    simp [B,Seed.W,c.l0,q]
  change Cycle.cy (fun i => c.B i 0) j = 1
  induction j using Nat.strongRecOn with
  | ind j ih =>
    rcases Nat.eq_zero_or_pos j with e|h
    · simp [e]
    rw [Cycle.posEq _ h,div_eq_iff (by exact_mod_cast h.ne')]
    calc
      _ = ∑ _i ∈ Icc 1 j, (1:ℂ) := sum_congr rfl fun i hi => by
        rw [w i (mem_Icc.mp hi).1,ih _ (by have := mem_Icc.mp hi; omega),one_mul]
      _ = _ := by simp

lemma logEq :
    c.L =ᶠ[𝓝 0] fun z => ∑ i ∈ Icc 1 (A.N+1), c.E i z / (i:ℂ) := by
  refine c.solve.trans (Eventually.of_forall ?_)
  intro z
  have eq : Icc 1 (A.N+1) = insert 1 (Icc 2 (A.N+1)) := by ext k; simp; omega
  dsimp only
  rw [eq,sum_insert (by simp),Seed.P,add_comm]
  congr 1
  · simp [E,H]
  · apply sum_congr rfl
    intro i hi
    have b := mem_Icc.mp hi
    simp [E,show i ≠ 1 by omega]


lemma forestEq : euler c.F =ᶠ[𝓝 0] fun z =>
    ∑ i ∈ Icc 1 (A.N+1), euler (c.E i) z / (i:ℂ) * c.F z := by
  have ed : ∀ᶠ z in 𝓝 (0:ℂ), ∀ i ∈ Icc 1 (A.N+1), AnalyticAt ℂ (c.E i) z :=
    (eventually_all_finset _).mpr fun i _ => (c.ae i).eventually_analyticAt
  filter_upwards [c.al.eventually_analyticAt,c.logEq.deriv,ed] with z hz he h
  have t := HasDerivAt.fun_sum (u:=Icc 1 (A.N+1))
    (A:=fun i z => c.E i z / (i:ℂ)) (A':=fun i => deriv (c.E i) z / (i:ℂ))
    (fun i hi => (h i hi).differentiableAt.hasDerivAt.div_const _)
  have e : deriv c.F z = c.F z * deriv c.L z := hz.differentiableAt.hasDerivAt.cexp.deriv
  unfold euler
  rw [e,he,t.deriv,Finset.mul_sum,Finset.mul_sum]
  apply sum_congr rfl
  intros; ring

lemma groupEq (j : ℕ) : euler (c.H j) =ᶠ[𝓝 0] fun z =>
    ∑ i ∈ Icc 1 j, euler (c.B i) z / (i:ℂ) * c.H (j-i) z := by
  filter_upwards [c.af.eventually_analyticAt] with z hz
  have db (i : ℕ) (_ : 1 ≤ i) : HasDerivAt (c.B i) (deriv (c.B i) z) z := by
    apply DifferentiableAt.hasDerivAt
    unfold B Seed.W
    by_cases h : i = 1
    · simp only [ite_eq_left h]; exact hz.differentiableAt
    · simp only [ite_eq_right h]
      exact differentiableAt_const _ |>.add (partAnalytic _ _ _ _).differentiableAt
  have t : deriv (c.H j) z =
      ∑ i ∈ Icc 1 j, (deriv (c.B i) z / (i:ℂ)) * c.H (j-i) z :=
    (Cycle.derivative (W:=fun t i => c.B i t) db j).deriv
  unfold euler
  rw [t,Finset.mul_sum]
  apply sum_congr rfl
  intros; ring

lemma fitsNonlinear {i n : ℕ} (h : 2 ≤ i) (hn : n ≤ A.N+1) :
    n/i ≤ A.N := by
  have := Nat.div_mul_le_self n i
  nlinarith only [this, Nat.mul_le_mul_left (n/i) h,hn]


variable {M : Rec.Model} {n j : ℕ}

lemma forestStep (hn : n ≤ A.N+1) (hT : A.T = fun k => M.h A.m (k-1))
    (hf : ∀ t, t < n → coeff c.F t = M.f t)
    (hh : ∀ t, t < n → coeff (c.H A.m) t = M.h A.m t) :
    n * coeff c.F n = (Rec.forest M A.m n : ℂ) := by
  have e (i : ℕ) (hi : 1 ≤ i) (_ : i ≤ A.N+1) : Matches (c.E i) A.T i n := by
    rcases hi.eq_or_lt with he|he
    · subst i
      apply matchesOne
      intro k hk hkn
      have q : c.E 1 = fun z => z * c.H A.m z := by funext z; simp [E]
      rw [q,shift (c.ah _) hk,hh _ (by omega),hT]
    · have q : c.E i = Poly.part A.T A.N i := by funext z; simp [E,he.ne']
      rw [q]
      exact partMatches _ hi (fitsNonlinear he hn)
  have s := convolution (b:=fun _ => M.f) (H:=fun _ => c.F) c.af c.forestEq
    (fun i _ _ => c.ae i) (fun _ _ _ => c.af) e (fun _ _ _ => hf)
  rw [min_eq_right hn,hT] at s
  exact s

lemma groupStep (hn : n ≤ A.N+1) (hF : A.F = M.f) (hj : j ≤ A.m)
    (hf : ∀ t, t ≤ n → coeff c.F t = M.f t)
    (hh : ∀ t, t < n → ∀ l ≤ A.m, coeff (c.H l) t = M.h l t) :
    n * coeff (c.H j) n = (Rec.groups M A.m j n : ℂ) := by
  have e (i : ℕ) (hi : 1 ≤ i) (_ : i ≤ j) : Matches (c.B i) M.f i n := by
    rcases hi.eq_or_lt with he|he
    · subst i
      have q : c.B 1 = c.F := by funext z; simp [B,F,Seed.W]
      rw [q]; exact matchesOne (fun t _ h => hf t h)
    · have q : c.B i = fun z => 1 + Poly.part A.F A.N i z := by funext z; simp [B,Seed.W,he.ne']
      rw [q,hF]
      exact addConstMatches 1 hi (partAnalytic _ _ _ _) (partMatches _ hi (fitsNonlinear he hn))
  have s := convolution (b:=fun i => M.h (j-i)) (H:=fun i => c.H (j-i)) (c.ah j)
    (c.groupEq j) (fun i _ _ => c.ab i) (fun _ _ _ => c.ah _) e
    (fun i _ _ t ht => hh t ht (j-i) (by omega))
  unfold Rec.groups Rec.width
  rw [ite_eq_right (show A.m ≠ 0 by have := A.m3; omega)]
  exact s


/-- Coefficients of the germ agree with the prescribed finite table even
one degree beyond the substituted polynomials. -/
theorem identify (hF : A.F = M.f) (hT : A.T = fun k => M.h A.m (k-1))
    (v : Rec.Valid M A.m (A.N+1)) :
    ∀ n ≤ A.N+1, coeff c.F n = M.f n ∧ ∀ j ≤ A.m, coeff (c.H j) n = M.h j n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    obtain ⟨f,g⟩ := v n hn
    by_cases z : n = 0
    · subst n
      simp only [ite_true] at f g
      exact ⟨by simp [c.f0,f],fun j hj => by simp [c.h0,g j hj]⟩
    simp only [ite_eq_right z] at f g
    have nz : (n:ℂ) ≠ 0 := by exact_mod_cast z
    have hf (t : ℕ) (ht : t < n) := (ih t ht (by omega)).1
    have hh (t : ℕ) (ht : t < n) := (ih t ht (by omega)).2
    have u : coeff c.F n = M.f n := by
      apply mul_left_cancel₀ nz
      rw [c.forestStep hn hT hf (fun t ht => hh t ht A.m le_rfl),← f,Nat.cast_mul]
    have q (t : ℕ) (ht : t ≤ n) : coeff c.F t = M.f t := by
      rcases ht.eq_or_lt with he|he
      · exact he.symm ▸ u
      exact hf t he
    refine ⟨u,?_⟩
    intro j hj
    apply mul_left_cancel₀ nz
    rw [c.groupStep hn hF hj q hh,← g j hj,Nat.cast_mul]

include c in
theorem transfer (hF : A.F = M.f) (hT : A.T = fun k => M.h A.m (k-1))
    (v : Rec.Valid M A.m (A.N+1)) (hn : 1024 ≤ A.N+1) :
    Rec.Desired (M.f (A.N+1)) (M.h A.m (A.N+1)) (A.N+1) := by
  have co := c.identify hF hT v (A.N+1) le_rfl
  apply c.family.large hn
  · change iteratedDeriv _ (c.H A.m) 0 = _
    rw [recover,co.2 _ le_rfl]
  · change iteratedDeriv _ c.F 0 = _
    rw [recover,co.1]

#print axioms transfer
end KimPark.Certified
