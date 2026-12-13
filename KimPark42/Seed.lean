import KimPark42.Variation
import KimPark42.Poly
import KimPark42.Transfer

noncomputable section
namespace KimPark
open Finset Poly KimPark.Cycle

/-- Finite input for the equation. N is one below the coefficient sought.
    F(k) counts forests of size k. T(k) counts trees of size k. -/
structure Seed where
  F : ℕ → ℕ
  T : ℕ → ℕ
  N : ℕ
  m : ℕ
  m3 : 3 ≤ m

namespace Seed
variable (A : Seed)
def W (z y : ℂ) (i : ℕ) := if i = 1 then Complex.exp y else 1 + part A.F A.N i z
def V (r u : ℝ) (i : ℕ) := if i = 1 then Real.exp u else 1 + part A.F A.N i r
def G (j : ℕ) (z y : ℂ) := cy (A.W z y) j
def g (j : ℕ) (r u : ℝ) := cy (A.V r u) j

def P (z y : ℂ) := pack A.T A.N (A.N+1) z + z * A.G A.m z y
def D (z y : ℂ) := z * (Complex.exp y * A.G (A.m-1) z y)
def Q (z y : ℂ) := A.D z y + z * (Complex.exp y ^ 2 * A.G (A.m-2) z y)
def U (z y : ℂ) := A.D z y + 3*z * (Complex.exp y ^ 2 * A.G (A.m-2) z y) +
                          z * (Complex.exp y ^ 3 * A.G (A.m-3) z y)

def val (r u : ℝ) := pack A.T A.N (A.N+1) r + r * A.g A.m r u
def slope (r u : ℝ) := r * (Real.exp u * A.g (A.m-1) r u)
def curv (r u : ℝ) := A.slope r u + r * (Real.exp u ^ 2 * A.g (A.m-2) r u)

variable {r s u v : ℝ} {i j : ℕ}
lemma posV (hr : 0 ≤ r) (u : ℝ) (i : ℕ) : 0 ≤ A.V r u i := by
  unfold V
  split
  · exact (Real.exp_pos _).le
  · exact add_nonneg zero_le_one (Poly.pos _ _ _ hr)

lemma oneV (hr : 0 ≤ r) (hu : 0 ≤ u) (i : ℕ) : 1 ≤ A.V r u i := by
  unfold V
  split
  · exact Real.one_le_exp hu
  · exact le_add_of_nonneg_right (Poly.pos _ _ _ hr)

lemma magW (z y : ℂ) (i : ℕ) : ‖A.W z y i‖ ≤ A.V ‖z‖ y.re i := by
  unfold V W
  split
  · exact (Complex.norm_exp _).le
  · exact (norm_add_le _ _).trans (add_le_add (norm_one.le) (Poly.norm _ _ _ _))

lemma nonneg_g (hr : 0 ≤ r) (u : ℝ) (j : ℕ) : 0 ≤ A.g j r u :=
  Cycle.nonneg (fun i _ => A.posV hr u i) j

lemma magG (j : ℕ) (z y : ℂ) : ‖A.G j z y‖ ≤ A.g j ‖z‖ y.re :=
  Cycle.absBound (fun i _ => A.magW z y i) j

lemma magP (z y : ℂ) : ‖A.P z y‖ ≤ A.val ‖z‖ y.re := by
  apply (norm_add_le _ _).trans
  apply add_le_add (pack_norm _ _ _ _)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (A.magG _ _ _) (norm_nonneg _)

lemma magD (z y : ℂ) : ‖A.D z y‖ ≤ A.slope ‖z‖ y.re := by
  simp only [D,slope,norm_mul,Complex.norm_exp]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (A.magG _ _ _)
    (Real.exp_pos _).le) (norm_nonneg _)

lemma monoV (hr : 0 ≤ r) (hs : r ≤ s) (hu : u ≤ v) (i : ℕ) :
    A.V r u i ≤ A.V s v i := by
  unfold V
  split
  · exact Real.exp_monotone hu
  · exact add_le_add (le_refl _) (Poly.mono _ _ _ hr hs)

lemma monoG (hr : 0 ≤ r) (hs : r ≤ s) (hu : u ≤ v) (j : ℕ) :
    A.g j r u ≤ A.g j s v :=
  monotoneW (fun i _ => A.posV hr u i) (fun i _ => A.monoV hr hs hu i) j

lemma mono (hr : 0 ≤ r) (hs : r ≤ s) (hu : u ≤ v) :
    A.val r u ≤ A.val s v :=
  add_le_add (pack_mono _ _ _ hr hs)
    (mul_le_mul hs (A.monoG hr hs hu _) (A.nonneg_g hr _ _) (hr.trans hs))

lemma monoSlope (hr : 0 ≤ r) (hs : r ≤ s) (hu : u ≤ v) :
    A.slope r u ≤ A.slope s v :=
  mul_le_mul hs
    (mul_le_mul (Real.exp_monotone hu) (A.monoG hr hs hu _)
      (A.nonneg_g hr _ _) (Real.exp_pos _).le)
    (mul_nonneg (Real.exp_pos _).le (A.nonneg_g hr _ _)) (hr.trans hs)

lemma g_lower (hr : 0 ≤ r) (hu : 0 ≤ u) (hj : 1 ≤ j) :
    Real.exp u ≤ A.g j r u := by
  simpa [g,V] using lowerE (V:=A.V r u) (fun i _ => A.oneV hr hu i) hj

lemma low (hr : 0 ≤ r) : r*(1+u) ≤ A.val r u := by
  have lo : 1+u ≤ A.g A.m r u := by
    rcases le_total 0 u with hu|hu
    · exact (by linarith [Real.add_one_le_exp u] : 1+u ≤ Real.exp u).trans
        (A.g_lower hr hu (by have := A.m3; omega))
    rcases le_total u (-1) with h|h
    · exact le_trans (by linarith) (A.nonneg_g hr u _)
    apply Cycle.lower_neg h hu
    · simp [V]; linarith [Real.add_one_le_exp u]
    · intro i hi
      simp [V,show i ≠ 1 by omega,Poly.pos _ _ i hr]
  exact (mul_le_mul_of_nonneg_left lo hr).trans
    (le_add_of_nonneg_left (pack_pos _ _ _ hr))


lemma realG (r u : ℝ) (j : ℕ) : A.G j r u = ↑(A.g j r u) := by
  have h := Cycle.map Complex.ofRealHom (A.V r u) j
  change cy (A.W r u) j = Complex.ofRealHom (cy (A.V r u) j)
  rw [h]
  congr 1
  funext i
  by_cases h : i=1 <;> simp [W,V,h,Poly.part]

lemma realP (r u : ℝ) : A.P r u = ↑(A.val r u) := by
  simp [P,val,A.realG,pack,part]
lemma realD (r u : ℝ) : A.D r u = ↑(A.slope r u) := by
  simp [D,slope,A.realG]
lemma realQ (r u : ℝ) : A.Q r u = ↑(A.curv r u) := by
  simp [Q,curv,A.realG,A.realD]

lemma starG (j : ℕ) (z y : ℂ) : A.G j (star z) (star y) = star (A.G j z y) := by
  have h := Cycle.map (starRingEnd ℂ) (A.W z y) j
  change cy _ _ = (starRingEnd ℂ) (cy (A.W z y) j)
  rw [h]
  congr 1
  funext i
  by_cases h : i=1 <;> simp [W,part,h,Complex.exp_conj]

lemma starP (z y : ℂ) : A.P (star z) (star y) = star (A.P z y) := by
  rw [P,A.starG,P]
  simp [pack,part]
lemma starD (z y : ℂ) : A.D (star z) (star y) = star (A.D z y) := by
  rw [D,A.starG,D]
  simp [Complex.exp_conj]

lemma origin (y : ℂ) : A.P 0 y = 0 := by simp [P,pack_zero]
lemma zero : A.val 0 0 = 0 := by
  simpa using (A.realP 0 0).symm.trans (A.origin _)

lemma project (r : ℝ) (y : ℂ) : r*(A.G A.m r y).im = (A.P r y).im := by
  have h : pack A.T A.N (A.N+1) (r:ℂ) = ↑(pack A.T A.N (A.N+1) r) := by
    simp [pack,part]
  rw [P,h,Complex.add_im,Complex.ofReal_im,Complex.im_ofReal_mul,zero_add]

lemma smoothG (j : ℕ) : ContDiff ℂ 1 (Function.uncurry (A.G j)) := by
  apply Cycle.smooth (W:=fun t : ℂ × ℂ => A.W t.1 t.2)
  intro i _
  unfold W
  by_cases h : i = 1
  · simp only [ite_eq_left h]
    fun_prop
  · simp only [ite_eq_right h,part]
    fun_prop

lemma smoothP : ContDiff ℂ 1 (Function.uncurry A.P) := by
  change ContDiff ℂ 1 (fun t : ℂ × ℂ => pack A.T A.N (A.N+1) t.1 +
    t.1 * (Function.uncurry (A.G A.m)) t)
  apply ContDiff.add _ (contDiff_fst.mul (A.smoothG A.m))
  unfold pack part
  fun_prop

lemma dyG (z y : ℂ) (hj : 1 ≤ j) : HasDerivAt (A.G j z)
    (Complex.exp y * A.G (j-1) z y) y := by
  let E (i : ℕ) := if i = 1 then Complex.exp y else 0
  have h : ∀ i, 1 ≤ i → HasDerivAt (fun t => A.W z t i) (E i) y := by
    intro i _
    by_cases b : i = 1
    · simpa [W,E,b] using Complex.hasDerivAt_exp y
    · simp only [W,E,ite_eq_right b]
      exact hasDerivAt_const _ _
  have s := Cycle.derivative (W:=A.W z) h j
  have eq : dcy (A.W z y) E j = Complex.exp y * A.G (j-1) z y := by
    unfold dcy
    rw [sum_eq_single_of_mem 1 (mem_Icc.mpr ⟨le_refl _, hj⟩)]
    · simp [E,G]
    · intro b _ hb; simp [E,hb]
  rw [eq] at s
  exact s

lemma dyP (z y : ℂ) : HasDerivAt (A.P z) (A.D z y) y :=
  ((A.dyG z y (show 1 ≤ A.m by have := A.m3; omega)).const_mul z).const_add _

lemma dyD (z y : ℂ) : HasDerivAt (A.D z) (A.Q z y) y := by
  have m := A.m3
  have h := (((Complex.hasDerivAt_exp y).mul (A.dyG (j:=A.m-1) z y (by omega))).const_mul z)
  convert h using 1
  · rfl
  unfold Q D
  rw [show A.m-1-1 = A.m-2 by omega]
  ring

lemma dyQ (z y : ℂ) : HasDerivAt (A.Q z) (A.U z y) y := by
  have m := A.m3
  have h := (A.dyD z y).add ((((Complex.hasDerivAt_exp y).pow 2).mul
    (A.dyG (j:=A.m-2) z y (by omega))).const_mul z)
  convert h using 1
  · rfl
  unfold U Q
  rw [show A.m-2-1 = A.m-3 by omega]
  simp only [Pi.pow_apply]
  push_cast
  ring
#print axioms dyQ
#print axioms smoothP
end Seed
end KimPark
