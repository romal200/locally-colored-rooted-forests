import KimPark42.Packing
import KimPark42.Verify
import Lean

namespace KimPark.Fast
open Lean
inductive Code
  | leaf (x : Nat)
  | fork (a b : Code)

def bitWidth := 2240

/-- Each leaf stores 32 coefficients in 2240-bit fields. -/
def Code.get : Code → Nat → Nat
  | .leaf x, n => (x >>> (bitWidth*n)) &&& (2^bitWidth - 1)
  | .fork a b, n => if n%2 == 0 then a.get (n/2) else b.get (n/2)

/-- An untrusted table supplier. No property of this procedure is
assumed in the proof. The theorem checks the resulting closed terms. -/
private def emit (r : Rec.Row) : Nat → Nat → Nat → Expr
  | 0, start, step => Id.run do
    let mut value : Nat := 0
    for i in [:32] do
      value := value + (r[start+step*i]! <<< (bitWidth*i))
    return mkApp (mkConst ``Code.leaf) (mkRawNatLit value)
  | d+1, start, step => mkApp2 (mkConst ``Code.fork) (emit r d start (2*step))
                        (emit r d (start+step) (2*step))

elab "dataFor% " cap:num : term => do
  let m := cap.getNat
  let some (f,h) := Rec.counts m 1023 | throwError "non-exact division"
  let mut table : Expr := mkConst ``Nat.zero
  for j in [:m+1] do
    let index := m-j
    let term := mkApp2 (mkConst ``Code.get) (emit h[index]! 5 0 1) (mkBVar 0)
    table := mkApp4 (mkConst ``cond [Level.succ Level.zero]) (mkConst ``Nat)
      (mkApp2 (mkConst ``Nat.beq) (mkBVar 1) (mkRawNatLit index)) term table
  return mkApp2 (mkConst ``Rec.Model.mk)
    (mkApp (mkConst ``Code.get) (emit f 5 0 1))
    (mkLambda `j .default (mkConst ``Nat) (mkLambda `n .default (mkConst ``Nat) table))

end KimPark.Fast
