import KimPark42.Recurrence

/- Arithmetic checked by definitional reduction. A field contains 4608
bits. Products may spill beyond degree 1023, but no carry may move from
any lower degree to the next one. PackedProof proves this and the
equivalence with the division-free specification. -/
namespace KimPark.Fast

noncomputable section
def bits := 4608
def radix := (2:Nat)^bits
def order := (2:Nat)^(bits*1024)

def block (r : Nat) (f : Nat → Nat) : Nat → Nat → Nat :=
  Nat.rec (motive:=fun _ => Nat → Nat)
    (fun t => if t*r ≤ 1023 then f t else 0)
    (fun k low t => if t*r ≤ 1023 then
      low t + (low (t+2^k) <<< (bits*(2^k*r))) else 0)

def serial (r : Nat) (f : Nat → Nat) := block r f 10 0
def packed (f : Nat → Nat) := serial 1 f
def scaled (f : Nat → Nat) (n : Nat) := n*f n
def step (f : Nat → Nat) (i : Nat) := serial i (scaled f)

def sPos (g : Nat → Nat) : Nat → Nat := Nat.rec 0 fun j s => s + g (j+1)

def divisorPack (f : Nat → Nat) : Nat :=
  sPos (step f) 31 + sPos (fun k => serial k (fun i => if 31 < i then k*f k else 0)) 31

def reduce (a : Nat) := a &&& (order-1)

def forestTest (A : Rec.Model) (m : Nat) :=
  reduce (packed (scaled A.f)) ==
  reduce (divisorPack (fun k => A.h m (k-1)) * packed A.f)

def groupsTest (A : Rec.Model) (m j : Nat) :=
  reduce (packed (scaled (A.h j))) ==
    reduce (if m = 0 then divisorPack A.f * packed (A.h 0)
      else sPos (fun i => step A.f i * packed (A.h (j-i))) j)


def limit := (2:Nat)^2240

def every (n : Nat) (p : Nat → Bool) :=
  Nat.rec (motive:=fun _ => Bool) (p 0) (fun k b => b && p (k+1)) n

def fit (a : Nat → Nat) := (a 0 == 1) && every 1023 (fun k => a k < limit)

def initial (A : Rec.Model) (m : Nat) :=
  fit A.f && every m (fun j => fit (A.h j))

def allGroups (A : Rec.Model) (m : Nat) :=
  every m (fun j => groupsTest A m j)

def separation (A B : Rec.Model) (a b : Nat) :=
  every 1023 (fun k => (B.h b k < 3*A.f k) && (k < 11 || 2*B.f k < A.h a k))

end
end KimPark.Fast
