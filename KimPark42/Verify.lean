import KimPark42.Recurrence

namespace KimPark.Rec

/- Table generation is untrusted. Rows.lean checks the arithmetic
   using certificates proved sound in PackedProof.lean. -/
abbrev Row := Array Nat

def exactQuot (a b : Nat) : Option Nat :=
  if b ≠ 0 ∧ a % b = 0 then some (a / b) else none

def initial (N : Nat) : Row := (Array.replicate (N+1) 0).set! 0 1

def addMultiples (r : Row) (n term N : Nat) : Row := Id.run do
  let mut a := r
  for i in [1:N/n+1] do
    let j := i*n
    a := a.set! j (a[j]! + term)
  return a

def eulerCoeff (a b : Row) (n : Nat) : Nat := Id.run do
  let mut s := 0
  for i in [1:n+1] do
    s := s + a[n-i]! * b[i]!
  return s

def counts (m N : Nat) : Option (Row × Array Row) := do
  let mut f := initial N
  let mut rows := Array.replicate (m+1) (initial N)
  let mut r := Array.replicate (N+1) 0
  let mut s := Array.replicate (N+1) 0
  for n in [1:N+1] do
    r := addMultiples r n (n * rows[m]![n-1]!) N
    let v ← exactQuot (eulerCoeff f r n) n
    f := f.set! n v
    if m == 0 then
      s := addMultiples s n (n*v) N
      let u ← exactQuot (eulerCoeff rows[0]! s n) n
      rows := rows.modify 0 (fun a => a.set! n u)
    else
      rows := rows.modify 1 (fun a => a.set! n v)
      for j in [2:m+1] do
        let mut total := 0
        for i in [1:j+1] do
          let a := rows[j-i]!
          for k in [0:n/i+1] do
            total := total + f[k]! * a[n-i*k]!
        let u ← exactQuot total j
        rows := rows.modify j (fun a => a.set! n u)
  return (f, rows)

end KimPark.Rec
