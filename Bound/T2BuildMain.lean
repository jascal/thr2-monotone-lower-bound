import Bound.T2Build11
/-! Differential-test driver (not part of the proofs). Reads lines "n q1 q2 ..." on stdin and prints, per line,
    `CASE n q.. | size <gates> | Gs <Gs n Q> <G n Q> <Garith n Q> used <usedList n Q> | out <wire> | tt <ok/bad/skip> | <op l r>;...` with gates oldest first.
    Run: `LEAN_PATH=build lean --run Bound/T2BuildMain.lean < cases.txt`. -/
open T2Build Thr2

def evalOut (n : Nat) (gs : Array Gt) (o : Nat) (mask : Nat) : Bool := Id.run do
  let mut vals : Array Bool := Array.mkEmpty (n + gs.size)
  for i in [0:n] do vals := vals.push (mask.testBit i)
  for g in gs do vals := vals.push (bop g.op vals[g.l]! vals[g.r]!)
  return vals[o]!

def popc (n mask : Nat) : Nat := Id.run do
  let mut c := 0
  for i in [0:n] do if mask.testBit i then c := c + 1
  return c

def ttOk (n : Nat) (gs : Array Gt) (o : Nat) : Bool := Id.run do
  let mut ok := true
  for mask in [0:2^n] do
    if evalOut n gs o mask != decide (2 ≤ popc n mask) then ok := false
  return ok

/-- the natural numbers written in a line (any non-digit separates) -/
def nums (s : String) : List Nat :=
  let (acc, cur) := s.toList.foldl (fun (st : List Nat × Option Nat) ch =>
    if ch.isDigit then (st.1, some (st.2.getD 0 * 10 + (ch.toNat - '0'.toNat)))
    else match st.2 with
      | some v => (v :: st.1, none)
      | none => st) ([], none)
  (match cur with | some v => v :: acc | none => acc).reverse

partial def loop (h : IO.FS.Stream) : IO Unit := do
  let line ← h.getLine
  if line.isEmpty then return
  match nums line with
  | [] => loop h
  | n :: Q =>
    let r := build n Q
    let gs := r.2.reverse.toArray
    let tt := if n ≤ 12 then (if ttOk n gs r.1 then "ok" else "bad") else "skip"
    let body := String.intercalate ";" (gs.toList.map fun g =>
      s!"{if g.op == Op.and then "&" else "|"} {g.l} {g.r}")
    IO.println s!"CASE {n} {" ".intercalate (Q.map toString)} | size {gs.size} | Gs {Gs n Q} {G n Q} {Garith n Q} used {" ".intercalate ((usedList n Q).map toString)} | out {r.1} | tt {tt} | {body}"
    loop h

def main : IO Unit := do loop (← IO.getStdin)
