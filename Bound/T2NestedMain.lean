import Bound.T2Nested3
/-! Differential-test driver for the nested emitter (not part of the proofs).
    Input lines: `n | m f code args | m f code args | ...` with code 0 = chain, 1 = peel, 2 = grid k (args: k),
    3 = multi Q (args: the part sizes); sizes not listed use chain.
    Output per line: `CASE n | size <gates> | Nc <Nc ch n false> | out <wire> | tt <ok/bad/skip> | <op l r>;...`
    (gates oldest first). Run: `LEAN_PATH=build lean --run Bound/T2NestedMain.lean < cases.txt`. -/
open T2Build Thr2

def evalOutN (n : Nat) (gs : Array Gt) (o : Nat) (mask : Nat) : Bool := Id.run do
  let mut vals : Array Bool := Array.mkEmpty (n + gs.size)
  for i in [0:n] do vals := vals.push (mask.testBit i)
  for g in gs do vals := vals.push (bop g.op vals[g.l]! vals[g.r]!)
  return vals[o]!

def popcN (n mask : Nat) : Nat := Id.run do
  let mut c := 0
  for i in [0:n] do if mask.testBit i then c := c + 1
  return c

def ttOkN (n : Nat) (gs : Array Gt) (o : Nat) : Bool := Id.run do
  let mut ok := true
  for mask in [0:2^n] do
    if evalOutN n gs o mask != decide (2 ≤ popcN n mask) then ok := false
  return ok

def numsN (s : String) : List Nat :=
  let (acc, cur) := s.toList.foldl (fun (st : List Nat × Option Nat) ch =>
    if ch.isDigit then (st.1, some (st.2.getD 0 * 10 + (ch.toNat - '0'.toNat)))
    else match st.2 with
      | some v => (v :: st.1, none)
      | none => st) ([], none)
  (match cur with | some v => v :: acc | none => acc).reverse

def mkTable (es : List (List Nat)) : Nat → Bool → Choice := fun m f =>
  match es.find? (fun e => e.getD 0 0 == m && e.getD 1 0 == f.toNat) with
  | some (_ :: _ :: 1 :: _) => .peel
  | some (_ :: _ :: 2 :: k :: _) => .grid k
  | some (_ :: _ :: 3 :: Q) => .multi Q
  | _ => .chain

partial def loopN (h : IO.FS.Stream) : IO Unit := do
  let line ← h.getLine
  if line.isEmpty then return
  match (line.splitOn "|").map numsN with
  | [n] :: es =>
    let ch := mkTable es
    let r := NB n ch n false (List.range n) []
    let gs := r.2.reverse.toArray
    let o := r.1.2.getD 0
    let tt := if n ≤ 12 then (if ttOkN n gs o then "ok" else "bad") else "skip"
    let body := String.intercalate ";" (gs.toList.map fun g =>
      s!"{if g.op == Op.and then "&" else "|"} {g.l} {g.r}")
    IO.println s!"CASE {n} | size {gs.size} | Nc {Nc ch n false} | out {o} | tt {tt} | {body}"
    loopN h
  | _ => loopN h

def main : IO Unit := do loopN (← IO.getStdin)
