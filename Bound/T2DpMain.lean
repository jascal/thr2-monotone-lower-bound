import Bound.T2Nested3
/-! Driver (not part of the proofs): evaluates `Nc ch n false` for choice tables read from stdin.
    Input lines: `n | m f code args | ...` (code 0 chain, 1 peel, 2 grid k, 3 multi Q; unlisted sizes use chain).
    Output per line: `NC n <Nc ch n false>`. Run: `LEAN_PATH=build lean --run Bound/T2DpMain.lean < cases.txt`. -/
open T2Build Thr2

def numsD (s : String) : List Nat :=
  let (acc, cur) := s.toList.foldl (fun (st : List Nat × Option Nat) ch =>
    if ch.isDigit then (st.1, some (st.2.getD 0 * 10 + (ch.toNat - '0'.toNat)))
    else match st.2 with
      | some v => (v :: st.1, none)
      | none => st) ([], none)
  (match cur with | some v => v :: acc | none => acc).reverse

def mkTableD (es : List (List Nat)) : Nat → Bool → Choice := fun m f =>
  match es.find? (fun e => e.getD 0 0 == m && e.getD 1 0 == f.toNat) with
  | some (_ :: _ :: 1 :: _) => .peel
  | some (_ :: _ :: 2 :: k :: _) => .grid k
  | some (_ :: _ :: 3 :: Q) => .multi Q
  | _ => .chain

partial def loopD (h : IO.FS.Stream) : IO Unit := do
  let line ← h.getLine
  if line.isEmpty then return
  match (line.splitOn "|").map numsD with
  | [n] :: es =>
    IO.println s!"NC {n} {Nc (mkTableD es) n false}"
    (← IO.getStdout).flush
    loopD h
  | _ => loopD h

def main : IO Unit := do loopD (← IO.getStdin)
