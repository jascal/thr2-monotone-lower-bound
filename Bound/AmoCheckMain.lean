import Bound.AmoCheck

open Amo

-- DIMACS decimal fields do not allow Lean's numeric separators.
private def decimal (s : String) : Option Nat := do
  guard (s.toList.all Char.isDigit)
  s.toNat?

private def parseLit (s : String) : Option Lit := do
  let neg := s.startsWith "-"
  let t ← decimal (if neg then (s.drop 1).toString else s)
  guard (t > 0)
  return ⟨t - 1, !neg⟩

private def parseClause (tokens : List String) : Option Clause := do
  guard (tokens.getLast? == some "0")
  tokens.dropLast.mapM parseLit

private def parseDimacs (n : Nat) (text : String) : Option (Nat × CNF) := do
  let rows := text.lines.toList.map fun line =>
    ((line.split Char.isWhitespace).toList.filter (·.isEmpty == false)).map (·.toString)
  let ["p", "cnf", vars, count] :: body :=
    rows.filter (fun row => !row.isEmpty && row.head? != some "c") | none
  let v ← decimal vars
  let c ← decimal count
  guard (v ≥ n && body.length == c)
  let f ← body.mapM parseClause
  return (v - n, f)

private def parseWitness (n aux : Nat) (text : String) : Option (List (List Bool)) := do
  -- With zero auxiliaries, each empty line represents a witness.
  let rows := text.lines.toList.filter fun line => aux == 0 || !line.trimAscii.isEmpty
  guard (rows.length == n + 1)
  rows.mapM fun row => do
    let bits := row.toString.toList
    guard (bits.length == aux)
    bits.mapM fun
      | '0' => some false
      | '1' => some true
      | _ => none

private def checkFiles (args : List String) : IO Bool := do
  let [size, cnf, wit] := args | return false
  let some n := decimal size | return false
  let some (aux, f) := parseDimacs n (← IO.FS.readFile cnf) | return false
  let some rows := parseWitness n aux (← IO.FS.readFile wit) | return false
  return checkEnc n aux f rows

def main (args : List String) : IO UInt32 := do
  let ok ← try checkFiles args catch _ => pure false
  if ok then
    IO.println "ENCODING OK"
    return 0
  else
    IO.println "ENCODING REJECTED"
    return 1
