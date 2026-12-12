/-! Definitions of a monotone-circuit model in Lean 4 (core, no Mathlib), then one claim about it. -/
namespace Model

inductive Op | and | or deriving DecidableEq

inductive W | inp (i : Nat) | gate (k : Nat) | zero deriving DecidableEq

structure Gate where
  op : Op
  l : W
  r : W

structure Circ where
  ids : List Nat
  defn : Nat → Gate
  out : W

def evalW (x v : Nat → Bool) : W → Bool
  | .inp i => x i
  | .gate k => v k
  | .zero => false

def evalG (x v : Nat → Bool) (g : Gate) : Bool :=
  match g.op with
  | .and => evalW x v g.l && evalW x v g.r
  | .or => evalW x v g.l || evalW x v g.r

def Gate.reads (g : Gate) (w : W) : Prop := g.l = w ∨ g.r = w

def Circ.Sat (C : Circ) (x v : Nat → Bool) : Prop := ∀ id ∈ C.ids, v id = evalG x v (C.defn id)

def Circ.WF (C : Circ) : Prop :=
  C.ids.Nodup ∧ ∃ rk : Nat → Nat,
    (∀ id ∈ C.ids, ∀ m, (C.defn id).reads (.gate m) → m ∈ C.ids ∧ rk m < rk id) ∧
    (∀ m, C.out = .gate m → m ∈ C.ids)

def Circ.Computes (C : Circ) (P : (Nat → Bool) → Prop) : Prop :=
  C.WF ∧ ∀ x, (∃ v, C.Sat x v) ∧ ∀ v, C.Sat x v → (evalW x v C.out = true ↔ P x)

def Circ.size (C : Circ) : Nat := C.ids.length

/-- no constant wires -/
def Circ.ZF (C : Circ) : Prop :=
  (∀ id ∈ C.ids, (C.defn id).l ≠ .zero ∧ (C.defn id).r ≠ .zero) ∧ C.out ≠ .zero

/-- all input indices are < N -/
def Circ.InLt (N : Nat) (C : Circ) : Prop :=
  (∀ id ∈ C.ids, ∀ m, (C.defn id).reads (.inp m) → m < N) ∧ (∀ m, C.out = .inp m → m < N)

/-- threshold-2 on inputs 0..N-1 -/
def thr2P (N : Nat) (x : Nat → Bool) : Prop := ∃ a b, a < N ∧ b < N ∧ a ≠ b ∧ x a = true ∧ x b = true
/-- there is a circuit of at most k gates computing threshold-2 on N inputs -/
def Feasible (N k : Nat) : Prop :=
  ∃ C : Circ, C.Computes (thr2P N) ∧ C.ZF ∧ C.InLt N ∧ C.size ≤ k

/-- MAIN CLAIM (the proof is about 4,400 lines and has been machine-checked in Lean 4 core; only the statement is given here).
    Reading: if threshold-2 on n >= 3 inputs has a circuit with at most s gates, then
    4n <= 2s + 11 and 8n + 9 <= (2s + 11 - 4n)^2, i.e. s >= 2n + sqrt(2n + 9/4) - 11/2. -/
theorem main_claim (n : Nat) (hn : 3 ≤ n) (s : Nat) (h : Feasible n s) :
    4 * n ≤ 2 * s + 11 ∧ 8 * n + 9 ≤ (2 * s + 11 - 4 * n) * (2 * s + 11 - 4 * n) := by
  sorry -- proof omitted here

end Model
