import Circuits.Upper3
namespace Thr2

/-- The 3x3 grid detector, with the OR-of-all-inputs exposed as the last gate (21). Output wire is gate 20. -/
def gridDefn : Nat → Gate
  | 0 => ⟨.or, .inp 0, .inp 1⟩
  | 1 => ⟨.or, .gate 0, .inp 2⟩
  | 2 => ⟨.or, .inp 3, .inp 4⟩
  | 3 => ⟨.or, .gate 2, .inp 5⟩
  | 4 => ⟨.or, .inp 6, .inp 7⟩
  | 5 => ⟨.or, .gate 4, .inp 8⟩
  | 6 => ⟨.or, .inp 0, .inp 3⟩
  | 7 => ⟨.or, .gate 6, .inp 6⟩
  | 8 => ⟨.or, .inp 1, .inp 4⟩
  | 9 => ⟨.or, .gate 8, .inp 7⟩
  | 10 => ⟨.or, .inp 2, .inp 5⟩
  | 11 => ⟨.or, .gate 10, .inp 8⟩
  | 12 => ⟨.or, .gate 1, .gate 3⟩
  | 13 => ⟨.and, .gate 1, .gate 3⟩
  | 14 => ⟨.and, .gate 5, .gate 12⟩
  | 15 => ⟨.or, .gate 13, .gate 14⟩
  | 16 => ⟨.or, .gate 7, .gate 9⟩
  | 17 => ⟨.and, .gate 7, .gate 9⟩
  | 18 => ⟨.and, .gate 11, .gate 16⟩
  | 19 => ⟨.or, .gate 17, .gate 18⟩
  | 20 => ⟨.or, .gate 15, .gate 19⟩
  | 21 => ⟨.or, .gate 12, .gate 5⟩
  | _ => ⟨.or, .inp 0, .inp 0⟩

def gridV (x : Nat → Bool) : Nat → Bool := fun m => match m with
    | 0 => x 0 || x 1
    | 1 => (x 0 || x 1) || x 2
    | 2 => x 3 || x 4
    | 3 => (x 3 || x 4) || x 5
    | 4 => x 6 || x 7
    | 5 => (x 6 || x 7) || x 8
    | 6 => x 0 || x 3
    | 7 => (x 0 || x 3) || x 6
    | 8 => x 1 || x 4
    | 9 => (x 1 || x 4) || x 7
    | 10 => x 2 || x 5
    | 11 => (x 2 || x 5) || x 8
    | 12 => ((x 0 || x 1) || x 2) || ((x 3 || x 4) || x 5)
    | 13 => (((x 0 || x 1) || x 2) && ((x 3 || x 4) || x 5))
    | 14 => (((x 6 || x 7) || x 8) && (((x 0 || x 1) || x 2) || ((x 3 || x 4) || x 5)))
    | 15 => (((x 0 || x 1) || x 2) && ((x 3 || x 4) || x 5)) || (((x 6 || x 7) || x 8) && (((x 0 || x 1) || x 2) || ((x 3 || x 4) || x 5)))
    | 16 => ((x 0 || x 3) || x 6) || ((x 1 || x 4) || x 7)
    | 17 => (((x 0 || x 3) || x 6) && ((x 1 || x 4) || x 7))
    | 18 => (((x 2 || x 5) || x 8) && (((x 0 || x 3) || x 6) || ((x 1 || x 4) || x 7)))
    | 19 => (((x 0 || x 3) || x 6) && ((x 1 || x 4) || x 7)) || (((x 2 || x 5) || x 8) && (((x 0 || x 3) || x 6) || ((x 1 || x 4) || x 7)))
    | 20 => ((((x 0 || x 1) || x 2) && ((x 3 || x 4) || x 5)) || (((x 6 || x 7) || x 8) && (((x 0 || x 1) || x 2) || ((x 3 || x 4) || x 5))))
            || ((((x 0 || x 3) || x 6) && ((x 1 || x 4) || x 7)) || (((x 2 || x 5) || x 8) && (((x 0 || x 3) || x 6) || ((x 1 || x 4) || x 7))))
    | 21 => (((x 0 || x 1) || x 2) || ((x 3 || x 4) || x 5)) || ((x 6 || x 7) || x 8)
    | _ => false

theorem grid_sat (x : Nat → Bool) : SatK gridDefn 22 x (gridV x) := by
  intro m hm
  have : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 ∨
      m = 12 ∨ m = 13 ∨ m = 14 ∨ m = 15 ∨ m = 16 ∨ m = 17 ∨ m = 18 ∨ m = 19 ∨ m = 20 ∨ m = 21 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [gridV, gridDefn, evalG, evalW]

theorem grid_out (x : Nat → Bool) : (gridV x 20 = true ↔ thr2P 9 x) ∧ (gridV x 21 = true ↔ orAll 9 x) := by
  simp only [gridV, thr2P_succ, orAll_succ, thr2P_zero, orAll_zero]
  cases h0 : x 0 <;> cases h1 : x 1 <;> cases h2 : x 2 <;> cases h3 : x 3 <;> cases h4 : x 4 <;>
  cases h5 : x 5 <;> cases h6 : x 6 <;> cases h7 : x 7 <;> cases h8 : x 8 <;> simp [h0, h1, h2, h3, h4, h5, h6, h7, h8]

theorem satK_unique {defn : Nat → Gate} {k : Nat} (htopo : ∀ m, m < k → ∀ j, (defn m).reads (.gate j) → j < m)
    {x v v' : Nat → Bool} (hv : SatK defn k x v) (hv' : SatK defn k x v') : ∀ m, m < k → v m = v' m := by
  intro m
  induction m using Nat.strongRecOn with
  | _ m ih =>
    intro hm
    rw [hv m hm, hv' m hm]
    apply evalG_congr
    intro j hj
    exact ih j (htopo m hm j hj) (by have := htopo m hm j hj; omega)

theorem grid_good : GoodK 9 22 gridDefn 20 21 := by
  refine ⟨?_, ?_, ?_, by omega, by omega, ?_⟩
  · intro m hm j hj
    have : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 ∨
      m = 12 ∨ m = 13 ∨ m = 14 ∨ m = 15 ∨ m = 16 ∨ m = 17 ∨ m = 18 ∨ m = 19 ∨ m = 20 ∨ m = 21 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [gridDefn, Gate.reads] at hj <;> omega
  · intro m hm
    have : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 ∨
      m = 12 ∨ m = 13 ∨ m = 14 ∨ m = 15 ∨ m = 16 ∨ m = 17 ∨ m = 18 ∨ m = 19 ∨ m = 20 ∨ m = 21 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [gridDefn]
  · intro m hm i hi
    have : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 ∨
      m = 12 ∨ m = 13 ∨ m = 14 ∨ m = 15 ∨ m = 16 ∨ m = 17 ∨ m = 18 ∨ m = 19 ∨ m = 20 ∨ m = 21 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [gridDefn, Gate.reads] at hi <;> omega
  · intro x
    refine ⟨⟨gridV x, grid_sat x⟩, ?_⟩
    intro v hv
    have htopo : ∀ m, m < 22 → ∀ j, (gridDefn m).reads (.gate j) → j < m := by
      intro m hm j hj
      have : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 ∨
        m = 12 ∨ m = 13 ∨ m = 14 ∨ m = 15 ∨ m = 16 ∨ m = 17 ∨ m = 18 ∨ m = 19 ∨ m = 20 ∨ m = 21 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [gridDefn, Gate.reads] at hj <;> omega
    have e := satK_unique htopo hv (grid_sat x)
    rw [e 20 (by omega), e 21 (by omega)]
    exact grid_out x

theorem feasible_9 : Feasible 9 21 := feasible_of_good_drop (k := 21) grid_good rfl (by omega)
end Thr2
