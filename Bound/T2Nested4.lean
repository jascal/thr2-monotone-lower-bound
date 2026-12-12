import Bound.T2Nested3
import Bound.T2Build8
import Circuits.Merge3
/-! Nested threshold-2 gate lists, part 4: the construction of `T2Build5` is one choice table, and checks on
    concrete parameters (kernel evaluation by `decide`). Core Lean only. -/
namespace T2Build
open Thr2 Thr2Bound

/-- the table of the paper's construction for `n` inputs and part sizes `Q`: the multipartite block at the top,
    below it the base loop up to 8 wires and the near-square grid from 9 wires on -/
def paperTable (n : Nat) (Q : List Nat) : Nat → Bool → Choice := fun m f =>
  if m = n ∧ f = false then .multi Q else if m ≤ 8 then .chain else .grid (dimB m)

theorem scost_small (m : Nat) (f : Bool) (h2 : 2 ≤ m) (h8 : m ≤ 8) : scost m m f = 3 * m - 5 + f.toNat := by
  cases m with
  | zero => omega
  | succ k =>
    have h1 : ¬ k + 1 ≤ 1 := by omega
    rw [scost, ite_eq_right h1, ite_eq_left h8]

theorem scost_grid (m : Nat) (f : Bool) (h : 9 ≤ m) :
    scost m m f = (m - dimA m) + (m - dimB m) + scost (dimA m) (dimA m) f + scost (dimB m) (dimB m) false + 1 := by
  obtain ⟨_, ha, _, hb, _, _⟩ := dims_spec m h
  cases m with
  | zero => omega
  | succ k =>
    have h1 : ¬ k + 1 ≤ 1 := by omega
    have h8 : ¬ k + 1 ≤ 8 := by omega
    rw [scost, ite_eq_right h1, ite_eq_right h8,
      scost_fuel k (dimA (k + 1)) (dimA (k + 1)) f (by omega) (Nat.le_refl _),
      scost_fuel k (dimB (k + 1)) (dimB (k + 1)) false (by omega) (Nat.le_refl _)]

theorem scost_le_one (m : Nat) (f : Bool) (h : m ≤ 1) : scost m m f = 0 := by
  cases m with
  | zero => simp [scost]
  | succ k => rw [scost, ite_eq_left h]

/-- below the top level the paper table reproduces the in-part cost `scost` -/
theorem paper_sub (n : Nat) (Q : List Nat) : ∀ (m : Nat) (f : Bool), m < n →
    Nc (paperTable n Q) m f = scost m m f := by
  intro m
  induction m using Nat.strongRecOn with
  | _ m ih =>
    intro f hm
    by_cases h1 : m ≤ 1
    · rw [Nc_le_one _ m f h1, scost_le_one m f h1]
    · rw [Nc_step _ m f (by omega)]
      have hch : paperTable n Q m f = if m ≤ 8 then Choice.chain else Choice.grid (dimB m) := by
        unfold paperTable
        rw [ite_eq_right (by omega : ¬ (m = n ∧ f = false))]
      rw [hch]
      by_cases h8 : m ≤ 8
      · rw [ite_eq_left h8, scost_small m f (by omega) h8]; rfl
      · rw [ite_eq_right h8]
        obtain ⟨_, ha, hb2, hb, _, _⟩ := dims_spec m (by omega)
        have hg : gOK m (dimB m) = true := by simp [gOK]; omega
        simp only [stepCost]
        rw [ite_eq_left hg, scost_grid m f (by omega)]
        have e : (m + dimB m - 1) / dimB m = dimA m := rfl
        rw [e, ih (dimA m) ha f (by omega), ih (dimB m) hb false (by omega)]

/-- **The paper's family is inside the nested family**: with the paper table the nested count is `G n Q`
    (for lists `Q` in which no part has all `n` inputs' worth of used vertices, `mOK`). -/
theorem paper_is_nested (n : Nat) (Q : List Nat) (hn : 2 ≤ n) (hok : mOK n Q = true) :
    Nc (paperTable n Q) n false = G n Q := by
  obtain ⟨hcap, hall⟩ := mOK_spec hok
  rw [Nc_step _ n false hn]
  have hch : paperTable n Q n false = Choice.multi Q := by
    unfold paperTable
    rw [ite_eq_left ⟨rfl, rfl⟩]
  rw [hch]
  simp only [stepCost]
  rw [ite_eq_left hok, mcost_arith _ n Q false hcap]
  have e : (vlists n Q).map (fun Ls => Nc (paperTable n Q) Ls.length true)
      = (vlists n Q).map (fun Ls => Rc Ls.length) :=
    List.map_congr_left (fun Ls hLs => paper_sub n Q Ls.length true (hall Ls hLs))
  rw [e]
  unfold G
  simp

/-! ### concrete checks -/
/-- 13 inputs: one wire peeled off a 4 x 3 grid block with OR output -/
def table13 : Nat → Bool → Choice := fun m _ => if m = 13 then .peel else if m = 12 then .grid 3 else .chain

theorem nested_13 : Nc table13 13 false = 32 := by decide

/-- 32 gates for 13 inputs (`3n - 7`; `G 13 Q ≥ 33` for every `Q` tried, and `3n - 6 = 33`) -/
theorem feasible_13_32 : Feasible 13 32 := by
  have h := t2_nested table13 13 (by decide)
  rw [nested_13] at h
  exact h

/-- the same bound already follows from `feasible_12_29` and the step theorem `feasible_up` -/
theorem feasible_13_32_step : Feasible 13 32 := feasible_up 12 29 (by decide) feasible_12_29

/-- a multipartite block inside a multipartite block (not optimal; it exercises the nesting and the OR output of
    the counter): 20 inputs on parts 3, 3, 2, the two 3-vertex parts themselves built as triangles `[1, 1, 1]`
    with OR output (7 gates each instead of 5, so 49 + 4 gates) -/
def table20 : Nat → Bool → Choice := fun m f =>
  if m = 20 then .multi [3, 3, 2] else if m = 3 ∧ f = true then .multi [1, 1, 1] else .chain

theorem nested_20 : Nc table20 20 false = 53 := by decide

end T2Build
