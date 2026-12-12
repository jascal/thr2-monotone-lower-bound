import Circuits.Upper4
namespace Thr2

/-- good wires for N >= 9 inputs: size 3N - 5 (with the OR-of-all wire exposed) -/
theorem good_family : ∀ j : Nat, ∃ defn t o, GoodK (9 + j) (22 + 3 * j) defn t o := by
  intro j
  induction j with
  | zero => exact ⟨gridDefn, 20, 21, grid_good⟩
  | succ j ih =>
    obtain ⟨defn, t, o, hg⟩ := ih
    have := GoodK_step hg
    have h1 : 9 + j + 1 = 9 + (j + 1) := by omega
    have h2 : 22 + 3 * j + 3 = 22 + 3 * (j + 1) := by omega
    rw [h1, h2] at this
    exact ⟨_, _, _, this⟩

/-- opt(n) <= 3n - 6 for all n >= 9 (circuits over inputs 0..n-1, AND/OR gates only). -/
theorem feasible_3n_minus_6 (n : Nat) (hn : 9 ≤ n) : Feasible n (3 * n - 6) := by
  by_cases h9 : n = 9
  · subst h9; exact feasible_9
  · obtain ⟨j, hj⟩ : ∃ j, n = 10 + j := ⟨n - 10, by omega⟩
    obtain ⟨defn, t, o, hg⟩ := good_family (j)
    have hs := GoodK_step hg
    -- hs : GoodK (9 + j + 1) (22 + 3 j + 3) (stepDefn ..) (k+1) (k+2) with k = 22 + 3 j
    have key := feasible_of_good_drop (k := 22 + 3 * j + 2) (N := 9 + j + 1) hs rfl (by omega)
    have e1 : 9 + j + 1 = n := by omega
    have e2 : 22 + 3 * j + 2 = 3 * n - 6 := by omega
    rw [e1, e2] at key
    exact key
end Thr2
