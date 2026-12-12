import Bound.T2Build7
/-! Part 8: non-vacuity checks of the upper-bound theorem on concrete parameters (kernel evaluation by `decide`). -/
namespace T2Build
open Thr2 Thr2Bound

/-- three parts of two vertices: 12 inputs, 29 gates (one below 3n - 6 = 30) -/
theorem feasible_12_29 : Feasible 12 29 :=
  (show G 12 [2, 2, 2] = 29 by decide) ▸ t2_upper 12 [2, 2, 2] (by decide) (by decide)

/-- parts of sizes 3, 3, 2: 20 inputs, 49 gates (3n - 6 = 54) -/
theorem feasible_20_49 : Feasible 20 49 :=
  (show G 20 [3, 3, 2] = 49 by decide) ▸ t2_upper 20 [3, 3, 2] (by decide) (by decide)

/-- a single pair of parts with 10 vertices each exercises the grid step of S: 100 inputs -/
theorem feasible_100_grid : Feasible 100 (G 100 [10, 10]) := t2_upper 100 [10, 10] (by decide) (by decide)

#print axioms feasible_12_29
#print axioms feasible_20_49
#print axioms feasible_100_grid
end T2Build
