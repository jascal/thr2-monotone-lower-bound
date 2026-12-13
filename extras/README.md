# extras/ (needs Mathlib; not built by `build.sh`)
Kernel-checked at Lean v4.36.0 with a matching Mathlib; every theorem below uses only the axioms propext, Classical.choice, Quot.sound.

| file | theorems |
|---|---|
| `RealForm.lean` | `thr2_size_lower_real`: size >= 2n + sqrt(2n + 9/4) - 11/2 for n >= 3, from `Thr2Bound.thr2_feasible_sq` |
| `RealUpper.lean` | `t2_upper_real`: there is C (88 works) with, for every n >= 3, a feasible size s <= 2n + sqrt(2n) + C n^(1/3). `t2_two_sided_real`: the same together with s >= 2n + sqrt(2n) - 11/2 for every feasible s. From `T2Build.t2_two_sided` and `thr2_feasible_sq` |
| `FamilyFloor.lean` | about the gate count `G n Q` of the construction only: `G_floor`: n <= cap Q implies G n Q >= 2n + sqrt(2n) + 3 n^(1/3) - 13; `G_theta`: for n >= 3 some Q has G n Q <= 2n + sqrt(2n) + 88 n^(1/3). So the second-order term of this family is of order n^(1/3) exactly, and no choice of part sizes brings it within O(1) of the lower bound. This says nothing about other constructions |
| `SharpUpper.lean` | `G_sharp_fourth`: for n >= 3 some Q has G n Q <= 2n + sqrt(2n) + 3 n^(1/3) + 72 n^(1/4) (constant 3 of `G_floor` matched); `t2_upper_sharp`: the same for a feasible size. Uses `Bound/T2Sharp.lean` |
| `FamilyFloor2.lean` | `G_floor2`: for n >= 2^21 and n <= cap Q, G n Q >= 2n + sqrt(2n) + 3 n^(1/3) + sqrt(sqrt(2n))/3 - 13. So min over Q of G is 2n + sqrt(2n) + 3 n^(1/3) + Theta(n^(1/4)) |
| `NestedSeparation.lean` | `nested_real`, `nested_beats_family`: for n >= 1.28e44 a nested choice table (`Bound/T2Nested5.lean`) has fewer gates than G n Q for every Q with n <= cap Q. Compares two constructions only |

To compile one file: put the oleans of this repository (`build/`, from `./build.sh`) and your Mathlib on `LEAN_PATH`, then `lean extras/<file>.lean`
(for example inside a Lake project that requires Mathlib: `LEAN_PATH=/path/to/this/repo/build lake env lean /path/to/this/repo/extras/RealUpper.lean`; `lake env` keeps the `LEAN_PATH` it is given and appends its own).
The core development does not depend on this folder.

`dp/` (computations, not proofs): `nested_dp.cpp` (exact minimum of `Nc ch n false` over all choice tables and of `G n Q` over all `Q`, n up to 10^6), `nested_indep.py` and `validate.py` (independent re-costing and validation), `closure.py` and `closure_400.csv` (closure of the best known sizes under the step theorems for n <= 400), `gen_lean.py` (emits `Bound/T2Dp.lean`). The `*_or` files are the same for the count `NcO` of `Bound/T2NestedOr.lean` (OR output of a multipartite block with three or more live parts for one gate): `nested_dp_or.cpp` (one changed line), `nested_indep_or.py` and `validate_or.py` (independent emitter, re-costing, check on all inputs of weight at most 2), `closure_or.py` and `closure_or_3000.csv`, `gen_lean_or.py` (emits the `Bound/T2DpOr*.lean` modules).
