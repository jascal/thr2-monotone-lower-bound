# extras/ (needs Mathlib; not built by `build.sh`)
Kernel-checked at Lean v4.36.0 with a matching Mathlib; every theorem below uses only the axioms propext, Classical.choice, Quot.sound.

| file | theorems |
|---|---|
| `RealForm.lean` | `thr2_size_lower_real`: size >= 2n + sqrt(2n + 9/4) - 11/2 for n >= 3, from `Thr2Bound.thr2_feasible_sq` |
| `RealUpper.lean` | `t2_upper_real`: there is C (88 works) with, for every n >= 3, a feasible size s <= 2n + sqrt(2n) + C n^(1/3). `t2_two_sided_real`: the same together with s >= 2n + sqrt(2n) - 11/2 for every feasible s. From `T2Build.t2_two_sided` and `thr2_feasible_sq` |
| `FamilyFloor.lean` | about the gate count `G n Q` of the construction only: `G_floor`: n <= cap Q implies G n Q >= 2n + sqrt(2n) + 3 n^(1/3) - 13; `G_theta`: for n >= 3 some Q has G n Q <= 2n + sqrt(2n) + 88 n^(1/3). So the second-order term of this family is of order n^(1/3) exactly, and no choice of part sizes brings it within O(1) of the lower bound. This says nothing about other constructions |

To compile one file: put the oleans of this repository (`build/`, from `./build.sh`) and your Mathlib on `LEAN_PATH`, then `lean extras/<file>.lean`
(for example inside a Lake project that requires Mathlib: `LEAN_PATH=/path/to/this/repo/build lake env lean /path/to/this/repo/extras/RealUpper.lean`; `lake env` keeps the `LEAN_PATH` it is given and appends its own).
The core development does not depend on this folder.
