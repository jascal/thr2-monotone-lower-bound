# extras/RealForm.lean (needs Mathlib; not built by `build.sh`)
`thr2_size_lower_real` states the bound over the reals, `size >= 2n + sqrt(2n + 9/4) - 11/2` for n >= 3, from the square-root-free form `Thr2Bound.thr2_feasible_sq` (`Bound/Closed.lean`). Kernel-checked at Lean v4.36.0 with a matching Mathlib; axioms propext, Classical.choice, Quot.sound.
To compile: put the oleans of this repository (`build/`) and your Mathlib on `LEAN_PATH`, then `lean -o build/extras/RealForm.olean extras/RealForm.lean`. The core development does not depend on it.
