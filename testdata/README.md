Test inputs for `Bound/AmoCheckMain.lean` (the verified at-most-one encoding checker).
Run from the repository root after `./build.sh`:

    LEAN_PATH=build lean --run Bound/AmoCheckMain.lean 20 testdata/chen_20.cnf testdata/chen_20.wit            # ENCODING OK
    LEAN_PATH=build lean --run Bound/AmoCheckMain.lean 14 testdata/pysat_seqcounter_14.cnf testdata/pysat_seqcounter_14.wit  # ENCODING OK
    LEAN_PATH=build lean --run Bound/AmoCheckMain.lean 14 testdata/pysat_atmost2_14.cnf testdata/pysat_atmost2_14.wit        # ENCODING REJECTED (an at-most-two encoding)

`chen_20` is the encoding built in `Bound/Amo.lean` (exported with `toDimacs`). The `pysat_*` files come from PySAT's cardinality encoder (sequential counter, bound 1 and bound 2). A `.wit` file has n + 1 lines, line k holding the auxiliary variable values (variable n+1 first) for the input where only x_k is true (the last line: no input true).
