# Monotone circuits for "at least two of n inputs": a lower bound `2n + sqrt(2n) - O(1)`, checked in Lean 4

This repository holds a Lean 4 development (v4.36.0, **core only, no Mathlib**) of a lower bound for the size of monotone Boolean circuits (binary AND and OR gates, unlimited fan-out, no NOT, no constants) computing the threshold function `T2_n` ("at least two of the n inputs are 1"):

> **Theorem A.** For n >= 3, every such circuit has at least `2n + sqrt(2n + 9/4) - 11/2` gates.
> Lean form (`Bound/Closed.lean`, `thr2_feasible_sq`): `Feasible n s -> 4n <= 2s + 11 /\ 8n + 9 <= (2s + 11 - 4n)^2`. The real-number form is in `extras/` (needs Mathlib).

For orientation: circuits with `2n + 2*sqrt(n)` gates are classical (Adleman); a 2026 construction gives `2n + sqrt(2n) + O(n^(1/3))` (arXiv 2603.28954), so the second-order term of Theorem A has the right shape. The best earlier lower bound I know of in this model is `2n + sqrt((2n-4)/3) - 19/6` (Sergeev; recalled, not rechecked here). Nothing in this repository says anything about P versus NP: the argument is for one monotone function and gives a 2n + o(n) bound.

## What to read, and what to trust
1. **The model (the part a human must check).** `docs/model_and_claim.lean` (63 lines, self-contained) is the circuit model and the claim, copied from `Circuits/Defs.lean`, `Circuits/Main2.lean` (`Feasible`) and `Bound/Closed.lean`. The kernel proves the theorem *about this model*; whether the model is the intended one is exactly what a reader has to judge. `docs/AUDIT_STATEMENT.md` lists what was checked (two AI audits `docs/audit_*.md`, mechanical checks `Audit/Malformed.lean`: malformed circuits are rejected, a 4-gate circuit for n = 3 is accepted).
2. **Axioms.** `./build.sh` prints one `#print axioms` line per main theorem (`Audit/Axioms*.lean`); all use only `propext`, `Classical.choice`, `Quot.sound`. No `sorry`, `native_decide`, `admit` or `axiom` declarations.
3. **Provenance.** The development was written with substantial AI assistance (several models, 12 Dec 2026), then rebuilt from scratch and axiom-checked by me. The mathematical argument was first written as a paper-level proof (counting private AND gates through a propagation lemma); the Lean version differs in four places listed in `docs/` and below, all strengthenings or shortcuts.

## Layout
| directory | content |
|---|---|
| `Circuits/` | the model (`Defs`), restriction/elimination tools, the upper bound `3n - 6` for n >= 9 (`Upper*`, `Merge*`), the step bounds `opt(n)+2 <= opt(n+1) <= opt(n)+3` (`Main*`; `feasible_down`, `feasible_up`), and structure lemmas for circuits two gates above the smaller optimum (`Tight*`) |
| `Bound/` | the lower bound: `Ident` (edge identity size+1 = sum of input fan-outs + sum of (gate fan-out - 1)), `Fan1`, `Atoms`, `Inject`, `Forced`, `Count10` (private-gate bound by one global slot count), `Cube`, `Classes`, `Count*`, `Surgery`, `Twin1-3`, `Final`, `TwinFree` (`thr2_size_lower`), `General` (`thr2_feasible_lower`), `Closed` (`thr2_feasible_sq`), `Growth` (corollaries: the optimum rises by 3 infinitely often; the number of +3 steps up to N is at least sqrt(2N) - O(1)), `Multipartite` (complete multipartite graph functions: the size for N inputs in p parts equals the threshold-2 size on p inputs plus N - p, so Theorem A gives N + p + sqrt(2p + 9/4) - 11/2 for p >= 3; `mfeasible_iff`, `multipartite_lower`), `GraphFunctions` (graph functions f_G in general: relabelling invariance, a false twin costs exactly one gate `gfeasible_twin_iff`, deleting a non-isolated vertex removes at least one gate `gfeasible_delete`, adding a vertex of degree d costs at most d + 1 gates), `Stability` (the count of Theorem A with its slack kept: `thr2_stability`, what a near-optimal circuit must look like), `Amo` (at-most-one encodings in CNF, independent of circuits: pairwise, Sinz sequential counter, product and Chen's recursive product encoding, each with a soundness-and-completeness proof and exact clause and auxiliary-variable counts, and a DIMACS writer), `Clique` (clique transfer: a graph built from an m-clique by adding vertices that each touch the part already built needs at least N - m more gates than threshold-2 on m inputs, so Theorem A gives n + m + sqrt(2m + 9/4) - 11/2 for m >= 3), `Grid` (an upper bound: threshold-2 on a*b inputs arranged in a grid needs at most 2ab + 2a + 2b - 11 gates, by combining a row circuit and a column circuit, `grid_upper`; with a = b = k^2 this gives 2n + 2 sqrt(n) + 8 n^(1/4) - 21 for n = k^4, `grid_upper_fourth`), `StabilityCor` (arithmetic on top of `Stability`: if r*r <= 2n, a minimum threshold-2 circuit has size + 2 <= 2n + r + c, and c^2 + 3c <= r + 2, then its heavy excess is at most 2c + 8: `thr2_heavy_small`), `AllN` (the grid bound for every n by padding down: size <= 2n + 4 ceil(sqrt n) - 11 for n >= 65 `upper_all`, and a two-level form 2n + 2a + 8c - 21 for n > 4096 `upper_two_level`; `opt_two_sided` puts the least size between Theorem A and that bound. Note the upper constant here is 2 sqrt(n), not the sqrt(2n) of the lower bound), `CoverUpper` (upper bounds for graph functions: OR of two graph functions costs one gate more than the sum, and a cover of the edges by complete bipartite graphs (A_i, B_i) costs at most the sum of |A_i| + |B_i| minus one gates) |
| `Audit/` | `Malformed.lean` (model sanity), `AxiomsBound.lean`, `AxiomsCircuits.lean` (axiom prints) |
| `docs/` | statement audit, the two cross-model audits, the 63-line model file |
| `extras/` | real-number form (Mathlib) |

## Build
Needs only the Lean toolchain named in `lean-toolchain` (elan will fetch it): `./build.sh` (about 20 s, one module at a time, 1.5 GB cap per module when `systemd-run` exists; set `LEAN=/path/to/lean` if `lean` is not on PATH). `lake build` also works (`lakefile.toml`).
Differences from the paper proof: (i) Lemma 4 is proved in a stronger form; (ii) the private-gate bound uses one global double count of slots instead of Lemmas 6(iv), 8(f), 9 (`Formula9.lean` is kept as a stand-alone result, unused by the main theorem); (iii) the twin conditions M3/M4 enter only through `NoTwin`, proved by three circuit surgeries; (iv) the count is applied with s = 0.

## Not claimed
- Exact optima: this repository contains only the bounds listed above. (Values opt(3..5) = 3n - 5 and opt(6) = 13 were kernel-checked in separate developments that are not part of this repository; opt(7) and opt(8) are not established.)
- Tightness of the leading constant: the lower bound `2n + sqrt(2n)` and the 2026 upper bound match to second order, not exactly.
- Independent human review of `Circuits/Defs.lean`: not yet done (that is the point of the review request).

## Licence
Apache License 2.0 (`LICENSE`).
