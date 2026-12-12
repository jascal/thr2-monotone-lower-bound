# Independent meaning audit of `model_and_claim.lean`

## 1. Does `Circ.Computes` correctly say “C computes P”? — OK

- `Sat` imposes every listed gate equation (line 30), while `Computes` requires a satisfying valuation for every input and the correct output for **every** satisfying valuation (lines 37–38).
- Under `WF`, strict rank decrease on every gate reference (lines 32–35) makes the values on listed IDs unique by rank; values at unlisted IDs may vary, but reference closure means they cannot affect the output.
- A direct-input output is evaluated from `x`, and a gate output is required to be listed (lines 18–21 and 35). Unreachable listed gates still satisfy their equations and count toward size, which is harmless rather than a way to fake computation.

## 2. Does `Circ.WF` force an acyclic, fully defined active circuit? — OK

- Every gate operand `.gate m` of every listed ID must have `m ∈ C.ids` and strictly smaller rank (lines 32–35); hence self-loops, longer cycles, and references to unlisted gates are impossible.
- `ids.Nodup` (line 33) prevents duplicate active gate IDs, and `defn : Nat → Gate` is total (line 15), so each listed ID has exactly one gate definition.
- `WF` alone permits zero wires and out-of-range inputs, but these are deliberately separate conditions: `ZF` and `InLt` reject them for every listed gate and the output (lines 42–48), including unreachable listed junk.

## 3. Is `thr2P` threshold two? — OK

- Line 51 existentially chooses `a` and `b`, requires both to be below `N`, and requires `a ≠ b` before requiring both selected bits to equal `true`.
- Thus a single true input cannot witness the predicate twice, while any two distinct true positions among `0,…,N-1` do witness it. Inputs at indices at least `N` are never inspected by this predicate.

## 4. Does `Circ.size` count the right objects without a counting cheat? — OK

- Size is `C.ids.length` (line 40), so it counts active gate IDs and neither input wires nor the infinitely total but inactive part of `defn`; `Nodup` (line 33) makes this the number of distinct active gates.
- A gate outside `ids` cannot matter: gate operands are closed under membership and a gate output must be listed (lines 34–35). Reusing one listed ID is ordinary free fan-out, so counting it once is correct.
- `ZF` excludes `.zero` from every active operand and the output (lines 42–44), while `InLt` excludes active references to inputs outside `0,…,N-1` (lines 46–48). Inactive definitions may be arbitrary but are unobservable.

## 5. Does `Feasible` mean “at most k,” monotonically and without off-by-one errors? — OK

- `Feasible N k` uses `C.size ≤ k` (lines 52–54), exactly “at most”; if `k ≤ k'`, the same witness establishes `Feasible N k'`, so it is monotone in the budget.
- The theorem uses the intended inclusive domain `3 ≤ n` and inclusive inequalities (lines 59–60). Multiplication and subtraction there are `Nat` operations.
- The only subtraction is `2*s+11-4*n`; the preceding conjunct `4*n ≤ 2*s+11` ensures it is the ordinary nonnegative difference, so truncation creates no off-by-one or wraparound case.

## 6. Is the real-algebra translation exact? — OK

- Put `D = 2s+11-4n`. The first conjunct on line 60 gives `D ≥ 0` and justifies identifying the `Nat` subtraction with the same real difference after coercion.
- The second conjunct gives `D² ≥ 8n+9`, hence, on the nonnegative branch, `D ≥ √(8n+9)`. Rearranging gives `s ≥ 2n + ½√(8n+9) - 11/2 = 2n + √(2n+9/4) - 11/2`.
- This is exact in both directions for natural `n,s`. If the signed difference were negative, `Nat` subtraction would be zero and could not satisfy `8n+9 ≤ 0²`; thus the allegedly dangerous sign branch is excluded even by the second conjunct.

## 7. Are the hypotheses nonvacuous, and do the requested sizes pass the formula? — OK

- For `n=3`, take `ids=[0,1,2,3]`, output `.gate 3`, and gates `g0=x0∨x1`, `g1=x0∧x1`, `g2=x2∧g0`, `g3=g1∨g2`; its size is 4 (lines 8–16 and 40).
- Ranks `rk(0)=rk(1)=0`, `rk(2)=1`, `rk(3)=2` establish `WF`; all operands are nonzero and all inputs are below 3, establishing `ZF` and `InLt` (lines 32–48).
- Gate recursion gives a satisfying valuation for every `x`, and every satisfying valuation has output `(x0∧x1)∨(x2∧(x0∨x1))`, exactly `thr2P 3` (lines 18–38 and 51).
- Direct evaluation also shows the claim accepts `(n,s)=(3,4),(4,7),(5,10),(6,13)`; their differences `D` are 7, 9, 11, 13 and all requested inequalities hold.

Actual output of `python3 check_audit.py`:

```text
n=3 witness: size=4, rank_ok=True, in_lt_3=True, zero_free=True
x=000 output=0 thr2=0
x=001 output=0 thr2=0
x=010 output=0 thr2=0
x=011 output=1 thr2=1
x=100 output=0 thr2=0
x=101 output=1 thr2=1
x=110 output=1 thr2=1
x=111 output=1 thr2=1
claim boundary checks:
n=3 s=4: first=True, d=7, 33<=49 is True, real_bound=3.372281
n=4 s=7: first=True, d=9, 41<=81 is True, real_bound=5.701562
n=5 s=10: first=True, d=11, 49<=121 is True, real_bound=8.000000
n=6 s=13: first=True, d=13, 57<=169 is True, real_bound=10.274917
```

## 8. Any other mismatch between the formal and informal statements? — OK

- The external assignment has type `Nat → Bool`, not `Fin N → Bool`, but `InLt` confines every observable circuit input and `thr2P` confines the specification to indices below `N` (lines 46–51), so extra coordinates are semantically invisible.
- The model permits dead listed gates and does not explicitly demand that every one of the first `N` inputs be referenced. Dead gates are counted, and for `n≥3` exact computation of `thr2P n` itself forces dependence on every relevant input.
- Binary gates may use the same operand twice, and gate IDs need not be consecutive; these are standard harmless representations of fan-in-two circuits and do not provide free computation under the size definition.

## Overall verdict

**Overall: OK.** I found no meaning-level counterexample: the active part of the circuit is finite, rank-acyclic and reference-closed; `Computes`, `ZF`, and `InLt` jointly enforce the advertised semantics; the threshold predicate and size budget are exact; the hypotheses are witnessed already at `n=3`; and the real lower-bound reading correctly handles `Nat` subtraction. The three most likely failure points, ranked, are **(1)** truncation/sign handling in `2*s+11-4*n`, **(2)** possible influence of unlisted gates or nonunique valuations, and **(3)** counting cheats through duplicate IDs, zero wires, or out-of-range inputs; respectively, these are blocked by the first/square inequalities, `WF` reference closure plus universal correctness, and `Nodup` plus `ZF`/`InLt`.
