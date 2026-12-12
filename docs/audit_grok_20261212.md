# Audit of `model_and_claim.lean`

This is a meaning audit of the definitions and `main_claim`, not a proof check. Line references are to the given file as quoted in the prompt.

---

## 1. Does `Circ.Computes C P` correctly say "C computes P"?

**Verdict: PROBLEM**

`Circ.Sat` requires `v id = evalG x v (C.defn id)` only for `id ∈ C.ids`. `evalW` on a gate wire looks up `v k` with no requirement that `k ∈ C.ids`. Combined with `Computes`:

```
C.WF ∧ ∀ x, (∃ v, C.Sat x v) ∧ ∀ v, C.Sat x v → (evalW x v C.out = true ↔ P x)
```

Existence of some `v` satisfying the gate equations is required, and *every* such `v` must make the output match `P`.

**Uniqueness.** WF plus a rank function on `ids` makes the restriction of `v` to `C.ids` uniquely determined by `x` (induction on `rk`). Values of `v` off `ids` are unconstrained by `Sat`. If `C.out = .gate m` with `m ∈ C.ids` (WF forces this), the output is unique. If `C.out = .inp i`, the output is `x i` and does not depend on `v`. If `C.out = .zero`, the output is always `false`; ZF forbids that when Feasible is used.

**Unreachable gates.** Gates in `ids` that are not ancestors of `out` still have equations. They do not change the output value once `v` on the reachable fragment is fixed. They *do* count toward `size`. That is the intended size measure (number of gates in the circuit object), so unreachable gates cannot *help* Feasible; they can only make size larger.

**Concrete mismatch with "C computes P".** `Computes` is `∀ x, … ↔ P x` over *all* functions `Nat → Bool`, not only assignments of the N input wires. `thr2P N` ignores `x i` for `i ≥ N`. A circuit that reads `inp N` (or higher) can still "compute" `thr2P N` in this sense if its output happens to match. `InLt N` is what bans those extra inputs; `Computes` itself does not. For Feasible this is patched. For the isolated predicate "Computes", a circuit using extra inputs can satisfy Computes of thr2P N.

**Another mismatch:** `∃ v, C.Sat x v` is true even for cyclic junk *outside* `ids`, because those ids are unconstrained. On `ids`, WF's rank forbids cycles among listed gates, so existence on `ids` holds (finite well-founded recursion). So existence is OK for WF circuits.

**Output as an input:** allowed. Then Computes says `x i = true ↔ P x` for all `x`. For `P = thr2P N` with `N ≥ 3` this is false (single 1 on wire `i` makes the left true and the right false). So the output of a feasible circuit cannot be a raw input when `n ≥ 3`. That matches the informal model.

---

## 2. Does `Circ.WF` really force an acyclic circuit with every referenced gate defined?

**Verdict: PROBLEM** (definedness of referenced gates is only partial; acyclicity on `ids` is OK)

WF is:

```
C.ids.Nodup ∧ ∃ rk : Nat → Nat,
  (∀ id ∈ C.ids, ∀ m, (C.defn id).reads (.gate m) → m ∈ C.ids ∧ rk m < rk id) ∧
  (∀ m, C.out = .gate m → m ∈ C.ids)
```

**Acyclicity.** A self-loop `defn id` reading `.gate id` would require `rk id < rk id`, impossible. Longer cycles among `ids` likewise contradict a strict rank. So the *listed* graph is acyclic.

**Referenced gates.** If `id ∈ C.ids` reads `.gate m`, then `m ∈ C.ids`. If `out` is `.gate m`, then `m ∈ C.ids`. So every gate *used from listed gates or from the output* is listed.

**Malformation that still satisfies WF.** `defn` is a total function `Nat → Gate`. For `k ∉ C.ids`, `defn k` can be arbitrary junk (self-loops, missing ids, `.zero`). WF ignores those. `Sat` ignores them. `size` ignores them. They do not affect Computes. Informal "every gate is defined" is true of the *circuit as counted*, not of the whole `defn` function.

**Ids in the list defined by junk that does not affect semantics but is still a gate:** every `id ∈ ids` has some `defn id`; there is no separate "defined" flag. Junk ops still count as gates. That is fine.

**Reading an id not in `ids`:** impossible for listed gates and for `out` under WF. **Self-loops on listed gates:** impossible under WF.

**Nodup:** without it, `ids = [0,0]` could try to count two gates with one `defn 0`. Nodup blocks double-counting via repeated ids. Good.

---

## 3. Is `thr2P` correct (at least two ones among inputs 0..N-1)?

**Verdict: OK**

```
∃ a b, a < N ∧ b < N ∧ a ≠ b ∧ x a = true ∧ x b = true
```

This is exactly "there exist two distinct indices in `0..N-1` that are true". Quantifiers are existential, `a ≠ b` is present, range is `< N`. Extra inputs `x i` for `i ≥ N` do not affect the predicate. For `N = 0` or `1` it is unsatisfiable, which is correct. No off-by-one on the index range.

---

## 4. Is `Circ.size` the right number to count? Can a circuit cheat?

**Verdict: OK** (with a noted `zero` interaction that ZF closes for Feasible)

`size = C.ids.length`. Inputs are `W.inp` and are not in `ids`. Fan-out is free (many gates may read the same wire). That matches "size = number of gates, inputs free".

**Gates outside `ids`:** they do not appear in Sat, cannot be the output (WF), cannot be read by listed gates (WF). They cannot matter.

**Shared / duplicate ids:** Nodup.

**Operand `.zero`:** `evalW` maps `.zero` to `false`. An AND with `.zero` is constantly false; an OR with `.zero` is a wire copy. That is a constant / unary gate, which the informal model forbids ("no constants"). `Circ.ZF` bans `.zero` on both operands of every listed gate and on `out`. Feasible requires ZF, so this cheat is closed for the claim.

**InLt:** listed gates and `out` may only read `inp m` with `m < N`. They cannot smuggle extra inputs.

**Copying via OR of a wire with itself:** `l = r = same wire` is allowed (fan-in 2 with both operands equal). That is still a gate of fan-in conceptually 1. Informal "two operands each" is syntactically satisfied. Semantically this is a no-op copy and costs 1 in size, so it cannot undercount.

**Using `defn` of unlisted ids as "free" logic:** no, because they are unread.

No size-undercount cheat remains under WF + ZF + InLt.

---

## 5. Is Feasible monotone in k, and does it match "at most k gates"? Off-by-one in the claim?

**Verdict: OK**

```
Feasible N k := ∃ C, C.Computes (thr2P N) ∧ C.ZF ∧ C.InLt N ∧ C.size ≤ k
```

`≤ k` is "at most k gates". If Feasible N k then Feasible N (k+1) by the same witness (monotone). No Nat subtraction in Feasible. The claim assumes `Feasible n s` and concludes inequalities in `n` and `s`; the `≤` on size is the right direction (smaller s is a stronger hypothesis).

There is no `<` vs `≤` slip in Feasible itself. Whether the *numeric* bound is off-by-one is question 6–7.

---

## 6. Algebra: from the two inequalities to `s ≥ 2n + sqrt(2n + 9/4) - 11/2`

**Verdict: PROBLEM** (Nat truncation / sign; the real-algebra rewrite is otherwise the intended one)

Let `d = 2s + 11 - 4n` in *integers* (possibly negative), and `D` the Lean Nat difference `(2*s + 11) - (4*n)`, which is `max(2s+11-4n, 0)`.

The formal claim is:

1. `4n ≤ 2s + 11` i.e. `2s + 11 - 4n ≥ 0`, so `D` equals the integer difference and truncation does not fire *once the first conjunct holds*.
2. `8n + 9 ≤ D * D`.

From (1), `D = 2s + 11 - 4n ≥ 0`. Then (2) is `D ≥ sqrt(8n+9)` (nonnegative square root). So

`2s + 11 - 4n ≥ sqrt(8n+9) = 2 * sqrt(2n + 9/4)`

`2s ≥ 4n - 11 + 2 sqrt(2n + 9/4)`

`s ≥ 2n + sqrt(2n + 9/4) - 11/2`

That real inequality is equivalent to (1)+(2) *over the reals when `2s+11-4n ≥ 0`*. The first conjunct is exactly the case distinction that makes Nat subtraction safe and selects the nonnegative branch of the square.

**If (1) were dropped,** Lean would interpret `(2s+11-4n)^2` as `0` whenever `2s+11 < 4n`, and (2) would become `8n+9 ≤ 0`, which is false for `n ≥ 3`. So a small `s` with `2s+11 < 4n` would *fail* (2) even without (1). The first conjunct is therefore redundant for *refuting* too-small `s`, but it is what justifies reading the Nat square as the integer square.

**Exactness.** The informal bound is a real inequality. The formal statement is two Nat inequalities. They are equivalent for real `s` in the region `s ≥ (4n-11)/2`, and for Nat `s` they are the standard integer encoding (compare squares rather than take `sqrt`). They are *not* literally `s ≥ 2n + sqrt(...) - 11/2` in Lean; they are the squared form. For integer `s`, `s ≥ realBound` is equivalent to `s ≥ ceil(realBound)`, while the squared form with the linear inequality is equivalent to `D ≥ ceil(sqrt(8n+9))` and can differ from a naive `ceil` of the informal expression by rounding. That is a representation gap, not a wrong direction.

**Direction.** The claim is an *upper* constraint on how small `s` can be (necessary conditions). It matches "if feasible then s is at least roughly that".

---

## 7. Vacuity; concrete n=3 circuit; sizes 4,7,10,13

**Verdict: OK** (hypotheses are satisfiable; the numeric bound *allows* those believed minima)

**Concrete circuit for n = 3, size 4.** Inputs 0,1,2. Threshold-2 is `x0x1 ∨ x0x2 ∨ x1x2`.

- Gate 0: AND inp0 inp1  
- Gate 1: AND inp0 inp2  
- Gate 2: AND inp1 inp2  
- Gate 3: OR gate0 gate1, then we still need to OR in gate2.

That is five gates if OR is binary and we OR three ANDs naively (two ORs + three ANDs = 5). A size-4 circuit:

- g0: OR inp0 inp1  
- g1: AND inp0 inp1  
- g2: AND g0 inp2  
- g3: OR g1 g2  

Output g3. Semantics: `(x0∧x1) ∨ ((x0∨x1)∧x2)` = all pairs.  

`ids = [0,1,2,3]`, Nodup. Rank `rk i = i`. Each gate reads earlier gates or inputs. `out = gate 3`. No `.zero`. Inputs only 0,1,2. Size 4. Sat has a unique `v` on `{0,1,2,3}`. This witness shows `Feasible 3 4`, so `main_claim` is not vacuously true from unsatisfiable hypotheses.

**Plug believed minima into the formula** (`D = 2s+11-4n`, need `4n ≤ 2s+11` and `8n+9 ≤ D²`).

| n | s  | 4n | 2s+11 | D | D² | 8n+9 | first | second |
|---|----|----|-------|---|----|------|-------|--------|
| 3 | 4  | 12 | 19    | 7 | 49 | 33   | yes   | 33≤49  |
| 4 | 7  | 16 | 25    | 9 | 81 | 41   | yes   | 41≤81  |
| 5 | 10 | 20 | 31    |11 |121 | 49   | yes   | 49≤121 |
| 6 | 13 | 24 | 37    |13 |169 | 57   | yes   | 57≤169 |

All four believed minima are *allowed*. The bound is a true necessary condition relative to those sizes (it does not prove them minimal; it does not contradict them). For n=3, s=3: 4n=12, 2s+11=17, D=5, D²=25, 8n+9=33, `33 ≤ 25` fails, so the claim would forbid size 3, which matches the informal lower bound (for n=3, `2*3 + sqrt(6+2.25) - 5.5 ≈ 6 + 2.87 - 5.5 ≈ 3.37`, so s≥4).

Hypotheses can hold; the theorem is not a vacuous `False → …` for all n≥3.

---

## 8. Anything else a careful reader would flag

**Verdict: PROBLEM** (several meaning gaps; none silently invert the claim)

1. **No fan-in restriction beyond two wires.** Both operands may be the same wire. Informal "fan-in 2" is syntactic.

2. **`Computes` quantifies over all `x : Nat → Bool`.** Correct for a property of the whole stream; `InLt` is essential to keep the circuit inside inputs `0..N-1`.

3. **Unused inputs.** A circuit need not read every input `0..N-1`. For thr2P that cannot work for N≥3 (missing an input cannot detect all pairs). No extra axiom needed.

4. **`Op` has only AND/OR.** No negation, matching "monotone, no negations".

5. **Free fan-out** is unrestricted (many reads of one `gate k` or `inp i`). Matches.

6. **The informal gloss "i.e. s ≥ 2n + sqrt(2n+9/4) - 11/2"** is a real-algebra reading of the Nat statement, not a Lean theorem. Rounding vs `ceil` is not formalized.

7. **`main_claim` is `sorry`.** The prompt says to assume a machine-checked proof exists elsewhere; this file does not contain it. That does not change the meaning of the *statement*.

8. **Disconnected `ids` / extra gates** inflate size only. They cannot create a false Feasible for too-small k.

9. **`evalG` uses short-circuit Lean `&&` / `||` on Bool**, which is standard Boolean AND/OR. Fine.

10. **Constants other than `.zero`:** there is no `.one` wire. A constantly-true gate would need `OR x (¬x)` which is impossible without negation, or `OR true true`. No true constant. ZF's `.zero` ban is the constant-false hole.

11. **The bound is only a *necessary* condition**, not a characterization of exact min size. The comment presents it as the intended lower bound encoding. That is fair if read as "the claim implies that inequality", which question 6 supports when (1) holds.

---

## Overall verdict

The model is a reasonable formalization of finite acyclic fan-in-2 monotone AND/OR circuits with free fan-out, size = `|ids|`, threshold-2 on `0..N-1`, and Feasible = exists such a circuit of size ≤ k. WF+Nodup give acyclicity and definedness *on the listed fragment*; ZF and InLt close constant-false and extra-input cheats for the claim. `thr2P`, `size`, and Feasible's `≤` match the informal story. The main meaning gaps are: (i) `Computes` alone does not restrict inputs or constants (Feasible does); (ii) Nat subtraction is saved only by the first conjunct, and the `sqrt` form is a real-language gloss rather than a Lean statement, with the usual integer-vs-real rounding gap; (iii) `defn` outside `ids` can be junk, which is harmless for Feasible. A concrete size-4 n=3 circuit exists, hypotheses are not vacuous, and the believed minima 4,7,10,13 all satisfy the formal inequalities.

**Three most likely failure points (ranked):**

1. **Nat encoding of the lower bound (Q6):** readers who treat `(2s+11-4n)` as an integer that can be negative, or who treat the comment's `sqrt` inequality as literally equivalent including rounding, can misread the claim; the first conjunct is what makes the Nat square mean the intended real square.

2. **`Computes` vs the full informal "circuit on N inputs" (Q1):** without `InLt`/`ZF`, Computes of `thr2P N` can use extra wires or `.zero`; the claim is only as good as Feasible's extra conjuncts.

3. **WF definedness only for `ids` ∪ `{out}` (Q2):** junk `defn` off-list and unused listed gates are allowed; they do not undercount size, but the type `Circ` is not "exactly a finite DAG" in isolation.
