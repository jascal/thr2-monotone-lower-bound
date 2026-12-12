import Bound.T2Nested2
/-! Nested threshold-2 gate lists, part 3: the recursive emitter and its exact gate count.
    A choice table `ch m f` says how a block on `m ≥ 2` wires is built (`f`: the OR of the wires is also wanted):
    * `chain`    : the base loop, `3m - 5 + [f]` gates
    * `peel`     : one wire against a block with OR on the other `m - 1`
    * `grid k`   : `k` columns and `ceil(m / k)` rows (needs `2 ≤ k < m`), blocks on the row ORs and column ORs
    * `multi Q`  : the multipartite block with part sizes `Q` (needs `m ≤ cap Q` and every part with fewer than
                   `m` used vertices), a block with OR on every live part
    Sub-blocks are built by the same table. An inapplicable choice falls back to `chain`.
    `t2_nested_exact`: for every table and every `n ≥ 2` the emitted gate list is a monotone circuit for
    threshold-2 with exactly `Nc ch n false` gates, where `Nc` satisfies the recursion `Nc_step`.
    The construction of `T2Build5` (`build n Q`, count `G n Q`) is the table: `multi Q` at the top, `chain` below
    9 wires, `grid (isqrt (m-1) + 1)` from 9 wires on.  Core Lean only. -/
namespace T2Build
open Thr2 Thr2Bound

inductive Choice
  | chain
  | peel
  | grid (k : Nat)
  | multi (Q : List Nat)

def gOK (m k : Nat) : Bool := decide (2 ≤ k) && decide (k < m)
def mOK (m : Nat) (Q : List Nat) : Bool :=
  decide (m ≤ cap Q) && (vlists m Q).all (fun Ls => decide (Ls.length < m))

/-- one level of the emitter on the wire list `a :: b :: R` -/
def stepN (n : Nat) (rec : Bool → List Nat → List Gt → SRes) (c : Choice) (f : Bool) (a b : Nat) (R : List Nat)
    (D : List Gt) : SRes :=
  match c with
  | .chain => sBase n f a (b :: R) D
  | .peel => peelStep n (rec true) f a (b :: R) D
  | .grid k => if gOK (a :: b :: R).length k then
      gridG n rec (((a :: b :: R).length + k - 1) / k) k f (a :: b :: R) D else sBase n f a (b :: R) D
  | .multi Q => if mOK (a :: b :: R).length Q then multiStep n (rec true) Q f (a :: b :: R) D
      else sBase n f a (b :: R) D

/-- the number of gates of one level on `m ≥ 2` wires, sub-blocks at cost `cst` -/
def stepCost (cst : Nat → Bool → Nat) (c : Choice) (m : Nat) (f : Bool) : Nat :=
  match c with
  | .chain => 3 * m - 5 + f.toNat
  | .peel => cst (m - 1) true + 1 + (decide (2 ≤ m - 1)).toNat + f.toNat
  | .grid k => if gOK m k then (m - (m + k - 1) / k) + (m - k) + cst ((m + k - 1) / k) f + cst k false + 1
      else 3 * m - 5 + f.toNat
  | .multi Q => if mOK m Q then mcost (fun j => cst j true) m Q f else 3 * m - 5 + f.toNat

theorem mOK_spec {m : Nat} {Q : List Nat} (h : mOK m Q = true) :
    m ≤ cap Q ∧ ∀ Ls ∈ vlists m Q, Ls.length < m := by
  unfold mOK at h
  rw [Bool.and_eq_true] at h
  exact ⟨of_decide_eq_true h.1, fun Ls hLs => of_decide_eq_true (List.all_eq_true.mp h.2 Ls hLs)⟩

theorem ceil_facts (m k : Nat) (hk : 2 ≤ k) (hm : k < m) :
    2 ≤ (m + k - 1) / k ∧ (m + k - 1) / k < m ∧ m ≤ k * ((m + k - 1) / k) ∧ k * ((m + k - 1) / k - 1) < m := by
  have d := Nat.div_add_mod (m + k - 1) k
  have r := Nat.mod_lt (m + k - 1) (show 0 < k by omega)
  generalize (m + k - 1) / k = a at *
  generalize (m + k - 1) % k = q at *
  have e : k * (a - 1) = k * a - k := Nat.mul_sub_one _ _
  have ha : 2 ≤ a := by
    apply Classical.byContradiction
    intro hc
    have := Nat.mul_le_mul_left k (show a ≤ 1 by omega)
    omega
  have ham : a < m := by
    apply Classical.byContradiction
    intro hc
    have h1 := Nat.mul_le_mul_left k (show m ≤ a by omega)
    have h2 := Nat.mul_le_mul_right m hk
    omega
  exact ⟨ha, ham, by omega, by omega⟩

theorem stepN_spec (n : Nat) (rec : Bool → List Nat → List Gt → SRes) (cst : Nat → Bool → Nat)
    (hrec : ∀ f X D, X ≠ [] → (∀ b ∈ X, b < n + D.length) → SPost n f X D (rec f X D) (cst X.length f))
    (c : Choice) (f : Bool) (a b : Nat) (R : List Nat) (D : List Gt) (hX : ∀ w ∈ a :: b :: R, w < n + D.length) :
    SPost n f (a :: b :: R) D (stepN n rec c f a b R D) (stepCost cst c (a :: b :: R).length f) := by
  have hbase := sBase_spec n f a b R D hX
  cases c with
  | chain => exact hbase
  | peel =>
    have h := peelStep_spec n (rec true) (cst (b :: R).length true) f a (b :: R) D (by simp)
      (hrec true (b :: R) D (by simp) (fun w hw => hX w (List.mem_cons_of_mem _ hw))) hX
    exact h
  | grid k =>
    simp only [stepN, stepCost]
    by_cases hg : gOK (a :: b :: R).length k = true
    · rw [ite_eq_left hg, ite_eq_left hg]
      have hg' : 2 ≤ k ∧ k < (a :: b :: R).length := by simpa [gOK] using hg
      obtain ⟨h1, _, h3, h4⟩ := ceil_facts (a :: b :: R).length k hg'.1 hg'.2
      exact gridG_spec n rec cst hrec _ k f (a :: b :: R) D h1 hg'.1 h3 h4 hX
    · rw [ite_eq_right hg, ite_eq_right hg]; exact hbase
  | multi Q =>
    simp only [stepN, stepCost]
    by_cases hg : mOK (a :: b :: R).length Q = true
    · rw [ite_eq_left hg, ite_eq_left hg]
      have hg' : (a :: b :: R).length ≤ cap Q := (mOK_spec hg).1
      exact multiStep_spec n (rec true) (fun j => cst j true) (hrec true) Q f (a :: b :: R) D (by simp) hg' hX
    · rw [ite_eq_right hg, ite_eq_right hg]; exact hbase

/-- the nested emitter: block on a wire list, with fuel -/
def NB (n : Nat) (ch : Nat → Bool → Choice) : Nat → Bool → List Nat → List Gt → SRes
  | _, _, [], D => ((none, none), D)
  | _, _, [a], D => ((some a, none), D)
  | 0, f, a :: b :: R, D => sBase n f a (b :: R) D
  | fuel + 1, f, a :: b :: R, D => stepN n (NB n ch fuel) (ch (a :: b :: R).length f) f a b R D

/-- exact number of gates of `NB` on `m` wires -/
def ncost (ch : Nat → Bool → Choice) : Nat → Nat → Bool → Nat
  | 0, m, f => if m ≤ 1 then 0 else 3 * m - 5 + f.toNat
  | fuel + 1, m, f => if m ≤ 1 then 0 else stepCost (ncost ch fuel) (ch m f) m f

theorem NB_spec (n : Nat) (ch : Nat → Bool → Choice) : ∀ (fuel : Nat) (f : Bool) (X : List Nat) (D : List Gt),
    X ≠ [] → (∀ b ∈ X, b < n + D.length) → SPost n f X D (NB n ch fuel f X D) (ncost ch fuel X.length f)
  | _, _, [], _, h, _ => absurd rfl h
  | 0, f, [a], D, _, hX => by
    have := S_single n f a D (hX a List.mem_cons_self)
    simpa [NB, ncost] using this
  | fuel + 1, f, [a], D, _, hX => by
    have := S_single n f a D (hX a List.mem_cons_self)
    simpa [NB, ncost] using this
  | 0, f, a :: b :: R, D, _, hX => by
    have := sBase_spec n f a b R D hX
    have e : ncost ch 0 (a :: b :: R).length f = 3 * (a :: b :: R).length - 5 + f.toNat := by simp [ncost]
    rw [e]; exact this
  | fuel + 1, f, a :: b :: R, D, _, hX => by
    have := stepN_spec n (NB n ch fuel) (ncost ch fuel) (NB_spec n ch fuel) (ch (a :: b :: R).length f) f a b R D hX
    have e : ncost ch (fuel + 1) (a :: b :: R).length f
        = stepCost (ncost ch fuel) (ch (a :: b :: R).length f) (a :: b :: R).length f := by
      have h1 : ¬ (a :: b :: R).length ≤ 1 := by simp
      rw [ncost, ite_eq_right h1]
    rw [e]; exact this

/-! ### the count does not depend on the fuel -/
theorem stepCost_congr (cst cst' : Nat → Bool → Nat) (c : Choice) (m : Nat) (f : Bool)
    (h : ∀ j g, j < m → cst j g = cst' j g) (hm : 2 ≤ m) : stepCost cst c m f = stepCost cst' c m f := by
  cases c with
  | chain => rfl
  | peel => simp only [stepCost]; rw [h (m - 1) true (by omega)]
  | grid k =>
    simp only [stepCost]
    by_cases hg : gOK m k = true
    · rw [ite_eq_left hg, ite_eq_left hg]
      have hg' : 2 ≤ k ∧ k < m := by simpa [gOK] using hg
      obtain ⟨_, h2, _, _⟩ := ceil_facts m k hg'.1 hg'.2
      rw [h _ f h2, h k false hg'.2]
    · rw [ite_eq_right hg, ite_eq_right hg]
  | multi Q =>
    simp only [stepCost]
    by_cases hg : mOK m Q = true
    · rw [ite_eq_left hg, ite_eq_left hg]
      have hall : ∀ Ls ∈ vlists m Q, Ls.length < m := (mOK_spec hg).2
      have e : (vlists m Q).map (fun Ls => cst Ls.length true) = (vlists m Q).map (fun Ls => cst' Ls.length true) :=
        List.map_congr_left (fun Ls hLs => h _ true (hall Ls hLs))
      unfold mcost
      rw [e]
    · rw [ite_eq_right hg, ite_eq_right hg]

theorem ncost_fuel (ch : Nat → Bool → Choice) : ∀ (fuel fuel' m : Nat) (f : Bool), m ≤ fuel → m ≤ fuel' →
    ncost ch fuel m f = ncost ch fuel' m f
  | 0, fuel', m, f, h, _ => by
    have : m = 0 := by omega
    subst this
    cases fuel' <;> simp [ncost]
  | fuel + 1, 0, m, f, _, h => by
    have : m = 0 := by omega
    subst this
    simp [ncost]
  | fuel + 1, fuel' + 1, m, f, h, h' => by
    unfold ncost
    by_cases h1 : m ≤ 1
    · rw [ite_eq_left h1, ite_eq_left h1]
    · rw [ite_eq_right h1, ite_eq_right h1]
      exact stepCost_congr _ _ _ m f
        (fun j g hj => ncost_fuel ch fuel fuel' j g (by omega) (by omega)) (by omega)

/-- gates of the nested block on `m` wires under the table `ch` (`f`: with OR output) -/
def Nc (ch : Nat → Bool → Choice) (m : Nat) (f : Bool) : Nat := ncost ch m m f

theorem Nc_le_one (ch : Nat → Bool → Choice) (m : Nat) (f : Bool) (h : m ≤ 1) : Nc ch m f = 0 := by
  unfold Nc
  cases m with
  | zero => simp [ncost]
  | succ k => rw [ncost, ite_eq_left h]

/-- the cost recursion of the nested family -/
theorem Nc_step (ch : Nat → Bool → Choice) (m : Nat) (f : Bool) (h : 2 ≤ m) :
    Nc ch m f = stepCost (Nc ch) (ch m f) m f := by
  unfold Nc
  cases m with
  | zero => omega
  | succ k =>
    have h1 : ¬ k + 1 ≤ 1 := by omega
    rw [ncost, ite_eq_right h1]
    exact stepCost_congr _ _ _ _ f (fun j g hj => ncost_fuel ch k j j g (by omega) (Nat.le_refl _)) h

/-- the multipartite count in the form of the paper: `2m - V + sum of part costs + T3 + [f] min(r-1, 2) + h - 1`
    (`h` counts the threshold wires: parts with at least two used vertices, plus the counter when `r ≥ 3`) -/
theorem mcost_arith (cst : Nat → Nat) (m : Nat) (Q : List Nat) (f : Bool) (hcap : m ≤ cap Q) :
    mcost cst m Q f = 2 * m - ((vlists m Q).map List.length).sum + ((vlists m Q).map (fun Ls => cst Ls.length)).sum
      + (5 * (vlists m Q).length - 13) + (if f then min ((vlists m Q).length - 1) 2 else 0)
      + ((vlists m Q).countP (fun Ls => decide (2 ≤ Ls.length)) + (if 3 ≤ (vlists m Q).length then 1 else 0) - 1) := by
  have h := jcost_total m Q hcap
  unfold mcost
  have e : ((vlists m Q).map jcost).sum = 2 * m - ((vlists m Q).map List.length).sum := by omega
  rw [e]

/-- **Nested upper bound for threshold-2, exact count.** For every choice table `ch` and every `n ≥ 2` the
    nested emitter gives a monotone circuit (no constants, inputs `< n`) computing threshold-2 with exactly
    `Nc ch n false` gates. -/
theorem t2_nested_exact (ch : Nat → Bool → Choice) (n : Nat) (hn : 2 ≤ n) :
    ∃ C : Circ, C.Computes (thr2P n) ∧ C.ZF ∧ C.InLt n ∧ C.size = Nc ch n false := by
  have hne : List.range n ≠ [] := by
    intro h
    have := congrArg List.length h
    simp at this
    omega
  obtain ⟨e, lw, s, vw, _⟩ := NB_spec n ch n false (List.range n) [] hne (by intro b hb; simpa using hb)
  rw [List.length_range] at s e
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (s.trans (by simpa using hn))
  obtain ⟨c1, c2, c3, c4⟩ := toCirc_spec (out := w) (e.sc trivial) (lw w hw)
  refine ⟨_, ?_, c2, c3, ?_⟩
  · have hP : (fun x => wv n x (NB n ch n false (List.range n) []).2 w = true) = thr2P n := by
      funext x
      apply propext
      have := vw x
      rw [hw] at this
      have this' : wv n x (NB n ch n false (List.range n) []).2 w
          = decide (2 ≤ List.countP (wv n x []) (List.range n)) := this
      rw [this', wv_nil, decide_eq_true_eq, cnt2]
    rw [hP] at c1
    exact c1
  · rw [c4, e.len]; simp [Nc]

theorem t2_nested (ch : Nat → Bool → Choice) (n : Nat) (hn : 3 ≤ n) : Feasible n (Nc ch n false) := by
  obtain ⟨C, h1, h2, h3, h4⟩ := t2_nested_exact ch n (by omega)
  exact ⟨C, h1, h2, h3, by omega⟩

end T2Build
