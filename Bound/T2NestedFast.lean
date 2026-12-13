import Bound.T2NestedOr
import Bound.T2Build11
/-! A fast evaluator for the gate count `NcO` of `T2NestedOr`.
    `NcO` evaluates the multipartite step through `vlists m Q`, which lists the wire positions of all `m` edges
    (work about `m` times the number of vertices, repeated at every use), so kernel evaluation runs out of memory
    for `m` above about 1300. `ncostF` is the same recursion with the multipartite step written through the closed
    form `usedList m Q` of the live part sizes (`T2Build11.vlists_lengths`), i.e. natural-number arithmetic on
    `Q` only. `ncostF_eq` proves `ncostF = ncostO` for every table, every fuel, every `m` (once, in general), so a
    per-`n` certificate is `ncostF table n n false = s` by `decide +kernel`, and `t2_nestedF` turns it into
    `Feasible n s`. Core Lean only. -/
namespace T2Build
open Thr2 Thr2Bound

/-! ### the used part sizes in one pass over the blocks -/
/-- the numbers of wires in the blocks `B`, in order (`hOf` for every block at once) -/
def hAll (Q : List Nat) (p : Nat) : List Nat → Nat → List Nat
  | [], _ => []
  | d :: B, n => min (Q.getD (d / p) 0 * Q.getD (d % p) 0) n :: hAll Q p B (n - Q.getD (d / p) 0 * Q.getD (d % p) 0)

theorem hAll_eq (Q : List Nat) (p : Nat) : ∀ (B : List Nat), B.Nodup → ∀ n, B.map (hOf Q p B n) = hAll Q p B n
  | [], _, _ => rfl
  | d :: B, hnd, n => by
    obtain ⟨hd, hB⟩ := List.nodup_cons.mp hnd
    have e : B.map (hOf Q p (d :: B) n) = B.map (hOf Q p B (n - Q.getD (d / p) 0 * Q.getD (d % p) 0)) := by
      apply List.map_congr_left
      intro c hc
      have hdc : ¬ d = c := fun h => hd (h ▸ hc)
      simp only [hOf, ite_eq_right hdc]
    simp only [List.map_cons, hAll]
    rw [e, hAll_eq Q p B hB]
    simp [hOf]

/-- `contrib` with the block count `h` given -/
def contribH (Q : List Nat) (c h k : Nat) : Nat :=
  max (if c / Q.length = k then
        (if Q.getD (c % Q.length) 0 = 0 then 0
         else (h + Q.getD (c % Q.length) 0 - 1) / Q.getD (c % Q.length) 0)
       else 0)
      (if c % Q.length = k then min h (Q.getD (c % Q.length) 0) else 0)

def usedKH (Q : List Nat) (P : List (Nat × Nat)) (k : Nat) : Nat := maxL (P.map (fun x => contribH Q x.1 x.2 k))

/-- `usedList` with the block counts computed once -/
def usedListF (m : Nat) (Q : List Nat) : List Nat :=
  (List.range Q.length).map (usedKH Q ((pairs Q.length).zip (hAll Q Q.length (pairs Q.length) m)))

theorem map_zip_map {α β : Type} (g : α → β → Nat) (h : α → β) : ∀ l : List α,
    l.map (fun c => g c (h c)) = (l.zip (l.map h)).map (fun x => g x.1 x.2)
  | [] => rfl
  | a :: l => by simp only [List.map_cons, List.zip_cons_cons]; rw [map_zip_map g h l]

theorem usedListF_eq (m : Nat) (Q : List Nat) : usedListF m Q = usedList m Q := by
  unfold usedListF usedList
  apply List.map_congr_left
  intro k _
  unfold usedKH usedK
  rw [← hAll_eq Q Q.length _ (pairs_nodup _) m]
  have e := map_zip_map (fun c h => contribH Q c h k) (hOf Q Q.length (pairs Q.length) m) (pairs Q.length)
  rw [← e]
  rfl

/-- the sizes of the live parts, in closed form -/
def liveF (m : Nat) (Q : List Nat) : List Nat := (usedListF m Q).filter (fun u => decide (0 < u))

/-- `mcost` written through the live part sizes -/
def mcostU (cst : Nat → Nat) (m : Nat) (U : List Nat) (f : Bool) : Nat :=
  2 * m - U.sum + (U.map cst).sum + (5 * U.length - 13) + (if f then min (U.length - 1) 2 else 0)
    + (U.countP (fun u => decide (2 ≤ u)) + (if 3 ≤ U.length then 1 else 0) - 1)

def mcostOU (cst : Nat → Nat) (m : Nat) (U : List Nat) (f : Bool) : Nat :=
  if (f && decide (3 ≤ U.length)) = true then mcostU cst m U false + 1 else mcostU cst m U f

def mOKU (m : Nat) (Q : List Nat) (U : List Nat) : Bool :=
  decide (m ≤ cap Q) && U.all (fun u => decide (u < m))

/-- one level of the count, multipartite step in closed form -/
def stepCostF (cst : Nat → Bool → Nat) (c : Choice) (m : Nat) (f : Bool) : Nat :=
  match c with
  | .chain => 3 * m - 5 + f.toNat
  | .peel => cst (m - 1) true + 1 + (decide (2 ≤ m - 1)).toNat + f.toNat
  | .grid k => if gOK m k then (m - (m + k - 1) / k) + (m - k) + cst ((m + k - 1) / k) f + cst k false + 1
      else 3 * m - 5 + f.toNat
  | .multi Q => multiCostF cst m Q (liveF m Q) f
where
  multiCostF (cst : Nat → Bool → Nat) (m : Nat) (Q : List Nat) (U : List Nat) (f : Bool) : Nat :=
    if mOKU m Q U then mcostOU (fun j => cst j true) m U f else 3 * m - 5 + f.toNat

def ncostF (ch : Nat → Bool → Choice) : Nat → Nat → Bool → Nat
  | 0, m, f => if m ≤ 1 then 0 else 3 * m - 5 + f.toNat
  | fuel + 1, m, f => if m ≤ 1 then 0 else stepCostF (ncostF ch fuel) (ch m f) m f

theorem mOK_eq_F (m : Nat) (Q : List Nat) : mOK m Q = mOKU m Q (liveF m Q) := by
  unfold mOK mOKU
  by_cases hc : m ≤ cap Q
  · have hL := vlists_lengths m Q hc
    rw [← usedListF_eq] at hL
    have e : (vlists m Q).all (fun Ls => decide (Ls.length < m))
        = ((vlists m Q).map List.length).all (fun u => decide (u < m)) := by
      rw [List.all_map]; rfl
    rw [e, hL]; rfl
  · simp [hc]

theorem mcost_eq_F (cst : Nat → Nat) (m : Nat) (Q : List Nat) (f : Bool) (hc : m ≤ cap Q) :
    mcost cst m Q f = mcostU cst m (liveF m Q) f := by
  have hL := vlists_lengths m Q hc
  rw [← usedListF_eq] at hL
  rw [mcost_arith cst m Q f hc]
  have e1 : (vlists m Q).length = ((vlists m Q).map List.length).length := (List.length_map _).symm
  have e2 : (vlists m Q).map (fun Ls => cst Ls.length) = ((vlists m Q).map List.length).map cst := by
    rw [List.map_map]; rfl
  have e3 : (vlists m Q).countP (fun Ls => decide (2 ≤ Ls.length))
      = ((vlists m Q).map List.length).countP (fun u => decide (2 ≤ u)) := by
    rw [List.countP_map]; rfl
  rw [e1, e2, e3, hL]
  rfl

theorem mcostO_eq_F (cst : Nat → Nat) (m : Nat) (Q : List Nat) (f : Bool) (hc : m ≤ cap Q) :
    mcostO cst m Q f = mcostOU cst m (liveF m Q) f := by
  have hL := vlists_lengths m Q hc
  rw [← usedListF_eq] at hL
  have e1 : (vlists m Q).length = ((vlists m Q).map List.length).length := (List.length_map _).symm
  unfold mcostO mcostOU
  rw [e1, hL, mcost_eq_F cst m Q false hc, mcost_eq_F cst m Q f hc]
  rfl

theorem stepCostF_eq (cst : Nat → Bool → Nat) (c : Choice) (m : Nat) (f : Bool) :
    stepCostF cst c m f = stepCostO cst c m f := by
  cases c with
  | chain => rfl
  | peel => rfl
  | grid k => rfl
  | multi Q =>
    simp only [stepCostF, stepCostF.multiCostF, stepCostO]
    rw [← mOK_eq_F]
    by_cases hg : mOK m Q = true
    · rw [ite_eq_left hg, ite_eq_left hg]
      exact (mcostO_eq_F _ m Q f (mOK_spec hg).1).symm
    · rw [ite_eq_right hg, ite_eq_right hg]

theorem ncostF_eq (ch : Nat → Bool → Choice) : ∀ (fuel m : Nat) (f : Bool), ncostF ch fuel m f = ncostO ch fuel m f
  | 0, m, f => rfl
  | fuel + 1, m, f => by
    have ih : ncostF ch fuel = ncostO ch fuel := funext fun m => funext fun f => ncostF_eq ch fuel m f
    unfold ncostF ncostO
    rw [stepCostF_eq, ih]

theorem NcO_eq_F (ch : Nat → Bool → Choice) (m : Nat) (f : Bool) : NcO ch m f = ncostF ch m m f :=
  (ncostF_eq ch m m f).symm

/-- **Nested upper bound, fast form.** For every table `ch` and `n ≥ 3`, `Feasible n (ncostF ch n n false)`. -/
theorem t2_nestedF (ch : Nat → Bool → Choice) (n : Nat) (hn : 3 ≤ n) : Feasible n (ncostF ch n n false) := by
  rw [← NcO_eq_F]; exact t2_nestedO ch n hn

/-- **Ranges.** One kernel check of `ncostF (T n) n n false = 2n + c` for all `n` in `[a, a + k)` (a table `T n`
    that may depend on `n`) gives `Feasible n (2n + c)` on the whole range. -/
theorem t2_nestedF_range (T : Nat → Nat → Bool → Choice) (c a k : Nat) (ha : 3 ≤ a)
    (h : (List.range' a k).all (fun n => ncostF (T n) n n false == 2 * n + c) = true) :
    ∀ n, a ≤ n → n < a + k → Feasible n (2 * n + c) := by
  intro n h1 h2
  have hm : n ∈ List.range' a k := List.mem_range'_1.mpr ⟨h1, h2⟩
  have e : ncostF (T n) n n false = 2 * n + c := by simpa using List.all_eq_true.mp h n hm
  rw [← e]; exact t2_nestedF (T n) n (by omega)

/-! ### a table with one entry on top of a fixed table -/
/-- the count on `m` wires reads the table only at sizes `≤ m` -/
theorem ncostO_congr_table (ch ch' : Nat → Bool → Choice) : ∀ (fuel m : Nat) (f : Bool),
    (∀ j g, j ≤ m → ch j g = ch' j g) → ncostO ch fuel m f = ncostO ch' fuel m f
  | 0, m, f, _ => rfl
  | fuel + 1, m, f, h => by
    unfold ncostO
    by_cases h1 : m ≤ 1
    · rw [ite_eq_left h1, ite_eq_left h1]
    · rw [ite_eq_right h1, ite_eq_right h1, h m f (Nat.le_refl _)]
      exact stepCostO_congr _ _ _ m f
        (fun j g hj => ncostO_congr_table ch ch' fuel j g (fun j' g' hj' => h j' g' (by omega))) (by omega)

/-- the table `top` at size `N`, `R` elsewhere -/
def topTab (top : Choice) (R : Nat → Bool → Choice) (N : Nat) : Nat → Bool → Choice :=
  fun m f => if m = N then top else R m f

theorem NcO_topTab (top : Choice) (R : Nat → Bool → Choice) (N : Nat) (hN : 2 ≤ N) :
    NcO (topTab top R N) N false = stepCostF (fun j g => ncostF R j j g) top N false := by
  rw [NcO_step _ N false hN, stepCostF_eq]
  have e : topTab top R N N false = top := by simp [topTab]
  rw [e]
  apply stepCostO_congr _ _ _ N false _ hN
  intro j g hj
  show ncostO _ j j g = ncostF R j j g
  rw [ncostF_eq]
  exact ncostO_congr_table _ _ j j g (fun j' g' hj' => by simp [topTab]; omega)

/-- **Ranges, sub-blocks shared.** One kernel check of the top step over the fixed table `R` for all `n` in
    `[a, a + k)` gives `Feasible n (2n + c)` on the whole range (the sub-block counts `ncostF R j j g` are the same
    closed terms for every `n`, so the kernel evaluates each once). -/
theorem t2_nestedF_top (top : Choice) (R : Nat → Bool → Choice) (c a k : Nat) (ha : 3 ≤ a)
    (h : (List.range' a k).all (fun n => stepCostF (fun j g => ncostF R j j g) top n false == 2 * n + c) = true) :
    ∀ n, a ≤ n → n < a + k → Feasible n (2 * n + c) := by
  intro n h1 h2
  have hm : n ∈ List.range' a k := List.mem_range'_1.mpr ⟨h1, h2⟩
  have e : stepCostF (fun j g => ncostF R j j g) top n false = 2 * n + c := by
    simpa using List.all_eq_true.mp h n hm
  rw [← e, ← NcO_topTab top R n (by omega)]
  exact t2_nestedO _ n (by omega)

/-- **Ranges with the live part sizes given.** As `t2_nestedF_top` for a multipartite top step `.multi Q`, with
    the list `L` of pairs `(n, U)` supplying the live part sizes `U` of every `n`: the check compares `liveF n Q`
    with `U` once and evaluates the step on the literal `U`. -/
theorem t2_nestedF_topU (Q : List Nat) (R : Nat → Bool → Choice) (c a k : Nat) (L : List (Nat × List Nat))
    (ha : 3 ≤ a)
    (h : ((L.map Prod.fst == List.range' a k) && L.all (fun x => (liveF x.1 Q == x.2) &&
      (stepCostF.multiCostF (fun j g => ncostF R j j g) x.1 Q x.2 false == 2 * x.1 + c))) = true) :
    ∀ n, a ≤ n → n < a + k → Feasible n (2 * n + c) := by
  intro n h1 h2
  rw [Bool.and_eq_true] at h
  obtain ⟨hL, hA⟩ := h
  have hL' : L.map Prod.fst = List.range' a k := by simpa using hL
  have hm : n ∈ L.map Prod.fst := hL' ▸ List.mem_range'_1.mpr ⟨h1, h2⟩
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
  have hx' := List.all_eq_true.mp hA x hx
  rw [Bool.and_eq_true] at hx'
  have eU : liveF x.1 Q = x.2 := by simpa using hx'.1
  have eC : stepCostF.multiCostF (fun j g => ncostF R j j g) x.1 Q x.2 false = 2 * x.1 + c := by
    simpa using hx'.2
  have e : stepCostF (fun j g => ncostF R j j g) (.multi Q) x.1 false = 2 * x.1 + c := by
    show stepCostF.multiCostF _ x.1 Q (liveF x.1 Q) false = _
    rw [eU]; exact eC
  rw [← e, ← NcO_topTab (.multi Q) R x.1 (by omega)]
  exact t2_nestedO _ _ (by omega)

end T2Build
