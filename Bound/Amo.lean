namespace Amo

structure Lit where
  v : Nat
  pos : Bool

abbrev Clause := List Lit
abbrev CNF := List Clause

def Lit.eval (a : Nat → Bool) (l : Lit) : Bool := if l.pos then a l.v else !a l.v
def Clause.eval (a : Nat → Bool) (c : Clause) : Bool := c.any (Lit.eval a)
def CNF.eval (a : Nat → Bool) (f : CNF) : Bool := f.all (Clause.eval a)

/-- at most one of the inputs 0..n-1 is true -/
def AMO (n : Nat) (x : Nat → Bool) : Prop := ∀ i j, i < n → j < n → x i = true → x j = true → i = j

/-- variables below n read the inputs x, variables from n on read the auxiliary assignment y -/
def comb (n : Nat) (x y : Nat → Bool) : Nat → Bool := fun v => if v < n then x v else y v

/-- a correct at-most-one encoding on n inputs; auxiliary variables are numbered n, ..., n + aux - 1 -/
structure Enc (n : Nat) where
  aux : Nat
  cls : CNF
  ok_vars : ∀ c ∈ cls, ∀ l ∈ c, l.v < n + aux
  sound : ∀ x y, CNF.eval (comb n x y) cls = true → AMO n x
  complete : ∀ x, AMO n x → ∃ y, CNF.eval (comb n x y) cls = true

private def Bounded (m : Nat) (f : CNF) : Prop :=
  ∀ c ∈ f, ∀ l ∈ c, l.v < m

private theorem bounded_append {m : Nat} {f g : CNF} :
    Bounded m (f ++ g) ↔ Bounded m f ∧ Bounded m g := by
  simp [Bounded, or_imp, forall_and]

private theorem eval_append {a : Nat → Bool} {f g : CNF} :
    CNF.eval a (f ++ g) = true ↔ CNF.eval a f = true ∧ CNF.eval a g = true := by
  simp [CNF.eval, List.all_append]

/-- One implication per index. When the source is true, the target must have value b. -/
private def links (k : Nat) (s t : Nat → Nat) (b : Bool) : CNF :=
  (List.range k).map fun i => [⟨s i, false⟩, ⟨t i, b⟩]

private theorem links_eval {k s t b a} :
    CNF.eval a (links k s t b) = true ↔ ∀ i, i < k → a (s i) = true → a (t i) = b := by
  simp only [CNF.eval, links, List.all_eq_true, List.forall_mem_map, List.mem_range]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro _
  cases b <;> cases hs : a (s i) <;> simp [Clause.eval, Lit.eval, hs]

private theorem links_bound {m k s t b} :
    Bounded m (links k s t b) ↔ ∀ i, i < k → s i < m ∧ t i < m := by
  simp [Bounded, links]

private theorem ordered {n x}
    (h : ∀ i j, i < j → j < n → x i = true → x j = true → False) : AMO n x := by
  intro i j hi hj xi xj
  exact Nat.le_antisymm (Nat.le_of_not_gt fun lt => h j i lt hi xj xi)
    (Nat.le_of_not_gt fun lt => h i j lt hj xi xj)

private def pairs (n : Nat) : CNF :=
  (List.range n).flatMap fun j => links j id (fun _ => j) false

private theorem pairs_eval {n a} :
    CNF.eval a (pairs n) = true ↔
      ∀ j, j < n → ∀ i, i < j → a i = true → a j = false := by
  unfold pairs
  simp only [CNF.eval, List.all_eq_true, List.forall_mem_flatMap, List.mem_range]
  exact forall_congr' fun _ => forall_congr' fun _ => List.all_eq_true.symm.trans links_eval

def pairwise : (n : Nat) → Enc n := fun n => {
  aux := 0
  cls := pairs n
  ok_vars := by
    simp only [pairs, List.forall_mem_flatMap, List.mem_range]
    intro j hj
    apply links_bound.mpr
    intro i hi
    exact ⟨Nat.lt_trans hi hj, hj⟩
  sound := by
    intro x y h
    apply ordered
    intro i j hij hj xi xj
    have hi := Nat.lt_trans hij hj
    simpa [comb, hi, hj, xi, xj] using pairs_eval.mp h j hj i hij
  complete := by
    intro x h
    refine ⟨x, pairs_eval.mpr ?_⟩
    intro j hj i hij
    have hi := Nat.lt_trans hij hj
    simp only [comb, ite_eq_left hi, ite_eq_left hj]
    intro xi
    exact Bool.eq_false_iff.mpr fun xj => Nat.ne_of_lt hij (h i j hi hj xi xj)
}

theorem pairwise_aux (n : Nat) : (pairwise n).aux = 0 := rfl

theorem pairwise_len (n : Nat) : (pairwise n).cls.length = n * (n - 1) / 2 := by
  change (pairs n).length = _
  suffices 2 * (pairs n).length = n * (n - 1) by omega
  induction n with
  | zero => rfl
  | succ n ih =>
    have step : (pairs (n+1)).length = (pairs n).length + n := by
      simp [pairs, List.range_succ, List.flatMap_append, links]
    rw [step, Nat.mul_add, ih, Nat.succ_sub_one, Nat.succ_mul n n]
    cases n with
    | zero => rfl
    | succ m =>
      rw [Nat.succ_sub_one, Nat.mul_succ (m+1) m]
      omega

/-- The three groups respectively set, propagate, and test the prefix flags. -/
private def counter (n : Nat) : CNF :=
  links (n-1) id (fun i => n+i) true ++
  links (n-2) (fun i => n+i) (fun i => n+(i+1)) true ++
  links (n-1) (fun i => i+1) (fun i => n+i) false

private theorem counter_eval {n x y} :
    CNF.eval (comb n x y) (counter n) = true ↔
    ((∀ i, i < n-1 → x i = true → y (n+i) = true) ∧
     (∀ i, i < n-2 → y (n+i) = true → y (n+(i+1)) = true)) ∧
     (∀ i, i < n-1 → x (i+1) = true → y (n+i) = false) := by
  simp only [counter, eval_append, links_eval, id_eq, comb]
  simp (config := { contextual := true }) (disch := omega) only [ite_eq_left, ite_eq_right]

private theorem propagate {n : Nat} {y : Nat → Bool}
    (step : ∀ i, i < n-2 → y (n+i) = true → y (n+(i+1)) = true)
    {i j : Nat} (hi : y (n+i) = true) (le : i ≤ j) (hj : j < n-1) :
    y (n+j) = true := by
  induction j with
  | zero =>
    have : i = 0 := by omega
    exact this ▸ hi
  | succ j ih =>
    by_cases h : i = j+1
    · exact h ▸ hi
    exact step j (by omega) (ih (by omega) (by omega))

def seqCounter : (n : Nat) → 2 ≤ n → Enc n := fun n _ => {
  aux := n - 1
  cls := counter n
  ok_vars := by
    change Bounded _ (counter n)
    simp only [counter, bounded_append, links_bound, id_eq]
    exact ⟨⟨fun i hi => by omega, fun i hi => by omega⟩, fun i hi => by omega⟩
  sound := by
    intro x y h
    obtain ⟨⟨setFlag, step⟩, test⟩ := counter_eval.mp h
    apply ordered
    intro i j hij hj xi xj
    cases j with
    | zero => omega
    | succ j =>
      have ht := propagate step (setFlag i (by omega) xi) (j := j) (by omega) (by omega)
      exact Bool.noConfusion (ht.symm.trans (test j (by omega) xj))
  complete := by
    intro x h
    let y := fun v => (List.range (v-n+1)).any x
    have flag (i : Nat) : y (n+i) = true ↔ ∃ k, k ≤ i ∧ x k = true := by
      simp [y, Nat.lt_succ_iff]
    refine ⟨y, counter_eval.mpr ⟨⟨?_, ?_⟩, ?_⟩⟩
    · intro i _ xi
      exact (flag i).mpr ⟨i, Nat.le_refl _, xi⟩
    · intro i _ hi
      obtain ⟨k, hk, xk⟩ := (flag i).mp hi
      exact (flag (i+1)).mpr ⟨k, by omega, xk⟩
    · intro i hi xi
      apply Bool.eq_false_iff.mpr
      intro ht
      obtain ⟨k, hk, xk⟩ := (flag i).mp ht
      have := h k (i+1) (by omega) (by omega) xk xi
      omega
}

theorem seqCounter_aux (n : Nat) (h : 2 ≤ n) : (seqCounter n h).aux = n - 1 := rfl

theorem seqCounter_len (n : Nat) (h : 2 ≤ n) : (seqCounter n h).cls.length = 3 * n - 4 := by
  simp [seqCounter, counter, links]
  omega

def CNF.rename (r : Nat → Nat) (f : CNF) : CNF :=
  f.map fun c => c.map fun l => { l with v := r l.v }

theorem CNF.eval_rename (a : Nat → Bool) (r : Nat → Nat) (f : CNF) :
    CNF.eval a (CNF.rename r f) = CNF.eval (a ∘ r) f := by
  simp [CNF.eval, CNF.rename, List.all_map, Clause.eval, List.any_map,
    Function.comp_def, Lit.eval]
  rfl

private theorem rename_bound {m M : Nat} {r : Nat → Nat} {f : CNF}
    (hf : Bounded m f) (hr : ∀ i, i < m → r i < M) : Bounded M (CNF.rename r f) := by
  simp only [Bounded, CNF.rename, List.forall_mem_map]
  exact fun c hc l hl => hr l.v (hf c hc l hl)

private theorem eval_transfer {m : Nat} {a b : Nat → Bool} {f : CNF}
    (hf : Bounded m f) (agree : ∀ i, i < m → a i = b i)
    (h : CNF.eval a f = true) : CNF.eval b f = true := by
  simp only [CNF.eval, List.all_eq_true, Clause.eval, List.any_eq_true] at h ⊢
  intro c hc
  obtain ⟨l, hl, ht⟩ := h c hc
  refine ⟨l, hl, ?_⟩
  unfold Lit.eval at ht ⊢
  rw [← agree l.v (hf c hc l hl)]
  exact ht

/-- Relocate the inputs and auxiliaries of an m-input encoding separately. -/
private def relocate (m start fresh v : Nat) : Nat :=
  if v < m then start + v else fresh + (v - m)

private theorem relocated_sound {m start fresh : Nat} {e : Enc m} {a : Nat → Bool}
    (h : CNF.eval a (CNF.rename (relocate m start fresh) e.cls) = true) :
    AMO m (fun i => a (start + i)) := by
  rw [CNF.eval_rename] at h
  apply e.sound _ (a ∘ relocate m start fresh)
  refine eval_transfer e.ok_vars ?_ h
  intro i _
  by_cases hi : i < m <;> simp [comb, relocate, hi]

private theorem row_lt {n p q k : Nat} (hq : 0 < q) (hn : n ≤ p * q) (hk : k < n) :
    k / q < p :=
  (Nat.div_lt_iff_lt_mul hq).mpr (Nat.lt_of_lt_of_le hk hn)

private def grid (n p q : Nat) (e1 : Enc p) (e2 : Enc q) : CNF :=
  links n id (fun k => n + k / q) true ++
  links n id (fun k => n + p + k % q) true ++
  CNF.rename (relocate p n (n+p+q)) e1.cls ++
  CNF.rename (relocate q (n+p) (n+p+q+e1.aux)) e2.cls

private theorem grid_bound {n p q : Nat} (hq : 0 < q) (hn : n ≤ p * q)
    (e1 : Enc p) (e2 : Enc q) :
    Bounded (n + (p + q + e1.aux + e2.aux)) (grid n p q e1 e2) := by
  simp only [grid, bounded_append, links_bound, id_eq]
  refine ⟨⟨⟨?_, ?_⟩, rename_bound e1.ok_vars ?_⟩, rename_bound e2.ok_vars ?_⟩
  · intro k hk
    have := row_lt hq hn hk
    omega
  · intro k hk
    have := Nat.mod_lt k hq
    omega
  · intro i hi
    unfold relocate
    split <;> omega
  · intro i hi
    unfold relocate
    split <;> omega

private theorem grid_sound {n p q : Nat} (hq : 0 < q) (hn : n ≤ p * q)
    (e1 : Enc p) (e2 : Enc q) (x y : Nat → Bool)
    (h : CNF.eval (comb n x y) (grid n p q e1 e2) = true) : AMO n x := by
  simp only [grid, eval_append, links_eval, id_eq] at h
  obtain ⟨⟨⟨rows, cols⟩, er⟩, ec⟩ := h
  intro i j hi hj xi xj
  have ai : comb n x y i = true := by simp [comb, hi, xi]
  have aj : comb n x y j = true := by simp [comb, hj, xj]
  have r := relocated_sound (e := e1) er (i/q) (j/q) (row_lt hq hn hi)
    (row_lt hq hn hj) (rows i hi ai) (rows j hj aj)
  have c := relocated_sound (e := e2) ec (i%q) (j%q) (Nat.mod_lt i hq)
    (Nat.mod_lt j hq) (cols i hi ai) (cols j hj aj)
  calc
    i = q * (i/q) + i%q := (Nat.div_add_mod i q).symm
    _ = q * (j/q) + j%q := by rw [r, c]
    _ = j := Nat.div_add_mod j q

/-- Project the true inputs onto one axis of the grid. -/
private def occupied (n : Nat) (x : Nat → Bool) (f : Nat → Nat) (i : Nat) : Bool :=
  (List.range n).any fun k => x k && f k == i

private theorem occupied_iff {n x f i} :
    occupied n x f i = true ↔ ∃ k, k < n ∧ x k = true ∧ f k = i := by
  simp [occupied]

private theorem occupied_amo {n x} (h : AMO n x) (m : Nat) (f : Nat → Nat) :
    AMO m (occupied n x f) := by
  intro i j _ _ hi hj
  obtain ⟨a, ha, xa, rfl⟩ := occupied_iff.mp hi
  obtain ⟨b, hb, xb, rfl⟩ := occupied_iff.mp hj
  exact congrArg f (h a b ha hb xa xb)

private theorem grid_complete {n p q : Nat} (hq : 0 < q) (hn : n ≤ p * q)
    (e1 : Enc p) (e2 : Enc q) (x : Nat → Bool) (h : AMO n x) :
    ∃ y, CNF.eval (comb n x y) (grid n p q e1 e2) = true := by
  let r := occupied n x (fun k => k / q)
  let c := occupied n x (fun k => k % q)
  obtain ⟨u, hu⟩ := e1.complete r (occupied_amo h _ _)
  obtain ⟨v, hv⟩ := e2.complete c (occupied_amo h _ _)
  let y := fun t =>
    if t < n+p then r (t-n)
    else if t < n+p+q then c (t-(n+p))
    else if t < n+p+q+e1.aux then u (p + (t-(n+p+q)))
    else v (q + (t-(n+p+q+e1.aux)))
  have row (i : Nat) (hi : i < p) : comb n x y (n+i) = r i := by
    simp (disch := omega) only [comb, y, ite_eq_left, ite_eq_right, Nat.add_sub_cancel_left]
  have col (i : Nat) (hi : i < q) : comb n x y (n+p+i) = c i := by
    simp (disch := omega) only [comb, y, ite_eq_left, ite_eq_right, Nat.add_sub_cancel_left]
  refine ⟨y, ?_⟩
  simp only [grid, eval_append, links_eval, id_eq, CNF.eval_rename]
  refine ⟨⟨⟨?_, ?_⟩, eval_transfer e1.ok_vars ?_ hu⟩, eval_transfer e2.ok_vars ?_ hv⟩
  · intro k hk xk
    rw [row _ (row_lt hq hn hk)]
    exact occupied_iff.mpr ⟨k, hk, by simpa [comb, hk] using xk, rfl⟩
  · intro k hk xk
    rw [col _ (Nat.mod_lt k hq)]
    exact occupied_iff.mpr ⟨k, hk, by simpa [comb, hk] using xk, rfl⟩
  · intro i hi
    simp only [Function.comp_apply, relocate]
    by_cases hp : i < p
    · rw [ite_eq_left hp, row i hp]
      simp [comb, hp]
    · simp (disch := omega) only [comb, y, ite_eq_left, ite_eq_right, Nat.add_sub_cancel_left]
      congr 1
      omega
  · intro i hi
    simp only [Function.comp_apply, relocate]
    by_cases hq' : i < q
    · rw [ite_eq_left hq', col i hq']
      simp [comb, hq']
    · simp (disch := omega) only [comb, y, ite_eq_left, ite_eq_right, Nat.add_sub_cancel_left]
      congr 1
      omega

def product : (n p q : Nat) → 0 < q → n ≤ p * q → Enc p → Enc q → Enc n :=
  fun n p q hq hn e1 e2 => {
    aux := p + q + e1.aux + e2.aux
    cls := grid n p q e1 e2
    ok_vars := grid_bound hq hn e1 e2
    sound := grid_sound hq hn e1 e2
    complete := grid_complete hq hn e1 e2
  }

theorem product_aux (n p q : Nat) (hq : 0 < q) (hn : n ≤ p * q) (e1 : Enc p) (e2 : Enc q) :
    (product n p q hq hn e1 e2).aux = p + q + e1.aux + e2.aux := rfl

theorem product_len (n p q : Nat) (hq : 0 < q) (hn : n ≤ p * q) (e1 : Enc p) (e2 : Enc q) :
    (product n p q hq hn e1 e2).cls.length = 2 * n + e1.cls.length + e2.cls.length := by
  simp [product, grid, CNF.rename, links, Nat.two_mul, Nat.add_assoc]

/-- The least side length whose square covers n inputs. -/
def chenP (n : Nat) : Nat := if n = 0 then 0 else (n-1).sqrt + 1

def chenQ (n : Nat) : Nat := (n + chenP n - 1) / chenP n

theorem chenP_le_iff (n k : Nat) : chenP n ≤ k ↔ n ≤ k*k := by
  by_cases hz : n = 0
  · simp [hz, chenP]
  simp only [chenP, ite_eq_right hz]
  constructor
  · intro h
    have lt := Nat.lt_of_lt_of_le (Nat.lt_succ_sqrt (n-1)) (Nat.mul_le_mul h h)
    omega
  · intro h
    by_cases le : k ≤ (n-1).sqrt
    · have := Nat.le_trans (Nat.mul_le_mul le le) (Nat.sqrt_le (n-1))
      omega
    omega

private theorem chenP_lt (n : Nat) (h : 5 ≤ n) : chenP n < n := by
  have step := Nat.mul_le_mul_right (n-1) (show 2 ≤ n-1 by omega)
  have : chenP n ≤ n-1 := (chenP_le_iff n (n-1)).mpr (by omega)
  omega

private theorem chenQ_gt_iff (n k : Nat) (h : 5 ≤ n) :
    k < chenQ n ↔ chenP n * k < n := by
  have hp : 0 < chenP n := by simp [chenP, show n ≠ 0 by omega]
  unfold chenQ
  rw [Nat.lt_div_iff_mul_lt hp, Nat.mul_comm k, show n + chenP n - 1 - (chenP n - 1) = n by omega]

private theorem chenQ_pos (n : Nat) (h : 5 ≤ n) : 0 < chenQ n := by
  rw [chenQ_gt_iff n 0 h, Nat.mul_zero]
  omega

private theorem chen_cover (n : Nat) (h : 5 ≤ n) : n ≤ chenP n * chenQ n :=
  Nat.le_of_not_gt fun hlt => Nat.lt_irrefl _ ((chenQ_gt_iff n (chenQ n) h).mpr hlt)

private theorem chenQ_lt (n : Nat) (h : 5 ≤ n) : chenQ n < n := by
  have sq := (chenP_le_iff n (chenP n)).mp (Nat.le_refl _)
  have le : chenQ n ≤ chenP n :=
    Nat.le_of_not_gt fun lt => Nat.not_lt_of_le sq ((chenQ_gt_iff n (chenP n) h).mp lt)
  exact Nat.lt_of_le_of_lt le (chenP_lt n h)

def chen : (n : Nat) → Enc n := fun n =>
  if h : n ≤ 4 then pairwise n
  else
    have h5 : 5 ≤ n := by omega
    product n (chenP n) (chenQ n) (chenQ_pos n h5) (chen_cover n h5)
      (chen (chenP n)) (chen (chenQ n))
termination_by n => n
decreasing_by
  · exact chenP_lt n h5
  · exact chenQ_lt n h5

-- chen: recursive product encoding. For n <= 4 it is `pairwise n`; for n >= 5 it is
-- `product n p q _ _ (chen p) (chen q)` with p = Nat.sqrt n rounded up (p = (smallest p with p*p >= n)) and q = ceil(n / p).
theorem chen_small (n : Nat) (h : n ≤ 4) : chen n = pairwise n := by
  rw [chen, dite_eq_left h]

private theorem chen_step (n : Nat) (h : 5 ≤ n) :
    chen n = product n (chenP n) (chenQ n) (chenQ_pos n h) (chen_cover n h)
      (chen (chenP n)) (chen (chenQ n)) := by
  rw [chen, dite_eq_right (show ¬ n ≤ 4 by omega)]

theorem chen_rec (n : Nat) (h : 5 ≤ n) : ∃ p q hq hn, chen n = product n p q hq hn (chen p) (chen q) ∧ p < n ∧ q < n := by
  exact ⟨chenP n, chenQ n, chenQ_pos n h, chen_cover n h, chen_step n h,
    chenP_lt n h, chenQ_lt n h⟩

theorem chen_amo (n) (x) : AMO n x <-> exists y, CNF.eval (comb n x y) (chen n).cls = true := by
  exact ⟨(chen n).complete x, fun ⟨y, hy⟩ => (chen n).sound x y hy⟩

#print axioms pairwise_len
#print axioms seqCounter_len
#print axioms product_len
#print axioms product_aux
#print axioms chen_rec
#print axioms chen_amo

theorem chen_len_eq (n : Nat) (h : 5 ≤ n) :
    (chen n).cls.length = 2 * n + (chen (chenP n)).cls.length + (chen (chenQ n)).cls.length := by
  rw [chen_step n h, product_len]

/-- DIMACS CNF uses signed, one-based variable numbers and a zero after each clause. -/
def toDimacs (n : Nat) (e : Enc n) : String :=
  let literal := fun l : Lit => (if l.pos then "" else "-") ++ toString (l.v + 1) ++ " "
  let line := fun c : Clause => String.join (c.map literal) ++ "0\n"
  s!"p cnf {n + e.aux} {e.cls.length}\n" ++ String.join (e.cls.map line)

def chen20Dimacs := toDimacs 20 (chen 20)

-- #eval IO.print chen20Dimacs

-- Rows give (inputs, clauses, auxiliaries).
/-
#eval [10, 25, 100, 400].map fun n =>
  let e := chen n
  (n, e.cls.length, e.aux)

[(10, 29, 7), (25, 78, 20), (100, 258, 34), (400, 920, 68)]
-/

end Amo
