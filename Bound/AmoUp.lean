import Bound.Amo
namespace Amo

def Lit.neg (l : Lit) : Lit := ⟨l.v, !l.pos⟩

/-- unit propagation: literals derivable from the assumptions A by repeatedly using a clause all of whose other
    literals are already known false -/
inductive Derives (f : CNF) (A : List Lit) : Lit → Prop
  | assume (l : Lit) : l ∈ A → Derives f A l
  | unit (c : Clause) (l : Lit) : c ∈ f → l ∈ c → (∀ m ∈ c, m ≠ l → Derives f A m.neg) → Derives f A l

/-- the derivation is sound: it only derives literals true in every model of f that satisfies the assumptions -/
theorem derives_sound (f : CNF) (A : List Lit) (l : Lit) (h : Derives f A l) (a : Nat → Bool)
    (hf : CNF.eval a f = true) (hA : ∀ m ∈ A, Lit.eval a m = true) : Lit.eval a l = true := by
  induction h with
  | assume m hm => exact hA m hm
  | unit c l hc _ _ ih =>
    obtain ⟨m, hm, ht⟩ := List.any_eq_true.mp (List.all_eq_true.mp hf c hc)
    by_cases he : m = l
    · exact he ▸ ht
    have hn := ih m hm he
    cases hp : m.pos <;> simp [Lit.eval, Lit.neg, hp] at ht hn <;> simp [ht] at hn

/-- propagation completeness for at-most-one: after one input is set true, unit propagation sets every other input false -/
def UpComplete (n : Nat) (e : Enc n) : Prop :=
  ∀ i j, i < n → j < n → i ≠ j → Derives e.cls [⟨i, true⟩] ⟨j, false⟩

private theorem Derives.cut {f : CNF} {A B : List Lit} {l : Lit}
    (d : Derives f A l) (h : ∀ m ∈ A, Derives f B m) : Derives f B l := by
  induction d with
  | assume m hm => exact h m hm
  | unit c l hc hl _ ih => exact .unit c l hc hl ih

/-- A binary implication propagates in both directions, with signs reversed on the way back. -/
private structure Implication (f : CNF) (u v : Lit) : Prop where
  forward : ∀ {A}, Derives f A u → Derives f A v
  backward : ∀ {A}, Derives f A v.neg → Derives f A u.neg

private theorem Implication.of_clause {f : CNF} {u v : Lit}
    (hc : [u.neg, v] ∈ f) : Implication f u v := by
  constructor
  · intro A hu
    refine .unit _ _ hc (by simp) ?_
    intro m hm ne
    rcases List.mem_cons.mp hm with rfl | hm
    · simpa [Lit.neg] using hu
    · exact (ne (List.mem_singleton.mp hm)).elim
  · intro A hv
    refine .unit _ _ hc (by simp) ?_
    intro m hm ne
    have he := List.mem_singleton.mp ((List.mem_cons.mp hm).resolve_left ne)
    exact he.symm ▸ hv

-- The list used by all three encodings to generate binary clauses.
private def upLinks (k : Nat) (s t : Nat → Nat) (b : Bool) : CNF :=
  (List.range k).map fun i => [⟨s i, false⟩, ⟨t i, b⟩]

private theorem link_mem {k i : Nat} (s t : Nat → Nat) (b : Bool) (hi : i < k) :
    [⟨s i, false⟩, ⟨t i, b⟩] ∈ upLinks k s t b :=
  List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩

private theorem up_of_ordered {n : Nat} {e : Enc n}
    (pair : ∀ i j, i < j → j < n → Implication e.cls ⟨i, true⟩ ⟨j, false⟩) :
    UpComplete n e := by
  intro i j hi hj ne
  have d : Derives e.cls [⟨i, true⟩] ⟨i, true⟩ := .assume _ (by simp)
  by_cases lt : i < j
  · exact (pair i j lt hj).forward d
  · exact (pair j i (by omega) hi).backward d

theorem pairwise_up (n : Nat) : UpComplete n (pairwise n) := by
  apply up_of_ordered
  intro i j lt hj
  apply Implication.of_clause
  change _ ∈ (List.range n).flatMap (fun k => upLinks k id (fun _ => k) false)
  exact List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, link_mem id (fun _ => j) false lt⟩

private theorem Implication.trans {f : CNF} {u v w : Lit}
    (a : Implication f u v) (b : Implication f v w) : Implication f u w :=
  ⟨fun d => b.forward (a.forward d), fun d => a.backward (b.backward d)⟩

theorem seqCounter_up (n : Nat) (h : 2 ≤ n) : UpComplete n (seqCounter n h) := by
  let f := upLinks (n-1) id (fun i => n+i) true ++
    upLinks (n-2) (fun i => n+i) (fun i => n+(i+1)) true ++
    upLinks (n-1) (fun i => i+1) (fun i => n+i) false
  apply up_of_ordered
  intro i j lt hj
  cases j with
  | zero => omega
  | succ j =>
    -- Compose the implications from x_i through the prefix flags up to s_j.
    have flags (k : Nat) (le : i ≤ k) (hk : k < n-1) :
        Implication f ⟨i, true⟩ ⟨n+k, true⟩ := by
      induction le with
      | refl =>
        apply Implication.of_clause
        simp only [f, List.mem_append]
        exact .inl (.inl (link_mem id (fun a => n+a) true hk))
      | @step k _ ih =>
        apply (ih (by omega)).trans
        apply Implication.of_clause
        simp only [f, List.mem_append]
        exact .inl (.inr (link_mem (fun a => n+a) (fun a => n+(a+1)) true
          (show k < n-2 by omega)))
    have test : Implication f ⟨j+1, true⟩ ⟨n+j, false⟩ := by
      apply Implication.of_clause
      simp only [f, List.mem_append]
      exact .inr (link_mem (fun a => a+1) (fun a => n+a) false (show j < n-1 by omega))
    exact (flags j (by omega) (by omega)).trans ⟨test.backward, test.forward⟩

private def renameLit (r : Nat → Nat) (l : Lit) : Lit := { l with v := r l.v }

/-- Transport a derivation into a CNF containing the renamed clauses. -/
private theorem Derives.rename_into {f g : CNF} {A : List Lit} {l : Lit}
    (d : Derives f A l) (r : Nat → Nat) (sub : ∀ c ∈ CNF.rename r f, c ∈ g) :
    Derives g (A.map (renameLit r)) (renameLit r l) := by
  induction d with
  | assume m hm => exact .assume _ (List.mem_map.mpr ⟨m, hm, rfl⟩)
  | unit c l hc hl _ ih =>
    refine .unit (c.map (renameLit r)) _ (sub _ (List.mem_map.mpr ⟨c, hc, rfl⟩))
      (List.mem_map.mpr ⟨l, hl, rfl⟩) ?_
    intro m hm ne
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hm
    exact ih u hu (fun he => ne (congrArg (renameLit r) he))

private def upRelocate (m start fresh v : Nat) : Nat :=
  if v < m then start + v else fresh + (v - m)

/-- Project to a row or column, propagate there, then use the second link backwards. -/
private theorem axis_up {n m i j : Nat} {e : Enc m} {f : CNF}
    (t : Nat → Nat) (start fresh : Nat) (h : UpComplete m e)
    (links : ∀ c ∈ upLinks n id (fun k => start + t k) true, c ∈ f)
    (sub : ∀ c ∈ CNF.rename (upRelocate m start fresh) e.cls, c ∈ f)
    (hi : i < n) (hj : j < n) (ti : t i < m) (tj : t j < m) (ne : t i ≠ t j) :
    Derives f [⟨i, true⟩] ⟨j, false⟩ := by
  have link (k : Nat) (hk : k < n) : Implication f ⟨k, true⟩ ⟨start + t k, true⟩ :=
    Implication.of_clause (links _ (link_mem id (fun a => start + t a) true hk))
  have d := (h (t i) (t j) ti tj ne).rename_into (upRelocate m start fresh) sub
  simp only [List.map_cons, List.map_nil, renameLit, upRelocate, ti, tj, ite_true] at d
  apply (link j hj).backward
  apply d.cut
  intro l hl
  obtain rfl := List.mem_singleton.mp hl
  exact (link i hi).forward (.assume _ (by simp))

theorem product_up (n p q : Nat) (hq : 0 < q) (hn : n ≤ p * q) (e1 : Enc p) (e2 : Enc q)
    (h1 : UpComplete p e1) (h2 : UpComplete q e2) : UpComplete n (product n p q hq hn e1 e2) := by
  let f := upLinks n id (fun k => n + k / q) true ++
    upLinks n id (fun k => n + p + k % q) true ++
    CNF.rename (upRelocate p n (n+p+q)) e1.cls ++
    CNF.rename (upRelocate q (n+p) (n+p+q+e1.aux)) e2.cls
  intro i j hi hj ne
  change Derives f [⟨i, true⟩] ⟨j, false⟩
  by_cases r : i / q = j / q
  · have c : i % q ≠ j % q := by
      intro eq
      apply ne
      calc
        i = q * (i/q) + i%q := (Nat.div_add_mod i q).symm
        _ = q * (j/q) + j%q := by rw [r, eq]
        _ = j := Nat.div_add_mod j q
    refine axis_up (fun k => k % q) (n+p) (n+p+q+e1.aux) h2 ?_ ?_ hi hj
      (Nat.mod_lt i hq) (Nat.mod_lt j hq) c
    · intro a ha
      simp only [f, List.mem_append]
      exact .inl (.inl (.inr ha))
    · intro a ha
      simp only [f, List.mem_append]
      exact .inr ha
  · have row {k : Nat} (hk : k < n) : k / q < p :=
      (Nat.div_lt_iff_lt_mul hq).mpr (Nat.lt_of_lt_of_le hk hn)
    refine axis_up (fun k => k / q) n (n+p+q) h1 ?_ ?_ hi hj (row hi) (row hj) r
    · intro a ha
      simp only [f, List.mem_append]
      exact .inl (.inl (.inl ha))
    · intro a ha
      simp only [f, List.mem_append]
      exact .inl (.inr ha)

theorem chen_up (n : Nat) : UpComplete n (chen n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases small : n ≤ 4
    · rw [chen_small n small]
      exact pairwise_up n
    · obtain ⟨p, q, hq, hn, eq, hp, hq'⟩ := chen_rec n (by omega)
      rw [eq]
      exact product_up n p q hq hn (chen p) (chen q) (ih p hp) (ih q hq')

/-- consequence: two true inputs give a unit-propagation conflict (derive both signs of some variable) -/
theorem up_pair_conflict (n : Nat) (e : Enc n) (h : UpComplete n e) (i j : Nat) (hi : i < n) (hj : j < n)
    (hij : i ≠ j) : Derives e.cls [⟨i, true⟩, ⟨j, true⟩] ⟨j, false⟩ ∧ Derives e.cls [⟨i, true⟩, ⟨j, true⟩] ⟨j, true⟩ := by
  refine ⟨(h i j hi hj hij).cut ?_, .assume _ (by simp)⟩
  intro m hm
  exact .assume _ (List.mem_cons.mpr (.inl (List.mem_singleton.mp hm)))

#print axioms derives_sound
#print axioms pairwise_up
#print axioms seqCounter_up
#print axioms product_up
#print axioms chen_up
#print axioms up_pair_conflict

end Amo
