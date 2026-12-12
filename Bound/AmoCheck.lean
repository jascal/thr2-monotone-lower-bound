import Bound.Amo
import Bound.AmoUp
namespace Amo

-- Lit.neg is the same definition as in the statement file; it comes from Bound.AmoUp here
abbrev Asg := List Lit
def Asg.has (a : Asg) (l : Lit) : Bool := a.any (fun m => m.v == l.v && m.pos == l.pos)

inductive St | sat | conflict | unit (l : Lit) | open_

def clauseSt (a : Asg) (c : Clause) : St :=
  if c.any (fun l => a.has l) then St.sat
  else
    match c.filter (fun l => !(a.has l.neg)) with
    | [] => St.conflict
    | [l] => St.unit l
    | _ => St.open_

/-- one pass over the clauses; `none` = conflict -/
def round (f : CNF) (a : Asg) : Option Asg :=
  f.foldlM (fun acc c =>
    match clauseSt acc c with
    | St.conflict => none
    | St.unit l => some (if acc.has l then acc else l :: acc)
    | _ => some acc) a

/-- repeated passes with a fuel bound; `none` = a conflict was derived -/
def propagate (f : CNF) : Nat → Asg → Option Asg
  | 0, a => some a
  | k + 1, a =>
    match round f a with
    | none => none
    | some a' => if a'.length = a.length then some a' else propagate f k a'

def upConflict (f : CNF) (fuel : Nat) (A : Asg) : Bool := (propagate f fuel A).isNone

private theorem mem_of_has {a : Asg} {l : Lit} (h : a.has l = true) : l ∈ a := by
  simp only [Asg.has, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨v, p⟩, hm, hv, hp⟩ := h
  cases l
  simp only at hv hp
  subst v p
  exact hm

-- A true literal survives the filter, so a singleton survivor must be true.
private theorem clauseSt_sound {τ : Nat → Bool} {a : Asg} {c : Clause}
    (ha : ∀ l ∈ a, Lit.eval τ l = true) (hc : Clause.eval τ c = true) :
    match clauseSt a c with
    | .conflict => False
    | .unit l => Lit.eval τ l = true
    | _ => True := by
  obtain ⟨l, hl, ht⟩ := List.any_eq_true.mp hc
  have keep : l ∈ c.filter (fun m => !(a.has m.neg)) := by
    refine List.mem_filter.mpr ⟨hl, ?_⟩
    simp
    apply Bool.eq_false_iff.mpr
    intro h
    have hn := ha _ (mem_of_has h)
    cases hp : l.pos <;> simp [Lit.neg, Lit.eval, hp] at ht hn <;> simp [ht] at hn
  unfold clauseSt
  by_cases sat : c.any (fun m => a.has m) = true
  · rw [ite_eq_left sat]
    trivial
  rw [ite_eq_right sat]
  generalize c.filter (fun m => !(a.has m.neg)) = rest at keep ⊢
  cases rest with
  | nil => simp at keep
  | cons m ms =>
    cases ms with
    | nil =>
      rw [List.mem_singleton] at keep
      exact keep ▸ ht
    | cons => trivial

private theorem round_sound {τ : Nat → Bool} {f : CNF} {a : Asg}
    (hf : CNF.eval τ f = true) (ha : ∀ l ∈ a, Lit.eval τ l = true) :
    ∃ b, round f a = some b ∧ ∀ l ∈ b, Lit.eval τ l = true := by
  induction f generalizing a with
  | nil => exact ⟨a, rfl, ha⟩
  | cons c f ih =>
    simp only [CNF.eval, List.all_cons, Bool.and_eq_true] at hf
    have hs := clauseSt_sound ha hf.1
    unfold round
    rw [List.foldlM_cons]
    generalize clauseSt a c = st at hs ⊢
    cases st with
    | conflict => exact False.elim hs
    | sat | open_ => exact ih hf.2 ha
    | unit l =>
      apply ih hf.2 (a := if a.has l then a else l :: a)
      split
      · exact ha
      · exact List.forall_mem_cons.mpr ⟨hs, ha⟩

/-- no model of f extends the assumptions when propagation finds a conflict -/
theorem propagate_sound (f : CNF) (k : Nat) (A : Asg) (h : propagate f k A = none)
    (τ : Nat → Bool) (hf : CNF.eval τ f = true) : ¬ (∀ l ∈ A, Lit.eval τ l = true) := by
  intro ha
  induction k generalizing A with
  | zero => simp [propagate] at h
  | succ k ih =>
    obtain ⟨b, hb, ht⟩ := round_sound hf ha
    simp only [propagate, hb] at h
    split at h
    · contradiction
    · exact ih b h ht

/-- the n + 1 admissible input assignments: k < n sets exactly input k, k = n sets none -/
def inputAsg (n k : Nat) : Nat → Bool := fun v => if k < n then decide (v = k) else false

/-- a checker for a claimed at-most-one encoding with aux auxiliary variables (numbered n .. n+aux-1) and an auxiliary
    assignment `wit.getD k []` (variable n + t is its t-th entry) for each of the n + 1 admissible inputs -/
def checkEnc (n aux : Nat) (f : CNF) (wit : List (List Bool)) : Bool :=
  (f.all fun c => c.all fun l => decide (l.v < n + aux)) &&
  ((List.range n).all fun i => (List.range n).all fun j =>
      decide (j ≤ i) || upConflict f (n + aux + 2) [⟨i, true⟩, ⟨j, true⟩]) &&
  decide (wit.length = n + 1) &&
  ((List.range (n + 1)).all fun k =>
      CNF.eval (comb n (inputAsg n k) (fun v => (wit.getD k []).getD (v - n) false)) f)

private def Bounded (m : Nat) (f : CNF) : Prop :=
  ∀ c ∈ f, ∀ l ∈ c, l.v < m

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

private theorem inputAsg_covers {n : Nat} {x : Nat → Bool} (hx : AMO n x) :
    ∃ k, k < n + 1 ∧ ∀ i, i < n → inputAsg n k i = x i := by
  by_cases h : ∃ k, k < n ∧ x k = true
  · obtain ⟨k, hk, xk⟩ := h
    refine ⟨k, Nat.lt_succ_of_lt hk, ?_⟩
    intro i hi
    by_cases e : i = k
    · simp [inputAsg, hk, e, xk]
    · have xi := Bool.eq_false_iff.mpr fun ht => e (hx i k hi hk ht xk)
      simp [inputAsg, hk, e, xi]
  · refine ⟨n, Nat.lt_succ_self n, ?_⟩
    intro i hi
    have xi := Bool.eq_false_iff.mpr fun ht => h ⟨i, hi, ht⟩
    simp [inputAsg, xi]

theorem checkEnc_sound (n aux : Nat) (f : CNF) (wit : List (List Bool)) (h : checkEnc n aux f wit = true) :
    ∃ e : Enc n, e.cls = f ∧ e.aux = aux := by
  simp only [checkEnc, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, decide_eq_true_eq, upConflict, Option.isNone_iff_eq_none] at h
  obtain ⟨⟨⟨bounds, pairs⟩, _⟩, models⟩ := h
  refine ⟨⟨aux, f, bounds, ?_, ?_⟩, rfl, rfl⟩
  · intro x y hf
    have exclude (i j : Nat) (ij : i < j) (hj : j < n)
        (xi : x i = true) (xj : x j = true) : False := by
      have hi := Nat.lt_trans ij hj
      have conflict := (pairs i hi j hj).resolve_left (Nat.not_le_of_gt ij)
      apply propagate_sound f _ _ conflict (comb n x y) hf
      simp [Lit.eval, comb, hi, hj, xi, xj]
    intro i j hi hj xi xj
    exact Nat.le_antisymm (Nat.le_of_not_gt fun lt => exclude j i lt hi xj xi)
      (Nat.le_of_not_gt fun lt => exclude i j lt hj xi xj)
  · intro x hx
    obtain ⟨k, hk, agree⟩ := inputAsg_covers hx
    refine ⟨fun v => (wit.getD k []).getD (v - n) false, eval_transfer bounds ?_ (models k hk)⟩
    intro i _
    unfold comb
    split
    · exact agree i ‹i < n›
    · rfl

#print axioms propagate_sound
#print axioms checkEnc_sound

end Amo
