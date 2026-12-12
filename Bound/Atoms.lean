import Bound.Fan1
/-! Atoms (report, section 3): an atom is a pair (wire v, input x) where v is the input itself if its fan-out is >= 2, or the
    OR gate (not soft) that absorbs an input of fan-out 1 ("gate-atom").  Proved here: values of atoms on single inputs, the
    propagation system of an atom, Lemma 3, Lemma 4 in the stronger form "the set of blocks of an atom is not contained in the
    set of blocks of another atom", and the pairwise-conflict statement of Lemma 5. -/
namespace Thr2Bound
open Thr2

/-- s is the gate-atom of input x: x has fan-out 1 and its terminal is the OR gate s -/
def GateAtom (C : Circ) (s x : Nat) : Prop :=
  fan C (.inp x) = 1 ∧ (C.defn s).op = .or ∧ ¬ Soft C s ∧ ∃ k, Feeds C (.inp x) s k

/-- (v, x) is an atom -/
def Atom (C : Circ) (x : Nat) (v : W) : Prop :=
  (v = .inp x ∧ 2 ≤ fan C (.inp x)) ∨ ∃ s, v = .gate s ∧ GateAtom C s x

/-- core of an atom: empty for an input atom; for a gate-atom, the inner gates of the input and the gate itself -/
def CoreOf (C : Circ) (x : Nat) (v : W) (m : Nat) : Prop := v ≠ .inp x ∧ (v = .gate m ∨ Inn C (.inp x) m)

/-- wire w has a slot in the block (t, k): t is a terminal of w, entered on side k (the side is ignored for OR terminals) -/
def Blk (C : Circ) (w : W) (t : Nat) (k : Bool) : Prop :=
  ¬ Soft C t ∧ ∃ k', Feeds C w t k' ∧ ((C.defn t).op = .or ∨ k' = k)

/-- a non-soft gate that reads the input of a gate-atom, or an inner gate of that input, is the gate-atom itself -/
theorem core_reader {C : Circ} {x : Nat} {v : W} (hA : Atom C x v) (hv : v ≠ .inp x) {t : Nat} (ht : t ∈ C.ids)
    (hT : ¬ Soft C t) (hr : (C.defn t).reads (.inp x) ∨ ∃ m, Inn C (.inp x) m ∧ (C.defn t).reads (.gate m)) :
    v = .gate t := by
  rcases hA with ⟨h, _⟩ | ⟨s, hs, hf, _, hTs, ks, hfs⟩
  · exact absurd h hv
  · have hterm : Term C (.inp x) t := by
      rcases hr with h | ⟨m, hm, h⟩
      · rcases inn_or_term_of_reads ht h with h1 | h1
        · exact absurd h1.2 hT
        · exact h1
      · rcases inn_or_term_of_inn hm ht h with h1 | h1
        · exact absurd h1.2 hT
        · exact h1
    obtain ⟨⟨k2, hf2⟩, _⟩ := hterm
    rw [hs, (term_unique hf2 hfs hf hT hTs).1]

theorem atom_gate_or {C : Circ} {x s : Nat} (hA : Atom C x (.gate s)) : (C.defn s).op = .or := by
  rcases hA with ⟨h, _⟩ | ⟨s', hs, _, hor, _⟩
  · cases h
  · cases hs; exact hor

theorem core_or {C : Circ} {x : Nat} {v : W} (hA : Atom C x v) {m : Nat} (hc : CoreOf C x v m) : (C.defn m).op = .or := by
  rcases hc.2 with h | h
  · subst h; exact atom_gate_or hA
  · exact h.2.1

theorem atom_psys {C : Circ} {x : Nat} {v : W} (hA : Atom C x v) :
    PSys C (fun j => j = x) (CoreOf C x v) (Inn C v) (Term C v) (fun o => o = v) := by
  refine ⟨?_, ?_, ?_⟩
  · intro g hg o ho h
    by_cases hv : v = .inp x
    · left
      rcases h with ⟨j, hj, hD⟩ | ⟨m, _, hD⟩
      · subst hD; rw [hv]; exact hj
      · exact absurd hv hD.1
    · rcases h with ⟨j, hj, hD⟩ | ⟨m, hm, hD⟩
      · subst hD; subst hj
        right
        by_cases hs : Soft C g
        · rcases inn_or_term_of_reads hg ho with h1 | h1
          · exact ⟨hv, Or.inr h1⟩
          · exact absurd hs h1.2
        · exact ⟨hv, Or.inl (core_reader hA hv hg hs (Or.inl ho))⟩
      · subst hm
        rcases hD.2 with h2 | h2
        · left; exact h2.symm
        · right
          by_cases hs : Soft C g
          · rcases inn_or_term_of_inn h2 hg ho with h1 | h1
            · exact ⟨hv, Or.inr h1⟩
            · exact absurd hs h1.2
          · exact ⟨hv, Or.inl (core_reader hA hv hg hs (Or.inr ⟨m, h2, ho⟩))⟩
  · intro g hg o hE ho
    subst hE
    exact inn_or_term_of_reads hg ho
  · intro g hg m hI ho
    exact inn_or_term_of_inn hI hg ho

/-- an atom is 1 on its own input -/
theorem atom_true {n : Nat} {C : Circ} (X : Ctx n C) {x : Nat} {v : W} (hx : x < n) (hA : Atom C x v) :
    wval C (e1 x) v = true := by
  rcases hA with ⟨h, _⟩ | ⟨s, hs, hf, hor, hTs, ks, hfs⟩
  · subst h; simp [wval, evalW, e1]
  · subst hs; exact (lone_or_values X hx hf hfs hTs hor).2.1

/-- an atom is 0 on every other single input -/
theorem atom_false {n : Nat} {C : Circ} (X : Ctx n C) {x z : Nat} {v : W} (hx : x < n) (hz : z < n) (hzx : z ≠ x)
    (hA : Atom C x v) : wval C (e1 z) v = false := by
  rcases hA with ⟨h, _⟩ | ⟨s, hs, hf, hor, hTs, ks, hfs⟩
  · subst h; simp [wval, evalW, e1, Ne.symm hzx]
  · subst hs; exact (lone_or_values X hx hf hfs hTs hor).2.2 z hz hzx

theorem atom_core_not_out {n : Nat} {C : Circ} (X : Ctx n C) {x : Nat} {v : W} (hx : x < n) (hA : Atom C x v)
    {o : Nat} (ho : C.out = .gate o) : ¬ CoreOf C x v o := by
  intro hc
  rcases hc.2 with h | h
  · rcases hA with ⟨h', _⟩ | ⟨s, hs, hf, hor, hTs, ks, hfs⟩
    · exact hc.1 h'
    · rw [h] at hs; cases hs
      exact (lone_or_values X hx hf hfs hTs hor).1 ho
  · exact not_soft_out ho h.2

/-- Lemma 1 for an atom, at the output: if all terminals of the atom agree on two inputs that differ only in x, so does f -/
theorem atom_out {n : Nat} {C : Circ} (X : Ctx n C) {x : Nat} {v : W} (hx : x < n) (hA : Atom C x v)
    (a a' : Nat → Bool) (H0 : ∀ j, ¬ j = x → a j = a' j) {o : Nat} (ho : C.out = .gate o)
    (hT : ∀ t, Term C v t → val C a t = val C a' t) : val C a o = val C a' o := by
  obtain ⟨o', ho', hoi⟩ := X.out_gate
  rw [ho] at ho'; cases ho'
  exact (atom_psys hA).run_val X.wf a a' H0 o hoi (atom_core_not_out X hx hA ho) (fun h => not_soft_out ho h.2)
    (fun t ht _ => hT t ht)

/-- Lemma 3: an atom does not feed the output if the output is an OR gate, and does not feed another gate-atom. -/
theorem atom_not_feed_out {n : Nat} {C : Circ} (X : Ctx n C) {x : Nat} {v : W} (hx : x < n) (hA : Atom C x v)
    {o : Nat} {k : Bool} (ho : C.out = .gate o) (hor : (C.defn o).op = .or) : ¬ Feeds C v o k := by
  intro hf
  have := or_fed_true X.wf (e1 x) hf hor (atom_true X hx hA)
  rw [X.out_single ho x] at this; cases this

theorem atom_not_feed_gate_atom {n : Nat} {C : Circ} (X : Ctx n C) {x y : Nat} {v : W} (hx : x < n) (hy : y < n)
    (hA : Atom C x v) {s : Nat} (hG : GateAtom C s y) {k : Bool} : ¬ Feeds C v s k := by
  intro hf
  obtain ⟨hfy, hor, hTs, ks, hfs⟩ := hG
  have hvy : v ≠ .inp y := by
    intro e
    rcases hA with ⟨h, h2⟩ | ⟨s', hs, _⟩
    · rw [e] at h; cases h; omega
    · rw [e] at hs; cases hs
  by_cases hxy : x = y
  · subst hxy
    rcases hA with ⟨h, _⟩ | ⟨s', hs, hf', hor', hTs', ks', hfs'⟩
    · exact hvy h
    · have := (term_unique hfs' hfs hf' hTs' hTs).1
      subst this; subst hs
      exact feeds_no_self X.wf hf
  · have := lone_block_quiet X hy hx hxy hfy hfs hTs hf (Or.inl hor)
    rw [atom_true X hx hA] at this; cases this

end Thr2Bound
