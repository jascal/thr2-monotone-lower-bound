import Bound.Slots
/-! The partition of the inputs used in the count: lost, heavy atom (fan-out >= 3), and four classes of normal atoms
    (fan-out 2):  P1 = two OR terminals, both in B* ("root-root");  P2 = an OR terminal in B* and an AND terminal ("root-AND");
    P3 = some OR terminal fed by no other atom;  P4 = two different AND terminals ("AND-AND").
    B* = `Star` = OR gates (not soft) fed by atoms of two different inputs; `Single` = OR gates (not soft) fed by atoms of exactly
    one input.  The classification needs one more minimality fact, `NoTwin`: no normal atom has a single AND gate as its only
    terminal (a consequence of the minimality facts M3 and M4 of the report). -/
namespace Thr2Bound
open Thr2

/-- wire v has the OR gate s (not soft) as a terminal: a slot of v lies in the root block of s -/
def OrT (C : Circ) (v : W) (s : Nat) : Prop := (∃ k, Feeds C v s k) ∧ (C.defn s).op = .or ∧ ¬ Soft C s

/-- s is in B*: an OR gate, not soft, fed by atoms of two different inputs -/
def Star (C : Circ) (n : Nat) (s : Nat) : Prop :=
  (C.defn s).op = .or ∧ ¬ Soft C s ∧
    ∃ x x' v v' k k', x < n ∧ x' < n ∧ x ≠ x' ∧ Atom C x v ∧ Atom C x' v' ∧ Feeds C v s k ∧ Feeds C v' s k'

/-- an OR gate, not soft, fed by an atom, but not in B* -/
def Single (C : Circ) (n : Nat) (s : Nat) : Prop :=
  (C.defn s).op = .or ∧ ¬ Soft C s ∧ (∃ x v k, x < n ∧ Atom C x v ∧ Feeds C v s k) ∧ ¬ Star C n s

def Normal (C : Circ) (x : Nat) : Prop := Atom C x (aw C x) ∧ fan C (aw C x) = 2

def P1 (C : Circ) (n : Nat) (x : Nat) : Prop :=
  Normal C x ∧ ∃ s s', s ≠ s' ∧ OrT C (aw C x) s ∧ OrT C (aw C x) s' ∧ Star C n s ∧ Star C n s'

def P2 (C : Circ) (n : Nat) (x : Nat) : Prop :=
  Normal C x ∧ ∃ s h k, Star C n s ∧ RootAnd C s x (aw C x) h k

def P3 (C : Circ) (n : Nat) (x : Nat) : Prop :=
  Normal C x ∧ ∃ s, OrT C (aw C x) s ∧ Single C n s

def P4 (C : Circ) (x : Nat) : Prop :=
  Normal C x ∧ (∀ t, Term C (aw C x) t → (C.defn t).op = .and) ∧
    ∃ h h' k k', h ≠ h' ∧ Feeds C (aw C x) h k ∧ Feeds C (aw C x) h' k' ∧ (C.defn h).op = .and ∧ (C.defn h').op = .and

/-- the remaining minimality fact: no normal atom has one AND gate as its only terminal -/
def NoTwin (C : Circ) (n : Nat) : Prop :=
  ∀ x, x < n → ∀ v, Atom C x v → fan C v = 2 → ∀ h, (C.defn h).op = .and → (∀ t, Term C v t → t = h) → False

theorem star_other {C : Circ} {n s : Nat} (hS : Star C n s) (x : Nat) :
    ∃ x' w k, x' < n ∧ x' ≠ x ∧ Atom C x' w ∧ Feeds C w s k := by
  obtain ⟨_, _, x1, x2, v1, v2, k1, k2, h1, h2, hne, a1, a2, f1, f2⟩ := hS
  by_cases e : x1 = x
  · exact ⟨x2, v2, k2, h2, fun e' => hne (e.trans e'.symm), a2, f2⟩
  · exact ⟨x1, v1, k1, h1, e, a1, f1⟩

/-- an OR gate (not soft) fed by an atom is in B* or single -/
theorem star_or_single {C : Circ} {n x s : Nat} {v : W} {k : Bool} (hx : x < n) (hA : Atom C x v) (hf : Feeds C v s k)
    (hor : (C.defn s).op = .or) (hT : ¬ Soft C s) : Star C n s ∨ Single C n s := by
  by_cases h : Star C n s
  · exact Or.inl h
  · exact Or.inr ⟨hor, hT, ⟨x, v, k, hx, hA, hf⟩, h⟩

/-- the classification of the inputs -/
theorem classify {n : Nat} {C : Circ} (X : Ctx n C) (hNT : NoTwin C n) {x : Nat} (hx : x < n) :
    Lost C x ∨ (Atom C x (aw C x) ∧ 3 ≤ fan C (aw C x)) ∨ P1 C n x ∨ P2 C n x ∨ P3 C n x ∨ P4 C x := by
  rcases var_cases X hx with hA | hL
  · have h2 := atom_fan_ge_two X hx hA
    by_cases h3 : 3 ≤ fan C (aw C x)
    · exact Or.inr (Or.inl ⟨hA, h3⟩)
    · have hf2 : fan C (aw C x) = 2 := by omega
      have hN : Normal C x := ⟨hA, hf2⟩
      right; right
      by_cases hOr : ∃ s, OrT C (aw C x) s
      · obtain ⟨s, ⟨ks, hfs⟩, hor, hTs⟩ := hOr
        rcases star_or_single hx hA hfs hor hTs with hS | hS
        · by_cases hoth : ∃ t, Term C (aw C x) t ∧ t ≠ s
          · obtain ⟨t, ⟨⟨kt, hft⟩, hTt⟩, hts⟩ := hoth
            rcases op_cases (C.defn t) with hand | hor'
            · -- root-AND
              right; left
              refine ⟨hN, s, t, kt, hS, ⟨hA, ⟨ks, hfs⟩, hor, hft, hand, ?_, ?_⟩⟩
              · intro t' ⟨⟨k', hf'⟩, hT'⟩
                rcases fan2_incidences hf2 hfs hft hf' hTs hTt hT' with e | e | e
                · exact absurd e.1.symm hts
                · exact Or.inl e.1.symm
                · exact Or.inr e.1.symm
              · intro hf'
                rcases fan2_incidences hf2 hfs hft hf' hTs hTt hTt with e | e | e
                · exact absurd e.1.symm hts
                · exact absurd e.1.symm hts
                · have := e.2; cases kt <;> cases this
            · rcases star_or_single hx hA hft hor' hTt with hS' | hS'
              · left
                exact ⟨hN, s, t, Ne.symm hts, ⟨⟨ks, hfs⟩, hor, hTs⟩, ⟨⟨kt, hft⟩, hor', hTt⟩, hS, hS'⟩
              · right; right; left
                exact ⟨hN, t, ⟨⟨kt, hft⟩, hor', hTt⟩, hS'⟩
          · -- the only terminal is s: contradiction with another atom feeding s
            obtain ⟨x', w, k', hx', hne, hA', hfw⟩ := star_other hS x
            refine absurd (atom_blocks_not_subset X hx' hx hne hA' hA ?_) (fun h => h)
            intro t k hb
            obtain ⟨hns, k2, hf2', _⟩ := hb
            have : t = s := Classical.byContradiction fun hc => hoth ⟨t, ⟨⟨k2, hf2'⟩, hns⟩, hc⟩
            subst this
            exact ⟨hns, k', hfw, Or.inl hor⟩
        · right; right; left
          exact ⟨hN, s, ⟨⟨ks, hfs⟩, hor, hTs⟩, hS⟩
      · -- all terminals are AND gates
        have hall : ∀ t, Term C (aw C x) t → (C.defn t).op = .and := by
          intro t ⟨hf, hT⟩
          rcases op_cases (C.defn t) with hand | hor
          · exact hand
          · exact absurd ⟨t, hf, hor, hT⟩ hOr
        obtain ⟨h, k, hfh, hTh⟩ := exists_term X.wf (w := aw C x) (by omega)
        have handh := hall h ⟨⟨k, hfh⟩, hTh⟩
        by_cases hoth : ∃ t, Term C (aw C x) t ∧ t ≠ h
        · obtain ⟨t, ⟨⟨kt, hft⟩, hTt⟩, hth⟩ := hoth
          right; right; right
          exact ⟨hN, hall, h, t, k, kt, Ne.symm hth, hfh, hft, handh, hall t ⟨⟨kt, hft⟩, hTt⟩⟩
        · exact absurd (hNT x hx (aw C x) hA hf2 h handh
            (fun t ht => Classical.byContradiction fun hc => hoth ⟨t, ht, hc⟩)) (fun h => h)
  · exact Or.inl hL

end Thr2Bound
