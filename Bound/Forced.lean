import Bound.Inject
/-! The forced state of a gate s (all inputs 0, gate s set to 1, everything else evaluated), Lemma 6 (i)-(iii), Lemma 7 and
    Lemma 8 (a), (b), (c), (d), (e) of the report.  "Root-AND atom at s" = `RootAnd C s x v h k`: the atom (v, x) feeds the OR gate s
    and side k of the AND gate h, has no other terminal, and does not feed the other side of h. -/
namespace Thr2Bound
open Thr2

/-- the forced valuation of gate s -/
noncomputable def fval (C : Circ) (s : Nat) : Nat → Bool :=
  open Classical in
  if h : ∃ v : Nat → Bool, v s = true ∧ ∀ id ∈ C.ids, id ≠ s → v id = evalG e0 v (C.defn id) then Classical.choose h
  else fun _ => false

theorem fval_spec {C : Circ} (hWF : C.WF) (s : Nat) :
    fval C s s = true ∧ ∀ id ∈ C.ids, id ≠ s → fval C s id = evalG e0 (fval C s) (C.defn id) := by
  have h : ∃ v : Nat → Bool, v s = true ∧ ∀ id ∈ C.ids, id ≠ s → v id = evalG e0 v (C.defn id) := by
    obtain ⟨v, hF, hv⟩ := exists_val_free C hWF e0 (fun id => id = s) (fun _ => true)
    exact ⟨v, hF s rfl, fun id hid hne => hv id hid hne⟩
  unfold fval
  split
  · rename_i h'; exact Classical.choose_spec h'
  · rename_i h'; exact absurd h h'

/-- Lemma 6 (i): the forced state of s is below every input on which s is 1 -/
theorem forced_le {C : Circ} (hWF : C.WF) (a : Nat → Bool) (s : Nat) (hs : val C a s = true) :
    ∀ g ∈ C.ids, fval C s g = true → val C a g = true :=
  mono_free C hWF e0 a (fval C s) (val C a) (fun id => id = s) (fun id hid hne => (fval_spec hWF s).2 id hid hne)
    (fun id hid _ => val_sat C hWF a id hid) (e0_le a) (fun id _ hF _ => by rw [hF]; exact hs)

/-- Lemma 6 (ii): a gate outside the core and the inner gates of an atom feeding the OR gate s, and not above another
    terminal of the atom, has the same value on e_x and in the forced state of s -/
theorem forced_eq {n : Nat} {C : Circ} (X : Ctx n C) {x : Nat} {v : W} (hx : x < n) (hA : Atom C x v) {s : Nat} {ks : Bool}
    (hfs : Feeds C v s ks) (hor : (C.defn s).op = .or) (hTs : ¬ Soft C s) :
    ∀ g ∈ C.ids, ¬ CoreOf C x v g → ¬ Inn C v g → (∀ t, Term C v t → t ≠ s → ¬ Reaches C t g) →
      val C (e1 x) g = fval C s g := by
  intro g hg hc hi hT
  have hs1 : val C (e1 x) s = true := or_fed_true X.wf (e1 x) hfs hor (atom_true X hx hA)
  exact (atom_psys hA).run X.wf (e1 x) e0 (val C (e1 x)) (fval C s) (fun id => id = s)
    (fun id hid _ => val_sat C X.wf (e1 x) id hid) (fun id hid hne => (fval_spec X.wf s).2 id hid hne)
    (fun id hid => by rw [hid]; exact ⟨⟨ks, hfs⟩, hTs⟩)
    (fun j hj => by simp [e0, e1, hj]) g hg hc hi
    (fun t ht hr => by
      by_cases hts : t = s
      · rw [hts, hs1, (fval_spec X.wf s).1]
      · exact absurd hr (hT t ht hts))

/-- Lemma 6 (iii): a gate-atom of an input y is 0 in the forced state of an OR gate s fed by an atom of another input -/
theorem forced_gate_atom_false {n : Nat} {C : Circ} (X : Ctx n C) {x y : Nat} {v : W} (hx : x < n) (hy : y < n) (hxy : x ≠ y)
    (hA : Atom C x v) {s : Nat} {ks : Bool} (hfs : Feeds C v s ks) (hor : (C.defn s).op = .or)
    {s' : Nat} (hG : GateAtom C s' y) : fval C s s' = false := by
  cases h : fval C s s' with
  | false => rfl
  | true =>
    obtain ⟨hfy, hor', hTs', ks', hfs'⟩ := hG
    have hs1 : val C (e1 x) s = true := or_fed_true X.wf (e1 x) hfs hor (atom_true X hx hA)
    have := forced_le X.wf (e1 x) s hs1 s' (feeds_mem hfs') h
    rw [(lone_or_values X hy hfy hfs' hTs' hor').2.2 x hx hxy] at this
    cases this

theorem e1_le_e2r (x y : Nat) : ∀ j, e1 y j = true → e2 x y j = true := e1_le_e2' x y

theorem e1_e2_off' (x y : Nat) : ∀ j, ¬ j = x → e1 y j = e2 x y j := by
  intro j h; simp [e1, e2, h]

/-- Lemma 7: if all terminals of the atom (v, x) are among s and s', and another atom (w, x') feeds the OR gate s, then s' is
    0 in the forced state of s -/
theorem root_root_not_loud {n : Nat} {C : Circ} (X : Ctx n C) {x x' : Nat} {v w : W} (hx : x < n) (hx' : x' < n) (hxx : x ≠ x')
    (hA : Atom C x v) (hA' : Atom C x' w) {s s' : Nat} {kw : Bool} (hfw : Feeds C w s kw) (hor : (C.defn s).op = .or)
    (hs' : s' ∈ C.ids) (hT : ∀ t, Term C v t → t = s ∨ t = s') : fval C s s' = false := by
  cases h : fval C s s' with
  | false => rfl
  | true =>
    obtain ⟨o, ho, hoi⟩ := X.out_gate
    have hWF := X.wf
    have hs := feeds_mem hfw
    have hs1 : val C (e1 x') s = true := or_fed_true hWF (e1 x') hfw hor (atom_true X hx' hA')
    have hs2 := forced_le hWF (e1 x') s hs1 s' hs' h
    have hs3 := val_mono C hWF _ _ (e1_le_e2r x x') s hs hs1
    have hs4 := val_mono C hWF _ _ (e1_le_e2r x x') s' hs' hs2
    have := atom_out X hx hA (e1 x') (e2 x x') (e1_e2_off' x x') ho (fun t ht => by
      rcases hT t ht with e | e
      · rw [e, hs1, hs3]
      · rw [e, hs2, hs4])
    rw [X.out_single ho x', X.out_pair ho hx hx' hxx] at this
    cases this

/-- root-AND atom at s: the atom (v, x) feeds the OR gate s and side k of the AND gate h, has no other terminal, and does not
    feed the other side of h -/
structure RootAnd (C : Circ) (s x : Nat) (v : W) (h : Nat) (k : Bool) : Prop where
  atom : Atom C x v
  fs : ∃ ks, Feeds C v s ks
  hor : (C.defn s).op = .or
  fh : Feeds C v h k
  hand : (C.defn h).op = .and
  hterm : ∀ t, Term C v t → t = s ∨ t = h
  hnot : ¬ Feeds C v h (!k)

/-- Lemma 8 (a): the AND gate of a root-AND atom at s is 0 on every other atom feeding s, and 1 on the pair -/
theorem private_and_pair {n : Nat} {C : Circ} (X : Ctx n C) {s x x' h : Nat} {v w : W} {k kw : Bool} (hx : x < n) (hx' : x' < n)
    (hxx : x ≠ x') (R : RootAnd C s x v h k) (hA' : Atom C x' w) (hfw : Feeds C w s kw) :
    val C (e1 x') h = false ∧ val C (e2 x x') h = true := by
  obtain ⟨o, ho, hoi⟩ := X.out_gate
  have hWF := X.wf
  have hs := feeds_mem hfw
  have hs1 : val C (e1 x') s = true := or_fed_true hWF (e1 x') hfw R.hor (atom_true X hx' hA')
  have hs3 := val_mono C hWF _ _ (e1_le_e2r x x') s hs hs1
  have hne : val C (e1 x') h ≠ val C (e2 x x') h := by
    intro heq
    have := atom_out X hx R.atom (e1 x') (e2 x x') (e1_e2_off' x x') ho (fun t ht => by
      rcases R.hterm t ht with e | e
      · rw [e, hs1, hs3]
      · rw [e]; exact heq)
    rw [X.out_single ho x', X.out_pair ho hx hx' hxx] at this
    cases this
  exact bool_ne_cases hne (val_mono C hWF _ _ (e1_le_e2r x x') h (feeds_mem R.fh))

/-- Lemma 8 (b): two root-AND atoms at s the first AND gate not at or above the second: the first gate is 1
    on its own input -/
theorem private_fires {n : Nat} {C : Circ} (X : Ctx n C) {s x x' h h' : Nat} {v v' : W} {k k' : Bool} (hx : x < n) (hx' : x' < n)
    (hxx : x ≠ x') (R : RootAnd C s x v h k) (R' : RootAnd C s x' v' h' k') (hnr : ¬ Reaches C h' h) :
    val C (e1 x) h = true := by
  have hWF := X.wf
  obtain ⟨ks', hfs'⟩ := R'.fs
  obtain ⟨ks, hfs⟩ := R.fs
  have h1 := (private_and_pair X hx hx' hxx R R'.atom hfs').2
  have hs1 : val C (e1 x) s = true := or_fed_true hWF (e1 x) hfs R.hor (atom_true X hx R.atom)
  have hs3 := val_mono C hWF _ _ (e1_le_e2 x x') s (feeds_mem hfs) hs1
  have := (atom_psys R'.atom).run_val hWF (e1 x) (e2 x x') (e1_e2_off x x') h (feeds_mem R.fh)
    (fun hc => by have := core_or R'.atom hc; rw [R.hand] at this; cases this)
    (fun hI => not_soft_and R.hand hI.2)
    (fun t ht hr => by
      rcases R'.hterm t ht with e | e
      · rw [e, hs1, hs3]
      · rw [e] at hr; exact absurd hr hnr)
  rw [this]; exact h1

theorem reaches_antisymm {C : Circ} (hWF : C.WF) {a b : Nat} (h1 : Reaches C a b) (h2 : Reaches C b a) : a = b := by
  obtain ⟨_, rk, hrk, _⟩ := hWF
  cases h1 with
  | refl => rfl
  | step hg hr h =>
    have e1 := reaches_rank hrk h
    have e2 := (hrk _ hg _ hr).2
    have e3 := reaches_rank hrk h2
    omega

/-- Lemma 8 (d): two root-AND atoms at s whose AND gate is 1 on their own input have different AND gates -/
theorem private_distinct {n : Nat} {C : Circ} (X : Ctx n C) {s x x' h : Nat} {v v' : W} {k k' : Bool} (hx : x < n) (hx' : x' < n)
    (hxx : x ≠ x') (R : RootAnd C s x v h k) (R' : RootAnd C s x' v' h k') (hp : val C (e1 x') h = true) : False := by
  obtain ⟨ks', hfs'⟩ := R'.fs
  have := (private_and_pair X hx hx' hxx R R'.atom hfs').1
  rw [hp] at this; cases this

/-- two root-AND atoms at s with the same AND gate and the same side: contradiction (Lemma 4) -/
theorem root_and_same_block {n : Nat} {C : Circ} (X : Ctx n C) {s x x' h : Nat} {v v' : W} {k : Bool} (hx : x < n) (hx' : x' < n)
    (hxx : x ≠ x') (R : RootAnd C s x v h k) (R' : RootAnd C s x' v' h k) : False := by
  refine atom_blocks_not_subset X hx hx' hxx R.atom R'.atom ?_
  intro t kk hb
  obtain ⟨hns, k2, hf2, hc⟩ := hb
  obtain ⟨ks, hfs⟩ := R.fs
  rcases R'.hterm t ⟨⟨k2, hf2⟩, hns⟩ with e | e
  · subst e; exact ⟨hns, ks, hfs, Or.inl R.hor⟩
  · subst e
    have hk2 : k2 = kk := by
      rcases hc with h | h
      · rw [R.hand] at h; cases h
      · exact h
    subst hk2
    have : k2 = k := by
      cases k <;> cases k2 <;> first | rfl | exact absurd hf2 R'.hnot
    subst this
    exact ⟨hns, k2, R.fh, Or.inr rfl⟩

/-- Lemma 8 (c): at most two root-AND atoms at s have an AND gate that is 0 on their own input -/
theorem nonprivate_le_two {n : Nat} {C : Circ} (X : Ctx n C) {s x1 x2 x3 h1 h2 h3 : Nat} {v1 v2 v3 : W} {k1 k2 k3 : Bool}
    (hx1 : x1 < n) (hx2 : x2 < n) (hx3 : x3 < n) (h12 : x1 ≠ x2) (h13 : x1 ≠ x3) (h23 : x2 ≠ x3)
    (R1 : RootAnd C s x1 v1 h1 k1) (R2 : RootAnd C s x2 v2 h2 k2) (R3 : RootAnd C s x3 v3 h3 k3)
    (z1 : val C (e1 x1) h1 = false) (z2 : val C (e1 x2) h2 = false) (z3 : val C (e1 x3) h3 = false) : False := by
  have same : ∀ {x x' h h' : Nat} {v v' : W} {k k' : Bool}, x < n → x' < n → x ≠ x' → RootAnd C s x v h k →
      RootAnd C s x' v' h' k' → val C (e1 x) h = false → val C (e1 x') h' = false → h = h' := by
    intro x x' h h' v v' k k' hx hx' hxx R R' z z'
    refine Classical.byContradiction fun hne => ?_
    by_cases hr : Reaches C h' h
    · have hnr : ¬ Reaches C h h' := fun hr' => hne (reaches_antisymm X.wf hr' hr)
      have := private_fires X hx' hx (Ne.symm hxx) R' R hnr
      rw [z'] at this; cases this
    · have := private_fires X hx hx' hxx R R' hr
      rw [z] at this; cases this
  have e12 := same hx1 hx2 h12 R1 R2 z1 z2
  have e13 := same hx1 hx3 h13 R1 R3 z1 z3
  subst e12; subst e13
  by_cases a : k1 = k2
  · subst a; exact root_and_same_block X hx1 hx2 h12 R1 R2
  · by_cases b : k1 = k3
    · subst b; exact root_and_same_block X hx1 hx3 h13 R1 R3
    · have c : k2 = k3 := by cases k1 <;> cases k2 <;> cases k3 <;> simp_all
      subst c; exact root_and_same_block X hx2 hx3 h23 R2 R3

/-- Lemma 8 (e): if the AND gate of a root-AND atom at s is 1 on the atom's own input, its other operand is a gate that is 1
    in the forced state of s -/
theorem private_other_side_forced {n : Nat} {C : Circ} (X : Ctx n C) {s x h : Nat} {v : W} {k : Bool} (hx : x < n)
    (R : RootAnd C s x v h k) (hTs : ¬ Soft C s) (hp : val C (e1 x) h = true) :
    ∃ m, arg C h (!k) = .gate m ∧ m ∈ C.ids ∧ fval C s m = true := by
  have hWF := X.wf
  have hh := feeds_mem R.fh
  obtain ⟨ks, hfs⟩ := R.fs
  have h2 := val_and hWF (e1 x) hh R.hand k
  rw [hp] at h2
  have h3 : wval C (e1 x) (arg C h (!k)) = true := by
    cases hh' : wval C (e1 x) (arg C h (!k)) with
    | true => rfl
    | false => rw [hh'] at h2; simp at h2
  cases hO : arg C h (!k) with
  | zero => rw [hO] at h3; simp [wval, evalW] at h3
  | inp j =>
    rw [hO] at h3
    have hj : j = x := by simpa [wval, evalW, e1] using h3
    subst hj
    exact absurd (and_reader_feeds R.atom hh R.hand hO) R.hnot
  | gate m =>
    rw [hO] at h3
    have hr : (C.defn h).reads (.gate m) := reads_of_arg hO
    have hm := wf_reads_mem hWF hh hr
    refine ⟨m, rfl, hm, ?_⟩
    have := forced_eq X hx R.atom hfs R.hor hTs m hm
      (fun hc => R.hnot (and_reader_core R.atom hh R.hand hO hc))
      (fun hI => R.hnot (inn_reader_feeds hh hO hI))
      (fun t ht hts => by
        rcases R.hterm t ht with e | e
        · exact absurd e hts
        · rw [e]; exact no_cycle hWF hh hr)
    rw [← this]; exact h3

end Thr2Bound
