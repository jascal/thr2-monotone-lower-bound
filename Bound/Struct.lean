import Bound.Basic
/-! Structure of a circuit seen from one wire: fan-out (number of operand slots reading the wire), the relation
    `Feeds C w t k` ("wire w reaches side k of gate t through a chain of OR gates of fan-out 1"), inner gates and terminals of a
    wire, and the propagation systems (hypotheses H1-H3 of Lemma 1) attached to an input wire. -/
namespace Thr2Bound
open Thr2

/-- sum of f over a list -/
def lsum : List Nat → (Nat → Nat) → Nat
  | [], _ => 0
  | a :: l, f => f a + lsum l f

theorem lsum_le_mem (l : List Nat) (f : Nat → Nat) (a : Nat) (ha : a ∈ l) : f a ≤ lsum l f := by
  induction l with
  | nil => cases ha
  | cons b l ih =>
    simp only [lsum]
    rcases List.mem_cons.mp ha with h | h
    · subst h; omega
    · have := ih h; omega

theorem lsum_two (l : List Nat) (f : Nat → Nat) (a b : Nat) (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b) :
    f a + f b ≤ lsum l f := by
  induction l with
  | nil => cases ha
  | cons c l ih =>
    simp only [lsum]
    rcases List.mem_cons.mp ha with h | h
    · rcases List.mem_cons.mp hb with h' | h'
      · exact absurd (h.trans h'.symm) hab
      · subst h; have := lsum_le_mem l f b h'; omega
    · rcases List.mem_cons.mp hb with h' | h'
      · subst h'; have := lsum_le_mem l f a h; omega
      · have := ih h h'; omega

theorem lsum_pos (l : List Nat) (f : Nat → Nat) (h : 0 < lsum l f) : ∃ a ∈ l, 0 < f a := by
  induction l with
  | nil => simp [lsum] at h
  | cons b l ih =>
    simp only [lsum] at h
    by_cases hb : 0 < f b
    · exact ⟨b, List.mem_cons_self, hb⟩
    · obtain ⟨a, ha, hfa⟩ := ih (by omega)
      exact ⟨a, List.mem_cons_of_mem _ ha, hfa⟩

/-- number of operand slots of gate g that read wire w -/
def slotc (g : Gate) (w : W) : Nat := (if g.l = w then 1 else 0) + (if g.r = w then 1 else 0)

/-- fan-out of a wire: the number of operand slots that read it -/
def fan (C : Circ) (w : W) : Nat := lsum C.ids (fun g => slotc (C.defn g) w)

theorem slotc_pos_of_arg {C : Circ} {g : Nat} {k : Bool} {w : W} (h : arg C g k = w) : 1 ≤ slotc (C.defn g) w := by
  cases k with
  | false => have h' : (C.defn g).l = w := h; simp [slotc, h']
  | true => have h' : (C.defn g).r = w := h; simp [slotc, h']

theorem slotc_two {C : Circ} {g : Nat} {w : W} (h1 : arg C g false = w) (h2 : arg C g true = w) : slotc (C.defn g) w = 2 := by
  have h1' : (C.defn g).l = w := h1
  have h2' : (C.defn g).r = w := h2
  simp [slotc, h1', h2']

theorem fan_ge_one {C : Circ} {g : Nat} {k : Bool} {w : W} (hg : g ∈ C.ids) (h : arg C g k = w) : 1 ≤ fan C w := by
  have h3 : slotc (C.defn g) w ≤ lsum C.ids (fun g => slotc (C.defn g) w) := lsum_le_mem C.ids (fun g => slotc (C.defn g) w) g hg
  have h2 := slotc_pos_of_arg h
  unfold fan; omega

theorem fan_ge_two {C : Circ} {g g' : Nat} {k k' : Bool} {w : W} (hg : g ∈ C.ids) (hg' : g' ∈ C.ids)
    (h : arg C g k = w) (h' : arg C g' k' = w) (hne : g ≠ g' ∨ k ≠ k') : 2 ≤ fan C w := by
  by_cases hgg : g = g'
  · subst hgg
    have hk : k ≠ k' := by
      rcases hne with h0 | h0
      · exact absurd rfl h0
      · exact h0
    have h2 : slotc (C.defn g) w = 2 := by
      cases k with
      | false =>
        cases k' with
        | false => exact absurd rfl hk
        | true => exact slotc_two h h'
      | true =>
        cases k' with
        | false => exact slotc_two h' h
        | true => exact absurd rfl hk
    have h3 : slotc (C.defn g) w ≤ lsum C.ids (fun g => slotc (C.defn g) w) := lsum_le_mem C.ids (fun g => slotc (C.defn g) w) g hg
    unfold fan; omega
  · have h3 : slotc (C.defn g) w + slotc (C.defn g') w ≤ lsum C.ids (fun g => slotc (C.defn g) w) :=
      lsum_two C.ids (fun g => slotc (C.defn g) w) g g' hg hg' hgg
    have h1 := slotc_pos_of_arg h
    have h2 := slotc_pos_of_arg h'
    unfold fan; omega

/-- a wire of fan-out 1 has a single reading slot -/
theorem slot_unique {C : Circ} {g g' : Nat} {k k' : Bool} {w : W} (hf : fan C w = 1) (hg : g ∈ C.ids) (hg' : g' ∈ C.ids)
    (h : arg C g k = w) (h' : arg C g' k' = w) : g = g' ∧ k = k' := by
  refine Classical.byContradiction fun hcon => ?_
  have hne : g ≠ g' ∨ k ≠ k' := by
    by_cases h1 : g = g'
    · by_cases h2 : k = k'
      · exact absurd ⟨h1, h2⟩ hcon
      · exact Or.inr h2
    · exact Or.inl h1
  have := fan_ge_two hg hg' h h' hne
  omega

theorem fan_pos_slot {C : Circ} {w : W} (h : 1 ≤ fan C w) : ∃ g ∈ C.ids, ∃ k, arg C g k = w := by
  obtain ⟨g, hg, hp⟩ := lsum_pos C.ids _ (show 0 < lsum C.ids (fun g => slotc (C.defn g) w) from h)
  refine ⟨g, hg, ?_⟩
  simp only [slotc] at hp
  by_cases hl : (C.defn g).l = w
  · exact ⟨false, hl⟩
  · by_cases hr : (C.defn g).r = w
    · exact ⟨true, hr⟩
    · simp [hl, hr] at hp

/-- a gate that is not the output and has fan-out exactly 1 -/
def NonRoot (C : Circ) (g : Nat) : Prop := fan C (.gate g) = 1 ∧ C.out ≠ .gate g

/-- an OR gate of fan-out 1 (not the output): the gates a wire passes through silently -/
def Soft (C : Circ) (g : Nat) : Prop := (C.defn g).op = .or ∧ NonRoot C g

/-- `Feeds C w t k`: wire w reaches operand side k of gate t directly or through a chain of soft gates -/
inductive Feeds (C : Circ) : W → Nat → Bool → Prop
  | direct {w : W} {t : Nat} {k : Bool} : t ∈ C.ids → arg C t k = w → Feeds C w t k
  | via {w : W} {g : Nat} {kg : Bool} {t : Nat} {k : Bool} : g ∈ C.ids → arg C g kg = w → Soft C g →
      Feeds C (.gate g) t k → Feeds C w t k

/-- inner gates of a wire: soft gates fed by it -/
def Inn (C : Circ) (w : W) (m : Nat) : Prop := (∃ k, Feeds C w m k) ∧ Soft C m
/-- terminals of a wire: the non-soft gates fed by it (AND gates, or OR gates that are branch gates or the output) -/
def Term (C : Circ) (w : W) (t : Nat) : Prop := (∃ k, Feeds C w t k) ∧ ¬ Soft C t

theorem feeds_mem {C : Circ} {w : W} {t : Nat} {k : Bool} (h : Feeds C w t k) : t ∈ C.ids := by
  induction h with
  | direct ht _ => exact ht
  | via _ _ _ _ ih => exact ih

theorem feeds_snoc {C : Circ} {w : W} {m : Nat} {k' : Bool} {t : Nat} {k : Bool} (h : Feeds C w m k')
    (hs : Soft C m) (ht : t ∈ C.ids) (ha : arg C t k = .gate m) : Feeds C w t k := by
  induction h with
  | direct hm hw => exact Feeds.via hm hw hs (Feeds.direct ht ha)
  | via hg hw hsg _ ih => exact Feeds.via hg hw hsg (ih hs ha)

theorem feeds_true {C : Circ} {a v : Nat → Bool} (hS : C.Sat a v) {w : W} {t : Nat} {k : Bool} (h : Feeds C w t k) :
    evalW a v w = true → evalW a v (arg C t k) = true := by
  induction h with
  | direct _ hw => intro h; rw [hw]; exact h
  | via hg hw hsg _ ih =>
    intro h
    apply ih
    rename_i w g kg t k _
    have e := hS g hg
    rw [evalG_or hsg.1 kg, hw, h] at e
    simpa [evalW] using e

theorem feeds_rank {C : Circ} {rk : Nat → Nat}
    (hrk : ∀ id ∈ C.ids, ∀ m, (C.defn id).reads (.gate m) → m ∈ C.ids ∧ rk m < rk id)
    {w : W} {t : Nat} {k : Bool} (h : Feeds C w t k) : ∀ m, w = .gate m → rk m < rk t := by
  induction h with
  | direct ht hw => intro m hm; subst hm; exact (hrk _ ht m (reads_of_arg hw)).2
  | via hg hw _ _ ih =>
    intro m hm; subst hm
    have h1 := (hrk _ hg m (reads_of_arg hw)).2
    have h2 := ih _ rfl
    omega

theorem reaches_rank {C : Circ} {rk : Nat → Nat}
    (hrk : ∀ id ∈ C.ids, ∀ m, (C.defn id).reads (.gate m) → m ∈ C.ids ∧ rk m < rk id)
    {t g : Nat} (h : Reaches C t g) : rk t ≤ rk g := by
  induction h with
  | refl => exact Nat.le_refl _
  | step hg hr _ ih => have := (hrk _ hg _ hr).2; omega

/-- no gate is above one of its own consumers -/
theorem no_cycle {C : Circ} (hWF : C.WF) {t m : Nat} (ht : t ∈ C.ids) (hr : (C.defn t).reads (.gate m)) : ¬ Reaches C t m := by
  obtain ⟨_, rk, hrk, _⟩ := hWF
  intro h
  have h1 := reaches_rank hrk h
  have h2 := (hrk t ht m hr).2
  omega

theorem feeds_no_self {C : Circ} (hWF : C.WF) {t : Nat} {k : Bool} : ¬ Feeds C (.gate t) t k := by
  obtain ⟨_, rk, hrk, _⟩ := hWF
  intro h
  have := feeds_rank hrk h t rfl
  omega

theorem reaches_trans {C : Circ} {a b c : Nat} (h1 : Reaches C a b) (h2 : Reaches C b c) : Reaches C a c := by
  induction h2 with
  | refl => exact h1
  | step hg hr _ ih => exact Reaches.step hg hr ih

theorem feeds_reaches {C : Circ} {w : W} {t : Nat} {k : Bool} (h : Feeds C w t k) : ∀ m, w = .gate m → Reaches C m t := by
  induction h with
  | direct ht hw => intro m hm; subst hm; exact Reaches.step ht (reads_of_arg hw) (Reaches.refl m)
  | via hg hw _ _ ih =>
    intro m hm; subst hm
    have h1 : Reaches C m _ := Reaches.step hg (reads_of_arg hw) (Reaches.refl m)
    exact reaches_trans h1 (ih _ rfl)

/-- first step of a chain out of a wire of fan-out 1 -/
theorem feeds_first {C : Circ} {w : W} {t : Nat} {k : Bool} (h : Feeds C w t k) (hf : fan C w = 1)
    {g : Nat} {kg : Bool} (hg : g ∈ C.ids) (ha : arg C g kg = w) :
    (g = t ∧ kg = k) ∨ (Soft C g ∧ Feeds C (.gate g) t k) := by
  cases h with
  | direct ht hw => exact Or.inl (slot_unique hf hg ht ha hw)
  | via hg0 hw hs hrest =>
    obtain ⟨e1, e2⟩ := slot_unique hf hg hg0 ha hw
    subst e1
    exact Or.inr ⟨hs, hrest⟩

/-- a wire of fan-out 1 has at most one terminal, entered on one side -/
theorem term_unique {C : Circ} {w : W} {t : Nat} {k : Bool} (h : Feeds C w t k) :
    ∀ {t' : Nat} {k' : Bool}, Feeds C w t' k' → fan C w = 1 → ¬ Soft C t → ¬ Soft C t' → t = t' ∧ k = k' := by
  induction h with
  | direct ht hw =>
    intro t' k' h' hf hT hT'
    rcases feeds_first h' hf ht hw with h1 | h1
    · exact h1
    · exact absurd h1.1 hT
  | via hg hw hs _ ih =>
    intro t' k' h' hf hT hT'
    rcases feeds_first h' hf hg hw with h1 | h1
    · exact absurd (h1.1 ▸ hs) hT'
    · exact ih h1.2 hs.2.1 hT hT'

/-- from an inner gate of a wire of fan-out 1 the chain continues to the terminal -/
theorem inn_feeds_term {C : Circ} {w : W} {m : Nat} {km : Bool} (h : Feeds C w m km) :
    ∀ {t : Nat} {k : Bool}, Soft C m → fan C w = 1 → Feeds C w t k → ¬ Soft C t → Feeds C (.gate m) t k := by
  induction h with
  | direct hm hw =>
    intro t k hs hf h' hT
    rcases feeds_first h' hf hm hw with h1 | h1
    · exact absurd (h1.1 ▸ hs) hT
    · exact h1.2
  | via hg hw hsg _ ih =>
    intro t k hs hf h' hT
    rcases feeds_first h' hf hg hw with h1 | h1
    · exact absurd (h1.1 ▸ hsg) hT
    · exact ih hs hsg.2.1 h1.2 hT

/-- a terminal of a fan-out-1 wire is entered on one side only -/
theorem term_side_unique {C : Circ} {w : W} {t : Nat} {k k2 : Bool} (h : Feeds C w t k) (hf : fan C w = 1)
    (hT : ¬ Soft C t) (ha : arg C t k2 = w) : k2 = k := by
  rcases feeds_first h hf (feeds_mem h) ha with h1 | h1
  · exact h1.2
  · exact absurd h1.1 hT

theorem inn_or_term_of_reads {C : Circ} {w : W} {g : Nat} (hg : g ∈ C.ids) (hr : (C.defn g).reads w) :
    Inn C w g ∨ Term C w g := by
  obtain ⟨k, hk⟩ := arg_of_reads hr
  by_cases hs : Soft C g
  · exact Or.inl ⟨⟨k, Feeds.direct hg hk⟩, hs⟩
  · exact Or.inr ⟨⟨k, Feeds.direct hg hk⟩, hs⟩

theorem inn_or_term_of_inn {C : Circ} {w : W} {m g : Nat} (hm : Inn C w m) (hg : g ∈ C.ids)
    (hr : (C.defn g).reads (.gate m)) : Inn C w g ∨ Term C w g := by
  obtain ⟨k, hk⟩ := arg_of_reads hr
  obtain ⟨⟨k', hf⟩, hsm⟩ := hm
  by_cases hs : Soft C g
  · exact Or.inl ⟨⟨k, feeds_snoc hf hsm hg hk⟩, hs⟩
  · exact Or.inr ⟨⟨k, feeds_snoc hf hsm hg hk⟩, hs⟩

/-- the hypotheses H1-H3 of the propagation lemma, packaged -/
structure PSys (C : Circ) (Dx Core Inner Term : Nat → Prop) (Exit : W → Prop) : Prop where
  h1 : ∀ g ∈ C.ids, ∀ o : W, (C.defn g).reads o →
        ((∃ j, o = .inp j ∧ Dx j) ∨ (∃ m, o = .gate m ∧ Core m)) → Exit o ∨ Core g
  h2 : ∀ g ∈ C.ids, ∀ o : W, Exit o → (C.defn g).reads o → Inner g ∨ Term g
  h3 : ∀ g ∈ C.ids, ∀ m, Inner m → (C.defn g).reads (.gate m) → Inner g ∨ Term g

theorem PSys.run {C : Circ} {Dx Core Inner Term : Nat → Prop} {Exit : W → Prop} (S : PSys C Dx Core Inner Term Exit)
    (hWF : C.WF) (a a' v v' : Nat → Bool) (Free : Nat → Prop)
    (hv : ∀ id ∈ C.ids, ¬ Free id → v id = evalG a v (C.defn id))
    (hv' : ∀ id ∈ C.ids, ¬ Free id → v' id = evalG a' v' (C.defn id))
    (HF : ∀ id, Free id → Term id) (H0 : ∀ j, ¬ Dx j → a j = a' j) :
    ∀ g ∈ C.ids, ¬ Core g → ¬ Inner g → (∀ t, Term t → Reaches C t g → v t = v' t) → v g = v' g :=
  propagate_free C hWF a a' v v' Free hv hv' Dx Core Inner Term Exit HF H0 S.h1 S.h2 S.h3

/-- the same for the chosen valuations of two inputs -/
theorem PSys.run_val {C : Circ} {Dx Core Inner Term : Nat → Prop} {Exit : W → Prop} (S : PSys C Dx Core Inner Term Exit)
    (hWF : C.WF) (a a' : Nat → Bool) (H0 : ∀ j, ¬ Dx j → a j = a' j) :
    ∀ g ∈ C.ids, ¬ Core g → ¬ Inner g → (∀ t, Term t → Reaches C t g → val C a t = val C a' t) →
      val C a g = val C a' g :=
  S.run hWF a a' _ _ (fun _ => False) (fun id hid _ => val_sat C hWF a id hid) (fun id hid _ => val_sat C hWF a' id hid)
    (fun _ h => absurd h (fun h => h)) H0

theorem PSys.union {C : Circ} {Dx Core Inner Term Dx' Core' Inner' Term' : Nat → Prop} {Exit Exit' : W → Prop}
    (S : PSys C Dx Core Inner Term Exit) (S' : PSys C Dx' Core' Inner' Term' Exit') :
    PSys C (fun j => Dx j ∨ Dx' j) (fun m => Core m ∨ Core' m) (fun m => Inner m ∨ Inner' m)
      (fun m => Term m ∨ Term' m) (fun o => Exit o ∨ Exit' o) := by
  refine ⟨?_, ?_, ?_⟩
  · intro g hg o ho h
    rcases h with ⟨j, hj, hD | hD⟩ | ⟨m, hm, hD | hD⟩
    · rcases S.h1 g hg o ho (Or.inl ⟨j, hj, hD⟩) with h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr (Or.inl h)
    · rcases S'.h1 g hg o ho (Or.inl ⟨j, hj, hD⟩) with h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inr h)
    · rcases S.h1 g hg o ho (Or.inr ⟨m, hm, hD⟩) with h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr (Or.inl h)
    · rcases S'.h1 g hg o ho (Or.inr ⟨m, hm, hD⟩) with h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inr h)
  · intro g hg o hE ho
    rcases hE with hE | hE
    · rcases S.h2 g hg o hE ho with h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr (Or.inl h)
    · rcases S'.h2 g hg o hE ho with h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inr h)
  · intro g hg m hI ho
    rcases hI with hI | hI
    · rcases S.h3 g hg m hI ho with h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr (Or.inl h)
    · rcases S'.h3 g hg m hI ho with h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inr h)

/-- the propagation system of an input wire: the difference leaves through the wire itself -/
theorem wire_psys (C : Circ) (x : Nat) :
    PSys C (fun j => j = x) (fun _ => False) (Inn C (.inp x)) (Term C (.inp x)) (fun o => o = .inp x) := by
  refine ⟨?_, ?_, ?_⟩
  · intro g _ o _ h
    rcases h with ⟨j, hj, hD⟩ | ⟨m, _, hD⟩
    · subst hD; exact Or.inl hj
    · exact absurd hD (fun h => h)
  · intro g hg o hE ho
    subst hE
    exact inn_or_term_of_reads hg ho
  · intro g hg m hI ho
    exact inn_or_term_of_inn hI hg ho

end Thr2Bound
