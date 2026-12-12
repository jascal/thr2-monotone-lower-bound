import Bound.Count10
/-! Slots of a wire of fan-out 2, existence of terminals, the atom wire `aw C x` of an input, and the dichotomy
    "every input is an atom or a lost variable". -/
namespace Thr2Bound
open Thr2

theorem lsum_three (l : List Nat) (f : Nat → Nat) (a b c : Nat) (ha : a ∈ l) (hb : b ∈ l) (hc : c ∈ l)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : f a + f b + f c ≤ lsum l f := by
  induction l with
  | nil => cases ha
  | cons d l ih =>
    simp only [lsum]
    have mem : ∀ {y}, y ∈ d :: l → y ≠ d → y ∈ l := by
      intro y hy hne
      rcases List.mem_cons.mp hy with h | h
      · exact absurd h hne
      · exact h
    by_cases h1 : a = d
    · subst h1
      have := lsum_two l f b c (mem hb (Ne.symm hab)) (mem hc (Ne.symm hac)) hbc; omega
    · by_cases h2 : b = d
      · subst h2
        have := lsum_two l f a c (mem ha h1) (mem hc (Ne.symm hbc)) hac; omega
      · by_cases h3 : c = d
        · subst h3
          have := lsum_two l f a b (mem ha h1) (mem hb h2) hab; omega
        · have := ih (mem ha h1) (mem hb h2) (mem hc h3); omega

/-- three pairwise different slots reading w give fan-out at least 3 -/
theorem fan_ge_three {C : Circ} {w : W} {g1 g2 g3 : Nat} {k1 k2 k3 : Bool} (m1 : g1 ∈ C.ids) (m2 : g2 ∈ C.ids)
    (m3 : g3 ∈ C.ids) (a1 : arg C g1 k1 = w) (a2 : arg C g2 k2 = w) (a3 : arg C g3 k3 = w)
    (d12 : g1 ≠ g2 ∨ k1 ≠ k2) (d13 : g1 ≠ g3 ∨ k1 ≠ k3) (d23 : g2 ≠ g3 ∨ k2 ≠ k3) : 3 ≤ fan C w := by
  have p1 := slotc_pos_of_arg a1
  have p2 := slotc_pos_of_arg a2
  have p3 := slotc_pos_of_arg a3
  have two : ∀ {g : Nat} {k k' : Bool}, arg C g k = w → arg C g k' = w → k ≠ k' → slotc (C.defn g) w = 2 := by
    intro g k k' h h' hk
    cases k <;> cases k'
    · exact absurd rfl hk
    · exact slotc_two h h'
    · exact slotc_two h' h
    · exact absurd rfl hk
  have nk : ∀ {g g' : Nat} {k k' : Bool}, (g ≠ g' ∨ k ≠ k') → g = g' → k ≠ k' := by
    intro g g' k k' h e
    rcases h with h | h
    · exact absurd e h
    · exact h
  unfold fan
  by_cases e12 : g1 = g2
  · subst e12
    have s2 := two a1 a2 (nk d12 rfl)
    by_cases e13 : g1 = g3
    · subst e13
      have h13 := nk d13 rfl
      have h23 := nk d23 rfl
      have h12 := nk d12 rfl
      cases k1 <;> cases k2 <;> cases k3 <;> simp_all
    · have h4 : slotc (C.defn g1) w + slotc (C.defn g3) w ≤ lsum C.ids (fun g => slotc (C.defn g) w) :=
        lsum_two C.ids (fun g => slotc (C.defn g) w) g1 g3 m1 m3 e13
      omega
  · by_cases e13 : g1 = g3
    · subst e13
      have s2 := two a1 a3 (nk d13 rfl)
      have h4 : slotc (C.defn g1) w + slotc (C.defn g2) w ≤ lsum C.ids (fun g => slotc (C.defn g) w) :=
        lsum_two C.ids (fun g => slotc (C.defn g) w) g1 g2 m1 m2 e12
      omega
    · by_cases e23 : g2 = g3
      · subst e23
        have s2 := two a2 a3 (nk d23 rfl)
        have h4 : slotc (C.defn g1) w + slotc (C.defn g2) w ≤ lsum C.ids (fun g => slotc (C.defn g) w) :=
          lsum_two C.ids (fun g => slotc (C.defn g) w) g1 g2 m1 m2 e12
        omega
      · have h4 : slotc (C.defn g1) w + slotc (C.defn g2) w + slotc (C.defn g3) w ≤ lsum C.ids (fun g => slotc (C.defn g) w) :=
          lsum_three C.ids (fun g => slotc (C.defn g) w) g1 g2 g3 m1 m2 m3 e12 e13 e23
        omega

/-- the incidence (t, k) is reached through the slot (g, kg) -/
def Through (C : Circ) (g : Nat) (kg : Bool) (t : Nat) (k : Bool) : Prop :=
  (g = t ∧ kg = k) ∨ (Soft C g ∧ Feeds C (.gate g) t k)

theorem feeds_head {C : Circ} {w : W} {t : Nat} {k : Bool} (h : Feeds C w t k) :
    ∃ g kg, g ∈ C.ids ∧ arg C g kg = w ∧ Through C g kg t k := by
  cases h with
  | direct ht hw => exact ⟨t, k, ht, hw, Or.inl ⟨rfl, rfl⟩⟩
  | via hg hw hs hrest => exact ⟨_, _, hg, hw, Or.inr ⟨hs, hrest⟩⟩

theorem through_unique {C : Circ} {g : Nat} {kg : Bool} {t t' : Nat} {k k' : Bool} (h : Through C g kg t k)
    (h' : Through C g kg t' k') (hT : ¬ Soft C t) (hT' : ¬ Soft C t') : t = t' ∧ k = k' := by
  rcases h with ⟨e1, e2⟩ | ⟨hs, hf⟩
  · rcases h' with ⟨e1', e2'⟩ | ⟨hs', _⟩
    · exact ⟨e1.symm.trans e1', e2.symm.trans e2'⟩
    · rw [e1] at hs'; exact absurd hs' hT
  · rcases h' with ⟨e1', _⟩ | ⟨_, hf'⟩
    · rw [e1'] at hs; exact absurd hs hT'
    · exact term_unique hf hf' hs.2.1 hT hT'

/-- a wire of fan-out 2 has at most two incidences (terminal, side) -/
theorem fan2_incidences {C : Circ} {w : W} (hf : fan C w = 2) {t1 t2 t3 : Nat} {k1 k2 k3 : Bool}
    (h1 : Feeds C w t1 k1) (h2 : Feeds C w t2 k2) (h3 : Feeds C w t3 k3)
    (n1 : ¬ Soft C t1) (n2 : ¬ Soft C t2) (n3 : ¬ Soft C t3) :
    (t1 = t2 ∧ k1 = k2) ∨ (t1 = t3 ∧ k1 = k3) ∨ (t2 = t3 ∧ k2 = k3) := by
  obtain ⟨g1, q1, m1, a1, th1⟩ := feeds_head h1
  obtain ⟨g2, q2, m2, a2, th2⟩ := feeds_head h2
  obtain ⟨g3, q3, m3, a3, th3⟩ := feeds_head h3
  by_cases e12 : g1 = g2 ∧ q1 = q2
  · obtain ⟨e, e'⟩ := e12; subst e; subst e'
    exact Or.inl (through_unique th1 th2 n1 n2)
  · by_cases e13 : g1 = g3 ∧ q1 = q3
    · obtain ⟨e, e'⟩ := e13; subst e; subst e'
      exact Or.inr (Or.inl (through_unique th1 th3 n1 n3))
    · by_cases e23 : g2 = g3 ∧ q2 = q3
      · obtain ⟨e, e'⟩ := e23; subst e; subst e'
        exact Or.inr (Or.inr (through_unique th2 th3 n2 n3))
      · have conv : ∀ {g g' : Nat} {q q' : Bool}, ¬ (g = g' ∧ q = q') → g ≠ g' ∨ q ≠ q' := by
          intro g g' q q' h
          by_cases e : g = g'
          · exact Or.inr (fun e' => h ⟨e, e'⟩)
          · exact Or.inl e
        have := fan_ge_three m1 m2 m3 a1 a2 a3 (conv e12) (conv e13) (conv e23)
        omega

/-- every wire that is read reaches a terminal -/
theorem exists_term {C : Circ} (hWF : C.WF) {w : W} (hf : 1 ≤ fan C w) : ∃ t k, Feeds C w t k ∧ ¬ Soft C t := by
  obtain ⟨hnd, rk, hrk, hout⟩ := hWF
  obtain ⟨N0, hN0⟩ := exists_rank_bound C.ids rk
  have key : ∀ N, ∀ g ∈ C.ids, N0 - rk g ≤ N → ∀ kg, ∃ t k, Feeds C (arg C g kg) t k ∧ ¬ Soft C t := by
    intro N
    induction N with
    | zero => intro g hg h; have := hN0 g hg; omega
    | succ N ih =>
      intro g hg h kg
      by_cases hs : Soft C g
      · obtain ⟨g', hg', k', hk'⟩ := fan_pos_slot (C := C) (w := .gate g) (by rw [hs.2.1]; exact Nat.le_refl 1)
        have h1 := (hrk g' hg' g (reads_of_arg hk')).2
        have h2 := hN0 g' hg'
        obtain ⟨t, k, hft, hT⟩ := ih g' hg' (by omega) k'
        rw [hk'] at hft
        exact ⟨t, k, Feeds.via hg rfl hs hft, hT⟩
      · exact ⟨g, kg, Feeds.direct hg rfl, hs⟩
  obtain ⟨g, hg, kg, hk⟩ := fan_pos_slot hf
  obtain ⟨t, k, hft, hT⟩ := key (N0 - rk g) g hg (Nat.le_refl _) kg
  rw [hk] at hft
  exact ⟨t, k, hft, hT⟩

/-- every input below n is read by some gate -/
theorem input_fan_pos {n : Nat} {C : Circ} (X : Ctx n C) {x : Nat} (hx : x < n) : 1 ≤ fan C (.inp x) := by
  refine Classical.byContradiction fun h => ?_
  obtain ⟨o, ho, hoi⟩ := X.out_gate
  obtain ⟨z, hz, hzx, _⟩ := one_avoid n x x X.hn
  have := (wire_psys C x).run_val X.wf (e1 z) (e2 z x) (e1_e2_off z x) o hoi (fun h => h)
    (fun h => not_soft_out ho h.2)
    (fun t ht _ => by
      obtain ⟨⟨k, hf⟩, _⟩ := ht
      obtain ⟨g, kg, hg, ha, _⟩ := feeds_head hf
      exact absurd (fan_ge_one hg ha) h)
  rw [X.out_single ho z, X.out_pair ho hz hx hzx] at this
  cases this

/-- the atom wire of input x (the input itself, or its gate-atom; the input itself if x is lost) -/
noncomputable def aw (C : Circ) (x : Nat) : W :=
  open Classical in
  if 2 ≤ fan C (.inp x) then .inp x else if h : ∃ s, GateAtom C s x then .gate (Classical.choose h) else .inp x

theorem atom_aw {C : Circ} {x : Nat} {v : W} (hA : Atom C x v) : v = aw C x := by
  rcases hA with ⟨h, h2⟩ | ⟨s, hs, hG⟩
  · unfold aw
    split
    · exact h
    · rename_i h'; exact absurd h2 h'
  · have hf := hG.1
    have hex : ∃ s, GateAtom C s x := ⟨s, hG⟩
    unfold aw
    split
    · rename_i h'; omega
    · have hc := Classical.choose_spec hex
      obtain ⟨_, _, hT, k, hfs⟩ := hG
      obtain ⟨_, _, hT', k', hfs'⟩ := hc
      rw [hs, (term_unique hfs hfs' hf hT hT').1]

/-- y is a lost variable: fan-out 1 with an AND gate as terminal -/
def Lost (C : Circ) (y : Nat) : Prop := fan C (.inp y) = 1 ∧ ∃ h k, Feeds C (.inp y) h k ∧ (C.defn h).op = .and

/-- every input is an atom or lost -/
theorem var_cases {n : Nat} {C : Circ} (X : Ctx n C) {x : Nat} (hx : x < n) : Atom C x (aw C x) ∨ Lost C x := by
  have h1 := input_fan_pos X hx
  by_cases h2 : 2 ≤ fan C (.inp x)
  · left
    have hA : Atom C x (.inp x) := Or.inl ⟨rfl, h2⟩
    rw [← atom_aw hA]; exact hA
  · have hf : fan C (.inp x) = 1 := by omega
    obtain ⟨t, k, hft, hT⟩ := exists_term X.wf h1
    rcases op_cases (C.defn t) with hand | hor
    · exact Or.inr ⟨hf, t, k, hft, hand⟩
    · left
      have hA : Atom C x (.gate t) := Or.inr ⟨t, rfl, hf, hor, hT, k, hft⟩
      rw [← atom_aw hA]; exact hA

/-- an atom wire has fan-out at least 2 -/
theorem atom_fan_ge_two {n : Nat} {C : Circ} (X : Ctx n C) {x : Nat} {v : W} (hx : x < n) (hA : Atom C x v) : 2 ≤ fan C v := by
  rcases hA with ⟨h, h2⟩ | ⟨s, hs, hf, hor, hT, k, hfs⟩
  · rw [h]; exact h2
  · rw [hs]
    exact X.branch_of_not_soft (feeds_mem hfs) (lone_or_values X hx hf hfs hT hor).1 hor hT

/-- at most one lost variable, as a sum of indicators -/
theorem lost_count {n : Nat} {C : Circ} (X : Ctx n C) : lsum (List.range n) (fun x => ind (Lost C x)) ≤ 1 := by
  apply lsum_ind_le_one _ List.nodup_range
  intro a ha b hb hLa hLb
  obtain ⟨hf, h, k, hfe, hand⟩ := hLa
  obtain ⟨hf', h', k', hfe', hand'⟩ := hLb
  exact lost_unique X (List.mem_range.mp ha) (List.mem_range.mp hb) hf hf' hfe hfe' hand hand'

end Thr2Bound
