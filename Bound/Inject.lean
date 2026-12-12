import Bound.Atoms
/-! Lemma 4 (injectivity) in a stronger form, and the pairwise-conflict statement behind Lemma 5.
    `atom_blocks_not_subset`: for two different atoms, the blocks of one are never all blocks of the other.
    `and_atoms_conflict`: two different atoms all of whose terminals are AND gates meet on opposite sides of one AND gate
    (or one of them feeds both sides of an AND gate, which minimality fact M4 excludes). -/
namespace Thr2Bound
open Thr2

/-- an AND gate that reads the input of an atom reads the atom wire itself (on that side) -/
theorem and_reader_feeds {C : Circ} {x : Nat} {v : W} (hA : Atom C x v) {t : Nat} {kk : Bool} (ht : t ∈ C.ids)
    (hand : (C.defn t).op = .and) (hO : arg C t kk = .inp x) : Feeds C v t kk := by
  by_cases hw : v = .inp x
  · rw [hw]; exact Feeds.direct ht hO
  · have h := core_reader hA hw ht (not_soft_and hand) (Or.inl (reads_of_arg hO))
    have hA2 := hA
    rw [h] at hA2
    have hor := atom_gate_or hA2
    rw [hand] at hor; cases hor

/-- an AND gate that reads a core gate of an atom reads the atom wire itself (on that side) -/
theorem and_reader_core {C : Circ} {x : Nat} {v : W} (hA : Atom C x v) {t m : Nat} {kk : Bool} (ht : t ∈ C.ids)
    (hand : (C.defn t).op = .and) (hO : arg C t kk = .gate m) (hc : CoreOf C x v m) : Feeds C v t kk := by
  rcases hc.2 with h | h
  · rw [h]; exact Feeds.direct ht hO
  · have h := core_reader hA hc.1 ht (not_soft_and hand) (Or.inr ⟨m, h, reads_of_arg hO⟩)
    have hA2 := hA
    rw [h] at hA2
    have hor := atom_gate_or hA2
    rw [hand] at hor; cases hor

theorem inn_reader_feeds {C : Circ} {v : W} {t m : Nat} {kk : Bool} (ht : t ∈ C.ids) (hO : arg C t kk = .gate m)
    (hI : Inn C v m) : Feeds C v t kk := by
  obtain ⟨⟨k2, hf2⟩, hs2⟩ := hI
  exact feeds_snoc hf2 hs2 ht hO

/-- Lemma 4, strong form.  If every block of the atom w is also a block of the atom v (different inputs), contradiction. -/
theorem atom_blocks_not_subset {n : Nat} {C : Circ} (X : Ctx n C) {x x' : Nat} {v w : W} (hx : x < n) (hx' : x' < n)
    (hxx : x ≠ x') (hA : Atom C x v) (hA' : Atom C x' w) (hsub : ∀ t k, Blk C w t k → Blk C v t k) : False := by
  have hWF := X.wf
  obtain ⟨hnd, rk, hrk, hout⟩ := X.wf
  obtain ⟨o, ho, hoi⟩ := X.out_gate
  have hle := e1_le_e2 x x'
  have hvt := atom_true X hx hA
  have key : ∀ N, ∀ t, rk t < N → Term C w t → val C (e1 x) t = val C (e2 x x') t := by
    intro N
    induction N with
    | zero => intro t h; exact absurd h (Nat.not_lt_zero _)
    | succ N ih =>
      intro t hN hterm
      obtain ⟨⟨k, hfw⟩, hns⟩ := hterm
      have ht := feeds_mem hfw
      obtain ⟨_, kv, hfv, hc⟩ := hsub t k ⟨hns, k, hfw, Or.inr rfl⟩
      rcases op_cases (C.defn t) with hand | hor
      · have hkv : kv = k := by
          rcases hc with h | h
          · rw [hand] at h; cases h
          · exact h
        subst hkv
        have s1 := wfeeds_true hWF (e1 x) hfv hvt
        have s2 := wval_mono C hWF _ _ hle t ht _ (reads_of_arg rfl) s1
        have other : wval C (e1 x) (arg C t (!kv)) = wval C (e2 x x') (arg C t (!kv)) := by
          by_cases hB : Feeds C w t (!kv)
          · obtain ⟨_, kv2, hfv2, hc2⟩ := hsub t (!kv) ⟨hns, !kv, hB, Or.inr rfl⟩
            have hk2 : kv2 = !kv := by
              rcases hc2 with h | h
              · rw [hand] at h; cases h
              · exact h
            subst hk2
            have h1 := wfeeds_true hWF (e1 x) hfv2 hvt
            have h2 := wval_mono C hWF _ _ hle t ht _ (reads_of_arg rfl) h1
            rw [h1, h2]
          · cases hO : arg C t (!kv) with
            | zero => rfl
            | inp j =>
              have hj : j ≠ x' := by
                intro e; subst e
                exact hB (and_reader_feeds hA' ht hand hO)
              exact e1_e2_off x x' j hj
            | gate m =>
              have hr : (C.defn t).reads (.gate m) := reads_of_arg hO
              obtain ⟨hm, hlt⟩ := hrk t ht m hr
              exact (atom_psys hA').run_val hWF _ _ (e1_e2_off x x') m hm
                (fun hc => hB (and_reader_core hA' ht hand hO hc))
                (fun hI => hB (inn_reader_feeds ht hO hI))
                (fun t' ht' hreach => ih t' (by have := reaches_rank hrk hreach; omega) ht')
        rw [val_and hWF (e1 x) ht hand kv, val_and hWF (e2 x x') ht hand kv, s1, s2, other]
      · have h1 := or_fed_true hWF (e1 x) hfv hor hvt
        have h2 := val_mono C hWF _ _ hle t ht h1
        rw [h1, h2]
  have := atom_out X hx' hA' (e1 x) (e2 x x') (e1_e2_off x x') ho
    (fun t ht => key (rk t + 1) t (Nat.lt_succ_self _) ht)
  rw [X.out_single ho x, X.out_pair ho hx hx' hxx] at this
  cases this

/-- Lemma 5, pair statement.  Two atoms (different inputs) whose terminals are all AND gates: some AND gate is fed by one on
    side k and by the other on the opposite side, unless one of the atoms feeds both sides of one AND gate. -/
theorem and_atoms_conflict {n : Nat} {C : Circ} (X : Ctx n C) {x x' : Nat} {v w : W} (hx : x < n) (hx' : x' < n)
    (hxx : x ≠ x') (hA : Atom C x v) (hA' : Atom C x' w)
    (hand : ∀ t, Term C v t → (C.defn t).op = .and) (hand' : ∀ t, Term C w t → (C.defn t).op = .and) :
    (∃ t k, (C.defn t).op = .and ∧ Feeds C v t k ∧ Feeds C w t (!k)) ∨
    (∃ t, (C.defn t).op = .and ∧ Feeds C v t false ∧ Feeds C v t true) ∨
    (∃ t, (C.defn t).op = .and ∧ Feeds C w t false ∧ Feeds C w t true) := by
  refine Classical.byContradiction fun hcon => ?_
  have hWF := X.wf
  obtain ⟨hnd, rk, hrk, hout⟩ := X.wf
  obtain ⟨o, ho, hoi⟩ := X.out_gate
  have N1 : ∀ t k, (C.defn t).op = .and → Feeds C v t k → Feeds C w t (!k) → False :=
    fun t k h1 h2 h3 => hcon (Or.inl ⟨t, k, h1, h2, h3⟩)
  have N2 : ∀ t k, (C.defn t).op = .and → Feeds C v t k → Feeds C v t (!k) → False := by
    intro t k h1 h2 h3
    cases k with
    | false => exact hcon (Or.inr (Or.inl ⟨t, h1, h2, h3⟩))
    | true => exact hcon (Or.inr (Or.inl ⟨t, h1, h3, h2⟩))
  have N3 : ∀ t k, (C.defn t).op = .and → Feeds C w t k → Feeds C w t (!k) → False := by
    intro t k h1 h2 h3
    cases k with
    | false => exact hcon (Or.inr (Or.inr ⟨t, h1, h2, h3⟩))
    | true => exact hcon (Or.inr (Or.inr ⟨t, h1, h3, h2⟩))
  have noopp : ∀ t k, (C.defn t).op = .and → (Feeds C v t k ∨ Feeds C w t k) →
      ¬ Feeds C v t (!k) ∧ ¬ Feeds C w t (!k) := by
    intro t k h1 h
    rcases h with h | h
    · exact ⟨N2 t k h1 h, N1 t k h1 h⟩
    · exact ⟨fun h' => N1 t (!k) h1 h' (by rw [Bool.not_not]; exact h), N3 t k h1 h⟩
  have S := (atom_psys hA).union (atom_psys hA')
  have H0 : ∀ j, ¬ (j = x ∨ j = x') → e0 j = e2 x x' j := by
    intro j h; simp [e0, e2, h]
  have key : ∀ N, ∀ t, rk t < N → (Term C v t ∨ Term C w t) → val C e0 t = val C (e2 x x') t := by
    intro N
    induction N with
    | zero => intro t h; exact absurd h (Nat.not_lt_zero _)
    | succ N ih =>
      intro t hN hterm
      have hand_t : (C.defn t).op = .and := by
        rcases hterm with h | h
        · exact hand t h
        · exact hand' t h
      obtain ⟨k, hk⟩ : ∃ k, Feeds C v t k ∨ Feeds C w t k := by
        rcases hterm with ⟨⟨k, hf⟩, _⟩ | ⟨⟨k, hf⟩, _⟩
        · exact ⟨k, Or.inl hf⟩
        · exact ⟨k, Or.inr hf⟩
      have ht : t ∈ C.ids := by
        rcases hk with h | h
        · exact feeds_mem h
        · exact feeds_mem h
      obtain ⟨nv, nw⟩ := noopp t k hand_t hk
      have other : wval C (e2 x x') (arg C t (!k)) = false := by
        cases hO : arg C t (!k) with
        | zero => rfl
        | inp j =>
          have hjx : j ≠ x := by
            intro e; subst e; exact nv (and_reader_feeds hA ht hand_t hO)
          have hjx' : j ≠ x' := by
            intro e; subst e; exact nw (and_reader_feeds hA' ht hand_t hO)
          simp [wval, evalW, e2, hjx, hjx']
        | gate m =>
          have hr : (C.defn t).reads (.gate m) := reads_of_arg hO
          obtain ⟨hm, hlt⟩ := hrk t ht m hr
          have := S.run_val hWF e0 (e2 x x') H0 m hm
            (fun hc => by
              rcases hc with hc | hc
              · exact nv (and_reader_core hA ht hand_t hO hc)
              · exact nw (and_reader_core hA' ht hand_t hO hc))
            (fun hI => by
              rcases hI with hI | hI
              · exact nv (inn_reader_feeds ht hO hI)
              · exact nw (inn_reader_feeds ht hO hI))
            (fun t' ht' hreach => ih t' (by have := reaches_rank hrk hreach; omega) ht')
          rw [wval_gate, ← this]; exact val_zero C hWF m hm
      rw [val_zero C hWF t ht, val_and hWF (e2 x x') ht hand_t k, other]; simp
  have := S.run_val hWF e0 (e2 x x') H0 o hoi
    (fun hc => by
      rcases hc with hc | hc
      · exact atom_core_not_out X hx hA ho hc
      · exact atom_core_not_out X hx' hA' ho hc)
    (fun hI => by
      rcases hI with hI | hI
      · exact not_soft_out ho hI.2
      · exact not_soft_out ho hI.2)
    (fun t ht _ => key (rk t + 1) t (Nat.lt_succ_self _) ht)
  rw [val_zero C hWF o hoi, X.out_pair ho hx hx' hxx] at this
  cases this

end Thr2Bound
