import Bound.Struct
/-! Lemma 2 of the report: inputs of fan-out 1.  Standing hypotheses are collected in `Ctx` (a circuit computing threshold-2 on
    n >= 3 inputs in which every gate is the output or has a consumer, minimality fact M1). -/
namespace Thr2Bound
open Thr2

structure Ctx (n : Nat) (C : Circ) : Prop where
  hn : 3 ≤ n
  comp : C.Computes (thr2P n)
  m1 : ∀ k ∈ C.ids, C.out = .gate k ∨ ∃ id ∈ C.ids, (C.defn id).reads (.gate k)

theorem wf_reads_mem {C : Circ} (hWF : C.WF) {g m : Nat} (hg : g ∈ C.ids) (hr : (C.defn g).reads (.gate m)) : m ∈ C.ids := by
  obtain ⟨_, rk, hrk, _⟩ := hWF
  exact (hrk g hg m hr).1

theorem Ctx.wf {n : Nat} {C : Circ} (X : Ctx n C) : C.WF := X.comp.1

theorem Ctx.out_gate {n : Nat} {C : Circ} (X : Ctx n C) : ∃ o, C.out = .gate o ∧ o ∈ C.ids := by
  cases h : C.out with
  | inp m => exact absurd h (out_not_inp C n X.hn X.comp m)
  | zero =>
    obtain ⟨⟨v, hv⟩, hu⟩ := X.comp.2 (fun j => decide (j = 0 ∨ j = 1))
    have := (hu v hv).mpr (thr2P_pair n 0 1 (by have := X.hn; omega) (by have := X.hn; omega) (by omega))
    rw [h] at this
    simp [evalW] at this
  | gate o =>
    obtain ⟨_, _, _, hout⟩ := X.comp.1
    exact ⟨o, rfl, hout o h⟩

theorem Ctx.out_single {n : Nat} {C : Circ} (X : Ctx n C) {o : Nat} (ho : C.out = .gate o) (x : Nat) :
    val C (e1 x) o = false := by
  have h := (X.comp.2 (e1 x)).2 (val C (e1 x)) (val_sat C X.wf (e1 x))
  rw [ho] at h
  cases hv : val C (e1 x) o with
  | false => rfl
  | true => exact absurd (h.mp (by simpa [evalW] using hv)) (not_thr2P_single n x)

theorem Ctx.out_pair {n : Nat} {C : Circ} (X : Ctx n C) {o : Nat} (ho : C.out = .gate o) {x y : Nat}
    (hx : x < n) (hy : y < n) (hxy : x ≠ y) : val C (e2 x y) o = true := by
  have h := (X.comp.2 (e2 x y)).2 (val C (e2 x y)) (val_sat C X.wf (e2 x y))
  rw [ho] at h
  have := h.mpr (thr2P_pair n x y hx hy hxy)
  simpa [evalW] using this

theorem not_soft_out {C : Circ} {o : Nat} (ho : C.out = .gate o) : ¬ Soft C o := fun h => h.2.2 ho

theorem not_soft_and {C : Circ} {h : Nat} (ha : (C.defn h).op = .and) : ¬ Soft C h := by
  intro hs; have := hs.1; rw [ha] at this; cases this

theorem bool_ne_cases {b c : Bool} (h : b ≠ c) (hm : b = true → c = true) : b = false ∧ c = true := by
  cases b <;> cases c <;> simp_all

theorem wval_zero {C : Circ} (hWF : C.WF) {g : Nat} (hg : g ∈ C.ids) {o : W} (ho : (C.defn g).reads o) :
    wval C e0 o = false := by
  cases o with
  | zero => rfl
  | inp j => rfl
  | gate m => exact val_zero C hWF m (wf_reads_mem hWF hg ho)

/-- wire value written out -/
theorem wval_gate (C : Circ) (a : Nat → Bool) (m : Nat) : wval C a (.gate m) = val C a m := rfl
theorem wval_inp (C : Circ) (a : Nat → Bool) (j : Nat) : wval C a (.inp j) = a j := rfl

theorem val_and {C : Circ} (hWF : C.WF) (a : Nat → Bool) {h : Nat} (hh : h ∈ C.ids) (ha : (C.defn h).op = .and) (k : Bool) :
    val C a h = (wval C a (arg C h k) && wval C a (arg C h (!k))) := by
  rw [val_sat C hWF a h hh, evalG_and ha k]; rfl

theorem val_or {C : Circ} (hWF : C.WF) (a : Nat → Bool) {h : Nat} (hh : h ∈ C.ids) (ha : (C.defn h).op = .or) (k : Bool) :
    val C a h = (wval C a (arg C h k) || wval C a (arg C h (!k))) := by
  rw [val_sat C hWF a h hh, evalG_or ha k]; rfl

theorem wfeeds_true {C : Circ} (hWF : C.WF) (a : Nat → Bool) {w : W} {t : Nat} {k : Bool} (h : Feeds C w t k) :
    wval C a w = true → wval C a (arg C t k) = true :=
  feeds_true (val_sat C hWF a) h

/-- an OR gate fed by a wire is 1 when the wire is 1 -/
theorem or_fed_true {C : Circ} (hWF : C.WF) (a : Nat → Bool) {w : W} {t : Nat} {k : Bool} (h : Feeds C w t k)
    (hor : (C.defn t).op = .or) (hw : wval C a w = true) : val C a t = true := by
  rw [val_or hWF a (feeds_mem h) hor k, wfeeds_true hWF a h hw]; rfl

/-- Lemma 1 for an input of fan-out 1: its single terminal must change when the input is switched on next to another input. -/
theorem lone_term_changes {n : Nat} {C : Circ} (X : Ctx n C) {y z t : Nat} {k : Bool} (hy : y < n) (hz : z < n) (hzy : z ≠ y)
    (hf : fan C (.inp y) = 1) (hfeed : Feeds C (.inp y) t k) (hT : ¬ Soft C t) :
    val C (e1 z) t = false ∧ val C (e2 z y) t = true := by
  obtain ⟨o, ho, hoi⟩ := X.out_gate
  have hne : val C (e1 z) t ≠ val C (e2 z y) t := by
    intro heq
    have := (wire_psys C y).run_val X.wf (e1 z) (e2 z y) (e1_e2_off z y) o hoi (fun h => h)
      (fun h => not_soft_out ho h.2)
      (fun t' ht' _ => by
        obtain ⟨⟨k', hf'⟩, hns⟩ := ht'
        obtain ⟨e, _⟩ := term_unique hf' hfeed hf hns hT
        rw [e]; exact heq)
    rw [X.out_single ho z, X.out_pair ho hz hy hzy] at this
    cases this
  exact bool_ne_cases hne (val_mono C X.wf _ _ (e1_le_e2 z y) t (feeds_mem hfeed))

/-- the system "everything above y": inner gates of y and all gates at or above its terminal -/
theorem above_psys {C : Circ} {y t : Nat} {k : Bool} (hf : fan C (.inp y) = 1) (hfeed : Feeds C (.inp y) t k)
    (hT : ¬ Soft C t) :
    PSys C (fun j => j = y) (fun m => Inn C (.inp y) m ∨ Reaches C t m) (fun _ => False) (fun _ => False) (fun _ => False) := by
  have hit : ∀ g, Inn C (.inp y) g ∨ Term C (.inp y) g → Inn C (.inp y) g ∨ Reaches C t g := by
    intro g h
    rcases h with h | h
    · exact Or.inl h
    · obtain ⟨⟨k', hf'⟩, hns⟩ := h
      obtain ⟨e, _⟩ := term_unique hf' hfeed hf hns hT
      rw [e]; exact Or.inr (Reaches.refl t)
  refine ⟨?_, fun _ _ _ h _ => absurd h (fun h => h), fun _ _ _ h _ => absurd h (fun h => h)⟩
  intro g hg o ho h
  right
  rcases h with ⟨j, hj, hD⟩ | ⟨m, hm, hI | hR⟩
  · subst hD; subst hj
    exact hit g (inn_or_term_of_reads hg ho)
  · subst hm; exact hit g (inn_or_term_of_inn hI hg ho)
  · subst hm; exact Or.inr (Reaches.step hg ho hR)

/-- the other operand of the terminal of a fan-out-1 input does not depend on that input -/
theorem lone_other_side_indep {C : Circ} (hWF : C.WF) {y t : Nat} {k : Bool} (hf : fan C (.inp y) = 1)
    (hfeed : Feeds C (.inp y) t k) (hT : ¬ Soft C t) (a a' : Nat → Bool) (H0 : ∀ j, ¬ j = y → a j = a' j) :
    wval C a (arg C t (!k)) = wval C a' (arg C t (!k)) := by
  have ht := feeds_mem hfeed
  cases hO : arg C t (!k) with
  | zero => rfl
  | inp j =>
    have hj : j ≠ y := by
      intro e; subst e
      have := term_side_unique hfeed hf hT hO
      cases k <;> cases this
    exact H0 j hj
  | gate m =>
    have hr : (C.defn t).reads (.gate m) := reads_of_arg hO
    have hm : m ∈ C.ids := wf_reads_mem hWF ht hr
    refine (above_psys hf hfeed hT).run_val hWF a a' H0 m hm ?_ (fun h => h) (fun _ h _ => absurd h (fun h => h))
    intro hc
    rcases hc with hI | hR
    · obtain ⟨⟨km, hfm⟩, hsm⟩ := hI
      have h1 := inn_feeds_term hfm hsm hf hfeed hT
      have := term_side_unique h1 hsm.2.1 hT hO
      cases k <;> cases this
    · exact no_cycle hWF ht hr hR

/-- Lemma 2 (i): no other wire feeding the block of a fan-out-1 input y is 1 on a single input z != y. -/
theorem lone_block_quiet {n : Nat} {C : Circ} (X : Ctx n C) {y z t : Nat} {k k' : Bool} (hy : y < n) (hz : z < n) (hzy : z ≠ y)
    (hf : fan C (.inp y) = 1) (hfeed : Feeds C (.inp y) t k) (hT : ¬ Soft C t)
    {u : W} (hfu : Feeds C u t k') (hblk : (C.defn t).op = .or ∨ k' = k) :
    wval C (e1 z) u = false := by
  have hWF := X.wf
  have ht := feeds_mem hfeed
  obtain ⟨c1, c2⟩ := lone_term_changes X hy hz hzy hf hfeed hT
  cases hu : wval C (e1 z) u with
  | false => rfl
  | true =>
    have hside := wfeeds_true hWF (e1 z) hfu hu
    rcases op_cases (C.defn t) with hand | hor
    · rcases hblk with h | h
      · rw [hand] at h; cases h
      · subst h
        have h1 := val_and hWF (e1 z) ht hand k'
        have h2 := val_and hWF (e2 z y) ht hand k'
        have h3 := lone_other_side_indep hWF hf hfeed hT (e1 z) (e2 z y) (e1_e2_off z y)
        have h4 := wval_mono C hWF _ _ (e1_le_e2 z y) t ht _ (reads_of_arg rfl) hside
        rw [hside, c1] at h1
        rw [h4, c2, ← h3] at h2
        rw [← h2] at h1
        simp at h1
    · have := or_fed_true hWF (e1 z) hfu hor hu
      rw [c1] at this; cases this

/-- Lemma 2 (ii) and (iv): if the terminal of a fan-out-1 input y is an OR gate s, then s is not the output and s(e_z) = [z = y]. -/
theorem lone_or_values {n : Nat} {C : Circ} (X : Ctx n C) {y s : Nat} {k : Bool} (hy : y < n)
    (hf : fan C (.inp y) = 1) (hfeed : Feeds C (.inp y) s k) (hT : ¬ Soft C s) (hor : (C.defn s).op = .or) :
    C.out ≠ .gate s ∧ val C (e1 y) s = true ∧ ∀ z, z < n → z ≠ y → val C (e1 z) s = false := by
  have h1 : val C (e1 y) s = true := or_fed_true X.wf (e1 y) hfeed hor (by simp [wval, evalW, e1])
  refine ⟨?_, h1, fun z hz hzy => (lone_term_changes X hy hz hzy hf hfeed hT).1⟩
  intro ho
  rw [X.out_single ho y] at h1; cases h1

/-- for a fan-out-1 input y whose terminal is an AND gate h: the other operand of h is 1 on every other single input -/
theorem lost_other_side {n : Nat} {C : Circ} (X : Ctx n C) {y z h : Nat} {k : Bool} (hy : y < n) (hz : z < n) (hzy : z ≠ y)
    (hf : fan C (.inp y) = 1) (hfeed : Feeds C (.inp y) h k) (hand : (C.defn h).op = .and) :
    wval C (e1 z) (arg C h (!k)) = true := by
  have hT := not_soft_and hand
  obtain ⟨_, c2⟩ := lone_term_changes X hy hz hzy hf hfeed hT
  have h2 := val_and X.wf (e2 z y) (feeds_mem hfeed) hand k
  rw [c2, ← lone_other_side_indep X.wf hf hfeed hT (e1 z) (e2 z y) (e1_e2_off z y)] at h2
  cases hh : wval C (e1 z) (arg C h (!k)) with
  | true => rfl
  | false => rw [hh] at h2; simp at h2

/-- Lemma 2 (iii): at most one input of fan-out 1 has an AND gate as its terminal (the "lost variable"). -/
theorem lost_unique {n : Nat} {C : Circ} (X : Ctx n C) {y y' h h' : Nat} {k k' : Bool} (hy : y < n) (hy' : y' < n)
    (hf : fan C (.inp y) = 1) (hf' : fan C (.inp y') = 1)
    (hfeed : Feeds C (.inp y) h k) (hfeed' : Feeds C (.inp y') h' k')
    (hand : (C.defn h).op = .and) (hand' : (C.defn h').op = .and) : y = y' := by
  refine Classical.byContradiction fun hne => ?_
  have hWF := X.wf
  have hT := not_soft_and hand
  have hT' := not_soft_and hand'
  have hh := feeds_mem hfeed
  have hh' := feeds_mem hfeed'
  by_cases hhh : h = h'
  · subst hhh
    by_cases hk : k' = k
    · -- same block: the wire y' itself is 1 on e_{y'}
      have := lone_block_quiet X hy hy' (Ne.symm hne) hf hfeed hT hfeed' (Or.inr hk)
      simp [wval, evalW, e1] at this
    · have hk' : k' = !k := by cases k <;> cases k' <;> simp_all
      obtain ⟨z, hz, hzy, hzy'⟩ := one_avoid n y y' X.hn
      have h1 := lost_other_side X hy hz hzy hf hfeed hand
      rw [← hk'] at h1
      have h2 := lone_block_quiet X hy' hz hzy' hf' hfeed' hT' (Feeds.direct hh rfl) (Or.inr rfl)
      rw [h1] at h2; cases h2
  · -- different AND gates
    have hz1 := lost_other_side X hy hy' (Ne.symm hne) hf hfeed hand
    -- h' is 0 on e_{y'} and on the zero input
    have hv0 : val C e0 h' = val C (e1 y') h' := by
      have a1 := val_and hWF e0 hh' hand' k'
      have a2 := val_and hWF (e1 y') hh' hand' k'
      have a3 := lone_other_side_indep hWF hf' hfeed' hT' e0 (e1 y') (e0_e1_off y')
      have a4 : wval C e0 (arg C h' (!k')) = false := wval_zero hWF hh' (reads_of_arg rfl)
      rw [a4] at a1 a3
      rw [← a3] at a2
      rw [a1, a2]; simp
    cases hO : arg C h (!k) with
    | zero => rw [hO] at hz1; simp [wval, evalW] at hz1
    | inp j =>
      rw [hO] at hz1
      have hj : j = y' := by simpa [wval, evalW, e1] using hz1
      subst hj
      have := term_unique (Feeds.direct hh hO) hfeed' hf' hT hT'
      exact hhh this.1
    | gate m =>
      rw [hO] at hz1
      have hr : (C.defn h).reads (.gate m) := reads_of_arg hO
      have hm : m ∈ C.ids := wf_reads_mem hWF hh hr
      have := (wire_psys C y').run_val hWF e0 (e1 y') (e0_e1_off y') m hm (fun h => h)
        (fun hI => by
          rcases inn_or_term_of_inn hI hh hr with h1 | h1
          · exact hT h1.2
          · obtain ⟨⟨k2, hf2⟩, _⟩ := h1
            exact hhh (term_unique hf2 hfeed' hf' hT hT').1)
        (fun t' ht' _ => by
          obtain ⟨⟨k2, hf2⟩, hns⟩ := ht'
          obtain ⟨e, _⟩ := term_unique hf2 hfeed' hf' hns hT'
          rw [e]; exact hv0)
      rw [val_zero C hWF m hm] at this
      rw [wval_gate, ← this] at hz1
      cases hz1

end Thr2Bound
