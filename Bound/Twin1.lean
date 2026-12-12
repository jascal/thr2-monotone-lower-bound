import Bound.Surgery
/-! Two of the three surgeries behind `NoTwin`:
    `twin_direct`: if an AND gate h reads the atom wire v on one side and v also feeds the other side, then h can be replaced
    by v.  `twin_same_side`: if two different slots of v lead to the same side of h (same block), one slot can be removed. -/
namespace Thr2Bound
open Thr2

theorem atom_not_soft {C : Circ} {x m : Nat} (hA : Atom C x (.gate m)) : ¬ Soft C m := by
  rcases hA with ⟨h, _⟩ | ⟨s, hs, _, _, hT, _⟩
  · cases h
  · cases hs; exact hT

theorem evalG_eq_of_args (a : Nat → Bool) (w w' : Nat → Bool) (C : Circ) (h : Nat) (k : Bool)
    (e1 : evalW a w (arg C h k) = evalW a w' (arg C h k)) (e2 : evalW a w (arg C h (!k)) = evalW a w' (arg C h (!k))) :
    evalG a w (C.defn h) = evalG a w' (C.defn h) := by
  have hl : evalW a w (C.defn h).l = evalW a w' (C.defn h).l := by
    cases k with
    | false => exact e1
    | true => exact e2
  have hr : evalW a w (C.defn h).r = evalW a w' (C.defn h).r := by
    cases k with
    | false => exact e2
    | true => exact e1
  unfold evalG; rw [hl, hr]

theorem out_congr {C : Circ} (hWF : C.WF) (a : Nat → Bool) (w w' : Nat → Bool) (h : ∀ m ∈ C.ids, w m = w' m) :
    evalW a w C.out = evalW a w' C.out := by
  obtain ⟨_, _, _, hout⟩ := hWF
  exact evalW_congr a w w' C.out (fun m hm => h m (hout m hm))

theorem twin_direct {n : Nat} {C : Circ} (X : Ctx n C) (hZ : C.ZF) (hI : C.InLt n) {v : W} {h : Nat} {k : Bool}
    (hh : h ∈ C.ids) (hand : (C.defn h).op = .and) (ha : arg C h k = v) (hf : Feeds C v h (!k)) :
    Feasible n (C.size - 1) := by
  have hWF := X.wf
  refine feasible_of_replace X.comp hZ hI hh (reads_of_arg ha) ?_
  intro a w hw hwg
  have key : val C a h = wval C a v := by
    rw [val_and hWF a hh hand k, ha]
    cases hv : wval C a v with
    | false => rfl
    | true => rw [wfeeds_true hWF a hf hv]; rfl
  have hv2 : evalW a w v = wval C a v := below_agree_wire hWF a hh w hw (reads_of_arg ha)
  exact out_congr hWF a w (val C a) (val_unique_free C hWF a w (val C a) (fun id => id = h)
    (fun id hid hne => hw id hid hne) (fun id hid _ => val_sat C hWF a id hid)
    (fun id hid => by rw [hid, hwg, hv2, key]))

/-- in a valuation that is free at g1 = OR(v, u) and gives g1 the value of u, truth still travels along every OR chain that
    does not start at the wire v -/
theorem forced_chain_true {C : Circ} {a : Nat → Bool} {w : Nat → Bool} {g1 : Nat} {q1 : Bool}
    (hw : ∀ id ∈ C.ids, id ≠ g1 → w id = evalG a w (C.defn id)) (hwg : w g1 = evalW a w (arg C g1 (!q1)))
    (hv : ∀ m, arg C g1 q1 = .gate m → ¬ Soft C m) {y : W} {t : Nat} {kt : Bool} (hf : Feeds C y t kt) :
    y ≠ arg C g1 q1 → evalW a w y = true → evalW a w (arg C t kt) = true := by
  induction hf with
  | direct _ hy => intro _ h; rw [hy]; exact h
  | via hg0 hy0 hs0 _ ih =>
    intro hne htrue
    rename_i y g0 kg0 t kt _
    apply ih (fun e => hv g0 e.symm hs0)
    show w g0 = true
    by_cases e : g0 = g1
    · subst e
      have hk : kg0 = !q1 := by
        cases kg0 <;> cases q1 <;> first | rfl | exact absurd hy0.symm hne
      rw [hwg, ← hk, hy0]; exact htrue
    · rw [hw g0 hg0 e, evalG_or hs0.1 kg0, hy0, htrue]; rfl

theorem twin_same_side {n : Nat} {C : Circ} (X : Ctx n C) (hZ : C.ZF) (hI : C.InLt n) {x : Nat} {v : W} (hA : Atom C x v)
    {g1 h : Nat} {q1 k : Bool} (hg1 : g1 ∈ C.ids) (hs1 : Soft C g1) (ha1 : arg C g1 q1 = v)
    (hf1 : Feeds C (.gate g1) h k) (hTh : ¬ Soft C h)
    {g2 : Nat} {q2 : Bool} (hg2 : g2 ∈ C.ids) (ha2 : arg C g2 q2 = v) (hne : g2 ≠ g1 ∨ q2 ≠ q1)
    (hth : Through C g2 q2 h k) : Feasible n (C.size - 1) := by
  have hWF := X.wf
  obtain ⟨o, ho, hoi⟩ := X.out_gate
  have hh := feeds_mem hf1
  refine feasible_of_replace X.comp hZ hI hg1 (reads_of_arg (rfl : arg C g1 (!q1) = arg C g1 (!q1))) ?_
  intro a w hw hwg
  have hvw : evalW a w v = wval C a v := below_agree_wire hWF a hg1 w hw (reads_of_arg ha1)
  have huw : evalW a w (arg C g1 (!q1)) = wval C a (arg C g1 (!q1)) := below_agree_wire hWF a hg1 w hw (reads_of_arg rfl)
  have hvns : ∀ m, arg C g1 q1 = .gate m → ¬ Soft C m := by
    intro m hm
    rw [ha1] at hm
    have hA2 := hA; rw [hm] at hA2
    exact atom_not_soft hA2
  cases hv : wval C a v with
  | false =>
    have key : val C a g1 = wval C a (arg C g1 (!q1)) := by
      rw [val_or hWF a hg1 hs1.1 q1, ha1, hv]; rfl
    exact out_congr hWF a w (val C a) (val_unique_free C hWF a w (val C a) (fun id => id = g1)
      (fun id hid hne => hw id hid hne) (fun id hid _ => val_sat C hWF a id hid)
      (fun id hid => by rw [hid, hwg, huw, key]))
  | true =>
    have hne1 : h ≠ g1 := fun e => hTh (e ▸ hs1)
    have run : ∀ g' ∈ C.ids, ¬ g' = g1 → ¬ Inn C (.gate g1) g' →
        (∀ t, Term C (.gate g1) t → Reaches C t g' → w t = val C a t) → w g' = val C a g' :=
      propagate_free2 C hWF a a w (val C a) (fun id => id = g1) (fun id hid hne => hw id hid hne)
        (fun id hid _ => val_sat C hWF a id hid) (fun _ => False) (fun m => m = g1) (Inn C (.gate g1)) (Term C (.gate g1))
        (fun o => o = .gate g1) (fun id hid => Or.inr (Or.inl hid)) (fun _ _ => rfl)
        (fun id _ o _ h => by
          rcases h with ⟨_, _, h⟩ | ⟨m, hm, hD⟩
          · exact absurd h (fun h => h)
          · left; rw [hm, hD])
        (fun id hid o hE ho => by subst hE; exact inn_or_term_of_reads hid ho)
        (fun id hid m hI ho => inn_or_term_of_inn hI hid ho)
    have tu : ∀ t, Term C (.gate g1) t → t = h := fun t ⟨⟨kt, hft⟩, hT⟩ => (term_unique hft hf1 hs1.2.1 hT hTh).1
    have nofeed : ¬ Feeds C (.gate g1) h (!k) := by
      intro hf'
      have := (term_unique hf' hf1 hs1.2.1 hTh hTh).2
      cases k <;> cases this
    -- side k of h is 1 in both valuations
    have sv : wval C a (arg C h k) = true := wfeeds_true hWF a (Feeds.via hg1 ha1 hs1 hf1) hv
    have sw : evalW a w (arg C h k) = true := by
      rcases hth with ⟨e1, e2⟩ | ⟨hs2, hf2⟩
      · subst e1; subst e2; rw [ha2, hvw]; exact hv
      · have hw2 : w g2 = true := by
          by_cases e : g2 = g1
          · subst e
            have hq : q2 = !q1 := by
              rcases hne with h0 | h0
              · exact absurd rfl h0
              · cases q1 <;> cases q2 <;> simp_all
            rw [hwg, ← hq, ha2, hvw]; exact hv
          · rw [hw g2 hg2 e, evalG_or hs2.1 q2, ha2, hvw, hv]; rfl
        exact forced_chain_true hw hwg hvns hf2 (fun e => hvns g2 e.symm hs2) hw2
    have hhv : w h = val C a h := by
      rw [hw h hh hne1, val_sat C hWF a h hh]
      apply evalG_eq_of_args a w (val C a) C h k
      · rw [sw]; exact sv.symm
      · cases hO : arg C h (!k) with
        | zero => rfl
        | inp j => rfl
        | gate m =>
          have hr : (C.defn h).reads (.gate m) := reads_of_arg hO
          have hm := wf_reads_mem hWF hh hr
          exact run m hm (fun e => nofeed (by rw [← e]; exact Feeds.direct hh hO))
            (fun hI => nofeed (inn_reader_feeds hh hO hI))
            (fun t ht hr' => by rw [tu t ht] at hr'; exact absurd hr' (no_cycle hWF hh hr))
    have all : ∀ m ∈ C.ids, ¬ m = g1 → ¬ Inn C (.gate g1) m → w m = val C a m :=
      fun m hm h1 h2 => run m hm h1 h2 (fun t ht _ => by rw [tu t ht]; exact hhv)
    rw [ho]
    exact all o hoi (fun e => hs1.2.2 (by rw [ho, e])) (fun hI => not_soft_out ho hI.2)

end Thr2Bound
