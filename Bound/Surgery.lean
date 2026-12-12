import Bound.Classes
/-! Circuit surgery for the remaining minimality fact.  `replace_lower_computes`: a gate g may be replaced by one of its
    operands u if, for every input, the valuation in which g takes the value of u (all other gates evaluated as usual) has the
    same output as the true valuation.  Two applications: an AND gate h = v AND (.. OR v OR ..) is replaced by v
    (`twin_direct`), and a duplicate slot of v inside one OR block is removed (`twin_same_side`). -/
namespace Thr2Bound
open Thr2

/-- propagation lemma where free gates may also be core or inner gates -/
theorem propagate_free2 (C : Circ) (hWF : C.WF) (a a' v v' : Nat → Bool) (Free : Nat → Prop)
    (hv : ∀ id ∈ C.ids, ¬ Free id → v id = evalG a v (C.defn id))
    (hv' : ∀ id ∈ C.ids, ¬ Free id → v' id = evalG a' v' (C.defn id))
    (Dx : Nat → Prop) (Core Inner Term : Nat → Prop) (Exit : W → Prop)
    (HF : ∀ id, Free id → Term id ∨ Core id ∨ Inner id)
    (H0 : ∀ j, ¬ Dx j → a j = a' j)
    (H1 : ∀ id ∈ C.ids, ∀ o : W, (C.defn id).reads o →
        ((∃ j, o = .inp j ∧ Dx j) ∨ (∃ m, o = .gate m ∧ Core m)) → Exit o ∨ Core id)
    (H2 : ∀ id ∈ C.ids, ∀ o : W, Exit o → (C.defn id).reads o → Inner id ∨ Term id)
    (H3 : ∀ id ∈ C.ids, ∀ m, Inner m → (C.defn id).reads (.gate m) → Inner id ∨ Term id) :
    ∀ g ∈ C.ids, ¬ Core g → ¬ Inner g → (∀ t, Term t → Reaches C t g → v t = v' t) → v g = v' g := by
  obtain ⟨hnd, rk, hrk, hout⟩ := hWF
  have key : ∀ N, ∀ g ∈ C.ids, rk g < N → ¬ Core g → ¬ Inner g →
      (∀ t, Term t → Reaches C t g → v t = v' t) → v g = v' g := by
    intro N
    induction N with
    | zero => intro g _ h; exact absurd h (Nat.not_lt_zero _)
    | succ N ih =>
      intro g hg hN hC hI hT
      by_cases hTg : Term g
      · exact hT g hTg (Reaches.refl g)
      · have hop : ∀ o : W, (C.defn g).reads o → evalW a v o = evalW a' v' o := by
          intro o ho
          cases o with
          | zero => rfl
          | inp j =>
            by_cases hD : Dx j
            · rcases H1 g hg (.inp j) ho (Or.inl ⟨j, rfl, hD⟩) with hE | hE
              · rcases H2 g hg _ hE ho with h | h
                · exact absurd h hI
                · exact absurd h hTg
              · exact absurd hE hC
            · exact H0 j hD
          | gate m =>
            by_cases hCm : Core m
            · rcases H1 g hg (.gate m) ho (Or.inr ⟨m, rfl, hCm⟩) with hE | hE
              · rcases H2 g hg _ hE ho with h | h
                · exact absurd h hI
                · exact absurd h hTg
              · exact absurd hE hC
            · by_cases hIm : Inner m
              · rcases H3 g hg m hIm ho with h | h
                · exact absurd h hI
                · exact absurd h hTg
              · by_cases hEm : Exit (.gate m)
                · rcases H2 g hg _ hEm ho with h | h
                  · exact absurd h hI
                  · exact absurd h hTg
                · obtain ⟨hmem, hlt⟩ := hrk g hg m ho
                  have := ih m hmem (by omega) hCm hIm (fun t ht hr => hT t ht (Reaches.step hg ho hr))
                  simpa [evalW] using this
        have hnF : ¬ Free g := by
          intro hf
          rcases HF g hf with h | h | h
          · exact hTg h
          · exact hC h
          · exact hI h
        have e1 := hv g hg hnF
        have e2 := hv' g hg hnF
        have hl := hop (C.defn g).l (Or.inl rfl)
        have hr := hop (C.defn g).r (Or.inr rfl)
        have : evalG a v (C.defn g) = evalG a' v' (C.defn g) := by
          unfold evalG; rw [hl, hr]
        rw [e1, e2, this]
  intro g hg
  exact key (rk g + 1) g hg (Nat.lt_succ_self _)

/-- a valuation that is free at g agrees with the true valuation on every gate that is not at or above g -/
theorem below_agree {C : Circ} (hWF : C.WF) (a : Nat → Bool) (g : Nat) (w : Nat → Bool)
    (hw : ∀ id ∈ C.ids, id ≠ g → w id = evalG a w (C.defn id)) :
    ∀ m ∈ C.ids, ¬ Reaches C g m → w m = val C a m := by
  intro m hm hnr
  exact propagate_free2 C hWF a a w (val C a) (fun id => id = g) (fun id hid hne => hw id hid hne)
    (fun id hid _ => val_sat C hWF a id hid) (fun _ => False) (fun m => Reaches C g m) (fun _ => False) (fun _ => False)
    (fun _ => False) (fun id hid => Or.inr (Or.inl (by rw [hid]; exact Reaches.refl g))) (fun _ _ => rfl)
    (fun id hid o ho h => by
      rcases h with ⟨_, _, h⟩ | ⟨m, hm, hR⟩
      · exact absurd h (fun h => h)
      · subst hm; exact Or.inr (Reaches.step hid ho hR))
    (fun _ _ _ h _ => absurd h (fun h => h)) (fun _ _ _ h _ => absurd h (fun h => h)) m hm hnr (fun h => h)
    (fun _ h _ => absurd h (fun h => h))

/-- the wire of an operand of g has the same value in a valuation that is free at g -/
theorem below_agree_wire {C : Circ} (hWF : C.WF) (a : Nat → Bool) {g : Nat} (hg : g ∈ C.ids) (w : Nat → Bool)
    (hw : ∀ id ∈ C.ids, id ≠ g → w id = evalG a w (C.defn id)) {u : W} (hu : (C.defn g).reads u) :
    evalW a w u = wval C a u := by
  cases u with
  | zero => rfl
  | inp j => rfl
  | gate m => exact below_agree hWF a g w hw m (wf_reads_mem hWF hg hu) (no_cycle hWF hg hu)

/-- replace a gate by one of its operands, under a semantic condition on the output -/
theorem replace_lower_computes (C : Circ) (P : (Nat → Bool) → Prop) (hC : C.Computes P) (g : Nat) (hg : g ∈ C.ids) (u : W)
    (hu : (C.defn g).reads u)
    (H : ∀ a w, (∀ id ∈ C.ids, id ≠ g → w id = evalG a w (C.defn id)) → w g = evalW a w u →
      evalW a w C.out = evalW a (val C a) C.out) :
    (C.replace g u).Computes P ∧ (C.replace g u).size + 1 = C.size := by
  have hWF0 := hC.1
  obtain ⟨⟨hnd, rk, hrk, hout⟩, hx⟩ := hC
  have hwk : ∀ m, u = .gate m → m ∈ C.ids ∧ m ≠ g ∧ rk m < rk g := by
    intro m hm
    have := hrk g hg m (by rw [← hm]; exact hu)
    exact ⟨this.1, by intro e; subst e; exact absurd this.2 (Nat.lt_irrefl _), this.2⟩
  have hsize : (C.replace g u).size + 1 = C.size := by
    have h1 := List.length_erase_of_mem hg
    have hpos : 0 < C.ids.length := List.length_pos_of_mem hg
    simp only [Circ.replace, Circ.size]; omega
  have hne : ∀ (o : W) (m : Nat), o.subst g u = W.gate m → m ≠ g := by
    intro o m hm
    rcases subst_gate_ne o g u m hm with ⟨_, h⟩ | ⟨_, h⟩
    · exact h
    · exact (hwk m h).2.1
  have hWF' : (C.replace g u).WF := by
    refine ⟨hnd.erase g, rk, ?_, ?_⟩
    · intro id hid m hm
      have hid' := (mem_erase_iff' hnd).mp hid
      have hread : ((C.defn id).subst g u).reads (.gate m) := hm
      have main : ((C.defn id).reads (.gate m) ∧ m ≠ g) ∨ ((C.defn id).reads (.gate g) ∧ u = .gate m) := by
        rcases hread with h | h
        · rcases subst_gate_ne _ g u m h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨Or.inl h1, h2⟩
          · exact Or.inr ⟨Or.inl h1, h2⟩
        · rcases subst_gate_ne _ g u m h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨Or.inr h1, h2⟩
          · exact Or.inr ⟨Or.inr h1, h2⟩
      rcases main with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have := hrk id hid'.2 m h1
        exact ⟨(mem_erase_iff' hnd).mpr ⟨h2, this.1⟩, this.2⟩
      · have h3 := hrk id hid'.2 g h1
        have h4 := hwk m h2
        exact ⟨(mem_erase_iff' hnd).mpr ⟨h4.2.1, h4.1⟩, Nat.lt_trans h4.2.2 h3.2⟩
    · intro m hm
      rcases subst_gate_ne C.out g u m hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact (mem_erase_iff' hnd).mpr ⟨h2, hout m h1⟩
      · have h4 := hwk m h2
        exact (mem_erase_iff' hnd).mpr ⟨h4.2.1, h4.1⟩
  refine ⟨⟨hWF', ?_⟩, hsize⟩
  intro x
  refine ⟨exists_sat _ hWF' x, ?_⟩
  intro v' hv'
  have hwu : evalW x (fun m => if m = g then evalW x v' u else v' m) u = evalW x v' u := by
    apply evalW_congr
    intro m hm
    have := (hwk m hm).2.1
    simp [this]
  have hwg : (fun m => if m = g then evalW x v' u else v' m) g
      = evalW x (fun m => if m = g then evalW x v' u else v' m) u := by
    rw [hwu]; simp
  have hspec : ∀ id ∈ C.ids, id ≠ g → (fun m => if m = g then evalW x v' u else v' m) id
      = evalG x (fun m => if m = g then evalW x v' u else v' m) (C.defn id) := by
    intro id hid hik
    have h1 : (fun m => if m = g then evalW x v' u else v' m) id = v' id := by simp [hik]
    have h2 : v' id = evalG x v' ((C.defn id).subst g u) := hv' id ((mem_erase_iff' hnd).mpr ⟨hik, hid⟩)
    have h3 : evalG x v' ((C.defn id).subst g u)
        = evalG x (fun m => if m = g then evalW x v' u else v' m) ((C.defn id).subst g u) := by
      apply evalG_congr
      intro m hm
      have hmk : m ≠ g := by
        rcases hm with h | h
        · exact hne _ m h
        · exact hne _ m h
      simp [hmk]
    rw [h1, h2, h3, evalG_subst x _ g u hwg]
  have hH := H x _ hspec hwg
  have h4 : evalW x v' (C.out.subst g u) = evalW x (fun m => if m = g then evalW x v' u else v' m) (C.out.subst g u) := by
    apply evalW_congr
    intro m hm
    have hmk := hne _ m hm
    simp [hmk]
  show evalW x v' (C.out.subst g u) = true ↔ P x
  rw [h4, evalW_subst x _ g u hwg, hH]
  exact (hx x).2 (val C x) (val_sat C hWF0 x)

/-- packaging: a replacement by an operand gives a smaller feasible circuit -/
theorem feasible_of_replace {n : Nat} {C : Circ} (hC : C.Computes (thr2P n)) (hZ : C.ZF) (hI : C.InLt n) {g : Nat}
    (hg : g ∈ C.ids) {u : W} (hu : (C.defn g).reads u)
    (H : ∀ a w, (∀ id ∈ C.ids, id ≠ g → w id = evalG a w (C.defn id)) → w g = evalW a w u →
      evalW a w C.out = evalW a (val C a) C.out) : Feasible n (C.size - 1) := by
  obtain ⟨h1, h2⟩ := replace_lower_computes C _ hC g hg u hu H
  have hu0 : u ≠ .zero := by
    rcases hu with h | h
    · rw [← h]; exact (hZ.1 g hg).1
    · rw [← h]; exact (hZ.1 g hg).2
  exact ⟨C.replace g u, h1, replace_ZF C g u hZ hu0, replace_InLt C n g u hI hg (Or.inr hu), by omega⟩

end Thr2Bound
