import Circuits.Defs
/-! Lemma 1 (propagation) of the claimed threshold-2 bound, in the abstract form that also covers its two variants.
    Setting: two input assignments `a`, `a'` that agree outside the set `Dx` of inputs; valuations `v`, `v'` of the same circuit.
    `Core` = gates that can differ because of `Dx`, `Exit` = the wires through which the difference leaves the core,
    `Inner` = gates that consume exit wires only through fan-out-1 chains (excluded gates), `Term` = terminals (gates where the
    difference is allowed to arrive and whose agreement is a hypothesis).  Conclusion: every gate that is neither core nor inner agrees,
    provided every terminal at or below it agrees. -/
namespace Thr2Bound
open Thr2

/-- `Reaches C t g`: g is `t` or can be reached from `t` by following consumers (g is above t). -/
inductive Reaches (C : Circ) : Nat → Nat → Prop
  | refl (t : Nat) : Reaches C t t
  | step {t m g : Nat} : g ∈ C.ids → (C.defn g).reads (.gate m) → Reaches C t m → Reaches C t g

theorem propagate (C : Circ) (hWF : C.WF) (a a' v v' : Nat → Bool) (hv : C.Sat a v) (hv' : C.Sat a' v')
    (Dx : Nat → Prop) (Core Inner Term : Nat → Prop) (Exit : W → Prop)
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
      · -- every operand of g agrees
        have hop : ∀ o : W, (C.defn g).reads o → evalW a v o = evalW a' v' o := by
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
        have e1 := hv g hg
        have e2 := hv' g hg
        have hl := hop (C.defn g).l (Or.inl rfl)
        have hr := hop (C.defn g).r (Or.inr rfl)
        have : evalG a v (C.defn g) = evalG a' v' (C.defn g) := by
          unfold evalG; rw [hl, hr]
        rw [e1, e2, this]
  intro g hg
  exact key (rk g + 1) g hg (Nat.lt_succ_self _)

end Thr2Bound
