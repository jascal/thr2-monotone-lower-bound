import Bound.CountA
/-! Hypothesis hF of the count (identity (2) of the report as an inequality):  Eg + H + 2n <= size + 2. -/
namespace Thr2Bound
open Thr2

theorem lsum_const (l : List Nat) (c : Nat) : lsum l (fun _ => c) = c * l.length := by
  induction l with
  | nil => simp [lsum]
  | cons b l ih => simp only [lsum, List.length_cons]; rw [ih, Nat.mul_add]; omega

/-- two inputs of fan-out 1 do not share a gate-atom -/
theorem gate_atom_inj {n : Nat} {C : Circ} (X : Ctx n C) {s y y' : Nat} (hy : y < n) (hy' : y' < n)
    (hG : GateAtom C s y) (hG' : GateAtom C s y') : y = y' := by
  refine Classical.byContradiction fun hne => ?_
  obtain ⟨hf, hor, hT, k, hfe⟩ := hG
  obtain ⟨_, _, _, k', hfe'⟩ := hG'
  have := lone_block_quiet X hy hy' (fun e => hne e.symm) hf hfe hT hfe' (Or.inl hor)
  simp [wval, evalW, e1] at this

theorem aw_of_not_atom {C : Circ} {x : Nat} (h : ¬ Atom C x (aw C x)) : aw C x = .inp x := by
  by_cases h2 : 2 ≤ fan C (.inp x)
  · simp [aw, h2]
  · by_cases hex : ∃ s, GateAtom C s x
    · obtain ⟨s, hG⟩ := hex
      have hA : Atom C x (.gate s) := Or.inr ⟨s, rfl, hG⟩
      rw [atom_aw hA] at hA
      exact absurd hA h
    · simp [aw, h2, hex]

theorem count_hF {n : Nat} {C : Circ} (X : Ctx n C) (hZ : C.ZF) (hI : C.InLt n) :
    excessG C n + heavy C n + 2 * n ≤ C.size + 2 := by
  obtain ⟨hnd, _⟩ := X.wf
  have hid := fanout_identity X hZ hI
  have hid' : lsum C.ids (fun g => fan C (.gate g) - 1) = lsum C.ids (fun g => ex C g) := rfl
  rw [hid'] at hid
  -- split the gate sum
  have hsplit : lsum C.ids (fun g => ex C g) = excessG C n + lsum C.ids (fun g => ex C g * ind (GA C n g)) := by
    unfold excessG
    rw [← lsum_add]
    apply lsum_congr
    intro g _
    by_cases h : GA C n g
    · rw [ind_pos h, ind_neg (fun h' => h' h)]; simp
    · rw [ind_neg h, ind_pos h]; simp
  -- per input
  have px : ∀ x ∈ List.range n, (fan C (aw C x) - 2) + 2
      ≤ fan C (.inp x) + lsum C.ids (fun g => ex C g * ind (GateAtom C g x)) + ind (Lost C x) := by
    intro x hx
    have hxn := List.mem_range.mp hx
    by_cases hA : Atom C x (aw C x)
    · have hA0 := hA
      rcases hA with ⟨h, h2⟩ | ⟨s, hs, hG⟩
      · rw [h]; omega
      · have h3 := atom_fan_ge_two X hxn hA0
        rw [hs] at h3 ⊢
        obtain ⟨k, hfe⟩ := hG.2.2.2
        have h5 : ex C s * ind (GateAtom C s x) ≤ lsum C.ids (fun g => ex C g * ind (GateAtom C g x)) :=
          lsum_le_mem C.ids (fun g => ex C g * ind (GateAtom C g x)) s (feeds_mem hfe)
        rw [ind_pos hG, Nat.mul_one] at h5
        have h6 := hG.1
        have h7 : ex C s = fan C (.gate s) - 1 := rfl
        rw [h7] at h5
        omega
    · have hL : Lost C x := by
        rcases var_cases X hxn with h | h
        · exact absurd h hA
        · exact h
      rw [aw_of_not_atom hA, ind_pos hL, hL.1]; omega
  have s1 := lsum_mono (List.range n) _ _ px
  rw [lsum_add, lsum_add, lsum_add, lsum_const, List.length_range, lsum_swap] at s1
  have s2 : lsum C.ids (fun b => lsum (List.range n) (fun a => ex C b * ind (GateAtom C b a)))
      ≤ lsum C.ids (fun g => ex C g * ind (GA C n g)) := by
    apply lsum_mono
    intro g _
    rw [lsum_mul]
    apply Nat.mul_le_mul_left
    have t1 : lsum (List.range n) (fun a => ind (GateAtom C g a))
        ≤ lsum (List.range n) (fun a => ind (GA C n g ∧ GateAtom C g a)) := by
      apply lsum_mono
      intro a ha
      exact ind_mono (fun h => ⟨⟨a, List.mem_range.mp ha, h⟩, h⟩)
    refine Nat.le_trans t1 ?_
    apply lsum_ind_guard _ List.nodup_range
    intro _ a ha b hb ga gb
    exact gate_atom_inj X (List.mem_range.mp ha) (List.mem_range.mp hb) ga gb
  have s3 := lost_count X
  unfold heavy
  omega

end Thr2Bound
