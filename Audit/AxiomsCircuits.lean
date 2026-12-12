import Circuits.Upper5
import Circuits.Merge3
import Circuits.Tight2
import Circuits.Tight3
/-! Axiom check for the circuit-model development (upper bounds, step bounds, tightness). -/
namespace Thr2
/-- non-vacuity: AND of two inputs is a size-1 circuit for thr2 on 2 inputs -/
theorem feasible_2_1 : Feasible 2 1 := by
  refine ⟨{ ids := [0], defn := fun _ => ⟨.and, .inp 0, .inp 1⟩, out := .gate 0 }, ⟨⟨by simp, fun _ => 0, ?_, ?_⟩, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, by simp [Circ.size]⟩
  · intro id hid m hm
    rcases hm with h | h <;> simp at h
  · intro m hm; simp at hm; simp [hm]
  · intro x
    refine ⟨⟨fun _ => x 0 && x 1, ?_⟩, ?_⟩
    · intro id hid; simp [evalG, evalW]
    · intro v hv
      have h0 : v 0 = (x 0 && x 1) := by simpa [evalG, evalW] using hv 0 (by simp)
      show evalW x v (.gate 0) = true ↔ thr2P 2 x
      simp only [evalW, h0, Bool.and_eq_true]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨0, 1, by omega, by omega, by omega, h1, h2⟩
      · rintro ⟨a, b, ha, hb, hab, hxa, hxb⟩
        have : (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by omega
        rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨hxa, hxb⟩
        · exact ⟨hxb, hxa⟩
  · intro id hid; simp at hid; subst hid; simp
  · intro h; simp at h
  · intro id hid m hm
    rcases hm with h | h <;> simp at h <;> omega
  · intro m hm; simp at hm
end Thr2
#print axioms Thr2.feasible_down
#print axioms Thr2.feasible_3n_minus_6
#print axioms Thr2.feasible_9
#print axioms Thr2.feasible_2_1
#print axioms Thr2.feasible_up
#print axioms Thr2.feasible_chain_from_9
#print axioms Thr2.step_between_two_and_three
#print axioms Thr2.fanout_le_two
#print axioms Thr2.and_reader_exclusion
#print axioms Thr2.tight_structure
#print axioms Thr2.input_is_read
