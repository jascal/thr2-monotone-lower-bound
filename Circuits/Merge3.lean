import Circuits.Merge2
import Circuits.Upper5
namespace Thr2

theorem lt_foldr_max (l : List Nat) : ∀ m ∈ l, m < l.foldr max 0 + 1 := by
  intro m hm
  have h := le_foldr l (fun a => a) m hm
  exact Nat.lt_succ_of_le h

/-- THE MERGE STEP: opt(n+1) <= opt(n) + 3 for n >= 1. -/
theorem feasible_up (n k : Nat) (hn : 1 ≤ n) (h : Feasible n k) : Feasible (n + 1) (k + 3) := by
  obtain ⟨C, hC, hZ, hI, hs⟩ := h
  let M : Nat := C.ids.foldr max 0 + 1
  have hM : ∀ m ∈ C.ids, m < M := fun m hm => lt_foldr_max C.ids m hm
  refine ⟨mergeCirc C n M, merge_computes C n M hn hM hC, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro id hid
    rcases (mem_merge C n M id).mp hid with hid | hid | hid | hid
    · rw [md_old C n M id (hM id hid)]
      exact ⟨rdI_ne_zero _ M (hZ.1 id hid).1, rdI_ne_zero _ M (hZ.1 id hid).2⟩
    · rw [hid, md_M]; simp
    · rw [hid, md_M1]; simp
    · rw [hid, md_M2]; exact ⟨rdI_ne_zero _ M hZ.2, by simp⟩
  · simp [mergeCirc]
  · intro id hid m hm
    rcases (mem_merge C n M id).mp hid with hid | hid | hid | hid
    · rw [md_old C n M id (hM id hid)] at hm
      have := rdI_reads_inp _ M m hm
      have := hI.1 id hid m this.1
      omega
    · rw [hid, md_M] at hm; rcases hm with h | h <;> simp at h <;> omega
    · rw [hid, md_M1] at hm; rcases hm with h | h <;> simp at h <;> omega
    · rw [hid, md_M2] at hm
      rcases hm with h | h
      · have := rdI_eq_inp _ M m h
        have := hI.2 m this.1
        omega
      · simp at h
  · intro m hm; simp [mergeCirc] at hm
  · have hs' : C.ids.length ≤ k := hs
    simp [Circ.size, mergeCirc]; omega

/-- opt(n+1) <= opt(n)+3 and the earlier 3n-6 bound agree: the chain from the 3x3 grid -/
theorem feasible_chain_from_9 : ∀ j : Nat, Feasible (9 + j) (21 + 3 * j) := by
  intro j
  induction j with
  | zero => exact feasible_9
  | succ j ih =>
    have := feasible_up (9 + j) (21 + 3 * j) (by omega) ih
    have e1 : 9 + j + 1 = 9 + (j + 1) := by omega
    have e2 : 21 + 3 * j + 3 = 21 + 3 * (j + 1) := by omega
    rw [e1, e2] at this
    exact this

/-- Together with `feasible_down`: for n >= 2 the optimal sizes satisfy 2 <= opt(n+1) - opt(n) <= 3 (as Feasible statements). -/
theorem step_between_two_and_three (n k : Nat) (hn : 2 ≤ n) :
    (Feasible (n + 1) (k + 2) → Feasible n k) ∧ (Feasible n k → Feasible (n + 1) (k + 3)) :=
  ⟨feasible_down n k hn, feasible_up n k (by omega)⟩
end Thr2
