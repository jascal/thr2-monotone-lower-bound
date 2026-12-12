import Circuits.Elim
namespace Thr2

/-! Part 4: helper lemmas for the main induction. -/

theorem relabel_eq_inp (o : W) (i m' : Nat) (h : o.relabel i = .inp m') : ∃ m, o = .inp m ∧ m ≠ i ∧ tau i m = m' := by
  cases o with
  | inp m =>
    by_cases hm : m = i
    · simp [W.relabel, hm] at h
    · simp [W.relabel, hm] at h
      exact ⟨m, rfl, hm, h⟩
  | gate k => simp [W.relabel] at h
  | zero => simp [W.relabel] at h

theorem restrict_InLt (C : Circ) (N i : Nat) (hI : C.InLt N) (hi : i < N) : (C.restrict i).InLt (N - 1) := by
  have key : ∀ (o : W) m', o.relabel i = .inp m' → (∃ m, o = .inp m ∧ m < N) → m' < N - 1 := by
    intro o m' h ⟨m, hm, hmN⟩
    obtain ⟨m2, h2, h3, h4⟩ := relabel_eq_inp o i m' h
    rw [hm] at h2; cases h2
    subst h4
    exact tau_lt i m (N - 1) (by omega) h3 (by omega)
  refine ⟨?_, ?_⟩
  · intro id hid m' hm'
    rcases hm' with h | h
    · obtain ⟨m, hm, _, _⟩ := relabel_eq_inp _ i m' h
      exact key _ m' h ⟨m, hm, hI.1 id hid m (Or.inl hm)⟩
    · obtain ⟨m, hm, _, _⟩ := relabel_eq_inp _ i m' h
      exact key _ m' h ⟨m, hm, hI.1 id hid m (Or.inr hm)⟩
  · intro m' hm'
    obtain ⟨m, hm, _, _⟩ := relabel_eq_inp _ i m' hm'
    exact key _ m' hm' ⟨m, hm, hI.2 m hm⟩

theorem exists_min_rk (l : List Nat) (hl : l ≠ []) (rk : Nat → Nat) : ∃ a ∈ l, ∀ b ∈ l, rk a ≤ rk b := by
  induction l with
  | nil => exact absurd rfl hl
  | cons h t ih =>
    by_cases ht : t = []
    · subst ht; exact ⟨h, by simp, by simp⟩
    · obtain ⟨a, ha, hmin⟩ := ih ht
      by_cases hle : rk h ≤ rk a
      · refine ⟨h, by simp, ?_⟩
        intro b hb
        rcases List.mem_cons.mp hb with e | e
        · subst e; exact Nat.le_refl _
        · exact Nat.le_trans hle (hmin b e)
      · refine ⟨a, List.mem_cons_of_mem _ ha, ?_⟩
        intro b hb
        rcases List.mem_cons.mp hb with e | e
        · subst e; omega
        · exact hmin b e

theorem evalG_congr_x (x x' v : Nat → Bool) (g : Gate) (h : ∀ m, g.reads (.inp m) → x m = x' m) :
    evalG x v g = evalG x' v g := by
  unfold evalG
  have hl : evalW x v g.l = evalW x' v g.l := by
    cases hg : g.l with
    | inp m => have := h m (Or.inl hg); simp [evalW, this]
    | gate k => simp [evalW]
    | zero => simp [evalW]
  have hr : evalW x v g.r = evalW x' v g.r := by
    cases hg : g.r with
    | inp m => have := h m (Or.inr hg); simp [evalW, this]
    | gate k => simp [evalW]
    | zero => simp [evalW]
  rw [hl, hr]

theorem thr2P_pair (N a b : Nat) (ha : a < N) (hb : b < N) (hab : a ≠ b) :
    thr2P N (fun j => decide (j = a ∨ j = b)) := by
  exact ⟨a, b, ha, hb, hab, by simp, by simp⟩

theorem not_thr2P_single (N a : Nat) : ¬ thr2P N (fun j => decide (j = a)) := by
  rintro ⟨u, w, _, _, huw, hu, hw⟩
  simp at hu hw
  exact huw (hu.trans hw.symm)

/-- N >= 3: two distinct indices below N that avoid m (and a further avoid set) -/
theorem two_avoid (N m : Nat) (hN : 3 ≤ N) : ∃ a b, a < N ∧ b < N ∧ a ≠ b ∧ a ≠ m ∧ b ≠ m := by
  by_cases h0 : m = 0
  · exact ⟨1, 2, by omega, by omega, by omega, by omega, by omega⟩
  · by_cases h1 : m = 1
    · exact ⟨0, 2, by omega, by omega, by omega, by omega, by omega⟩
    · exact ⟨0, 1, by omega, by omega, by omega, by omega, by omega⟩

theorem one_avoid (N i j : Nat) (hN : 3 ≤ N) : ∃ a, a < N ∧ a ≠ i ∧ a ≠ j := by
  by_cases h0 : i = 0 ∨ j = 0
  · by_cases h1 : i = 1 ∨ j = 1
    · exact ⟨2, by omega, by omega, by omega⟩
    · exact ⟨1, by omega, by omega, by omega⟩
  · exact ⟨0, by omega, by omega, by omega⟩

/-- the output wire of a circuit computing thr2 on N >= 3 inputs is never a single input -/
theorem out_not_inp (C : Circ) (N : Nat) (hN : 3 ≤ N) (hC : C.Computes (thr2P N)) (m : Nat) : C.out ≠ .inp m := by
  intro h
  obtain ⟨a, b, ha, hb, hab, ham, hbm⟩ := two_avoid N m hN
  obtain ⟨⟨v, hv⟩, hu⟩ := hC.2 (fun j => decide (j = a ∨ j = b))
  have := (hu v hv).mpr (thr2P_pair N a b ha hb hab)
  rw [h] at this
  simp [evalW, Ne.symm ham, Ne.symm hbm] at this
end Thr2
