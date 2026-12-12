import Circuits.Tight2
namespace Thr2

/-! Normal form of a circuit that is two gates above the smaller optimum (all statements proved from the earlier lemmas):
    Let C compute thr2 on n+1 inputs (n >= 2), zero-free, with C.size <= k+3, where no k-gate circuit exists for n inputs,
    and C is minimal (no circuit with C.size - 1 gates for n+1 inputs).  Then
      (a) no dead gate, (b) no gate with equal operands, (c) every input is read by some gate,
      (d) no input is read by 3 gates, (e) an AND gate reading an input excludes other readers (except its consumer). -/

theorem no_dead_gate (n : Nat) (C : Circ) (hC : C.Computes (thr2P (n + 1))) (hZ : C.ZF) (hI : C.InLt (n + 1))
    (hmin : ¬ Feasible (n + 1) (C.size - 1)) (k : Nat) (hk : k ∈ C.ids) :
    C.out = .gate k ∨ ∃ id ∈ C.ids, id ≠ k ∧ (C.defn id).reads (.gate k) := by
  refine Classical.byContradiction fun hcon => ?_
  have hout : C.out ≠ .gate k := fun h => hcon (Or.inl h)
  have hdead : ∀ id ∈ C.ids, id ≠ k → ¬ (C.defn id).reads (.gate k) := fun id hid hik hr => hcon (Or.inr ⟨id, hid, hik, hr⟩)
  obtain ⟨hC0, hsz⟩ := delete_dead C _ hC k hk hout hdead
  have hZ0 : (C.del k).ZF := ⟨fun id hid => hZ.1 id (List.mem_of_mem_erase hid), hZ.2⟩
  have hI0 : (C.del k).InLt (n + 1) := ⟨fun id hid m hm => hI.1 id (List.mem_of_mem_erase hid) m hm, hI.2⟩
  exact hmin ⟨C.del k, hC0, hZ0, hI0, by omega⟩

theorem no_equal_operands (n : Nat) (C : Circ) (hC : C.Computes (thr2P (n + 1))) (hZ : C.ZF) (hI : C.InLt (n + 1))
    (hmin : ¬ Feasible (n + 1) (C.size - 1)) (k : Nat) (hk : k ∈ C.ids) : (C.defn k).l ≠ (C.defn k).r := by
  intro he
  obtain ⟨hC1, hsz⟩ := replace_equal_step C _ hC k hk he
  have hZ1 : (C.replace k (C.defn k).l).ZF := replace_ZF C k _ hZ (hZ.1 k hk).1
  have hI1 := replace_InLt C (n + 1) k _ hI hk (Or.inr (Or.inl rfl))
  exact hmin ⟨_, hC1, hZ1, hI1, by omega⟩

theorem input_is_read (n : Nat) (hn : 2 ≤ n) (C : Circ) (hC : C.Computes (thr2P (n + 1))) (hZ : C.ZF)
    (m : Nat) (hm : m < n + 1) : ∃ k ∈ C.ids, (C.defn k).reads (.inp m) := by
  refine Classical.byContradiction fun hcon => ?_
  have hnone : ∀ k ∈ C.ids, ¬ (C.defn k).reads (.inp m) := fun k hk hr => hcon ⟨k, hk, hr⟩
  obtain ⟨a, haN, ham⟩ : ∃ a, a < n + 1 ∧ a ≠ m := ⟨if m = 0 then 1 else 0, by split <;> omega, by split <;> omega⟩
  let x2 : Nat → Bool := fun j => decide (j = a)
  let x1 : Nat → Bool := fun j => decide (j = a ∨ j = m)
  obtain ⟨⟨v, hv⟩, hu2⟩ := hC.2 x2
  have hS1 : C.Sat x1 v := by
    intro id hid
    rw [hv id hid]
    apply evalG_congr_x
    intro j hj
    have hjm : j ≠ m := by intro e; subst e; exact hnone id hid hj
    simp [x1, x2, hjm]
  obtain ⟨_, hu1⟩ := hC.2 x1
  have h1 := (hu1 v hS1).mpr (thr2P_pair (n + 1) a m haN hm ham)
  have h2 : evalW x2 v C.out ≠ true := fun h => not_thr2P_single (n + 1) a ((hu2 v hv).mp h)
  have e : evalW x1 v C.out = evalW x2 v C.out := by
    cases ho : C.out with
    | inp j => exact absurd ho (out_not_inp C (n + 1) (by omega) hC j)
    | zero => exact absurd ho hZ.2
    | gate k => simp [evalW]
  exact h2 (e ▸ h1)

/-- the collected normal form -/
theorem tight_structure (n k : Nat) (hn : 2 ≤ n) (hnot : ¬ Feasible n k) (C : Circ)
    (hC : C.Computes (thr2P (n + 1))) (hZ : C.ZF) (hI : C.InLt (n + 1)) (hs : C.size ≤ k + 3)
    (hmin : ¬ Feasible (n + 1) (C.size - 1)) :
    (∀ g ∈ C.ids, C.out = .gate g ∨ ∃ id ∈ C.ids, id ≠ g ∧ (C.defn id).reads (.gate g)) ∧
    (∀ g ∈ C.ids, (C.defn g).l ≠ (C.defn g).r) ∧
    (∀ m, m < n + 1 → ∃ g ∈ C.ids, (C.defn g).reads (.inp m)) ∧
    (∀ m, m < n + 1 → ∀ k1 k2 k3, k1 ∈ C.ids → k2 ∈ C.ids → k3 ∈ C.ids → k2 ≠ k1 → k3 ≠ k1 → k3 ≠ k2 →
        (C.defn k1).reads (.inp m) → (C.defn k2).reads (.inp m) → (C.defn k3).reads (.inp m) → False) ∧
    (∀ m, m < n + 1 → ∀ g h k', g ∈ C.ids → h ∈ C.ids → k' ∈ C.ids → (C.defn g).op = .and → (C.defn g).reads (.inp m) →
        (C.defn h).reads (.gate g) → (C.defn k').reads (.inp m) → k' ≠ g → k' ≠ h → False) :=
  ⟨fun g hg => no_dead_gate n C hC hZ hI hmin g hg,
   fun g hg => no_equal_operands n C hC hZ hI hmin g hg,
   fun m hm => input_is_read n hn C hC hZ m hm,
   fun m hm k1 k2 k3 h1 h2 h3 h21 h31 h32 r1 r2 r3 => fanout_le_two n k hn hnot C hC hI hs m hm k1 k2 k3 h1 h2 h3 h21 h31 h32 r1 r2 r3,
   fun m hm g h k' hg hh hk hand rg hread rk hkg hkh => and_reader_exclusion n k hn hnot C hC hI hs m hm g h k' hg hh hk hand rg hread rk hkg hkh⟩
end Thr2
