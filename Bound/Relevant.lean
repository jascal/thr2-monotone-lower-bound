import Bound.GraphFunctions
import Bound.CoverUpper
namespace Thr2Bound
open Thr2

/-- A neighbour distinguishes the singleton from the pair, in either edge orientation. -/
private theorem relevant_input_read {C : Circ} {adj : Nat → Nat → Prop} {N i : Nat}
    (hC : C.Computes (gP adj N)) (hi : i < N)
    (hrel : ∃ c, c < N ∧ c ≠ i ∧ (adj i c ∨ adj c i)) :
    ∃ k ∈ C.ids, (C.defn k).reads (.inp i) := by
  obtain ⟨c, hc, hci, he⟩ := hrel
  have single : ∀ j, ¬ gP adj N (e1 j) := by
    rintro j ⟨a, b, ha, hb, hab, _, hxa, hxb⟩
    exact not_thr2P_single N j ⟨a, b, ha, hb, hab, hxa, hxb⟩
  have pair : gP adj N (e2 c i) := by
    rcases he with he | he
    · exact ⟨i, c, hi, hc, Ne.symm hci, he, by simp [e2], by simp [e2]⟩
    · exact ⟨c, i, hc, hi, hci, he, by simp [e2], by simp [e2]⟩
  refine Classical.byContradiction fun h => ?_
  obtain ⟨⟨v, hv⟩, hu⟩ := hC.2 (e1 c)
  have hv' : C.Sat (e2 c i) v := by
    intro k hk
    rw [hv k hk]
    apply evalG_congr_x
    intro j hj
    have hji : j ≠ i := fun e => h ⟨k, hk, e ▸ hj⟩
    simp [e1, e2, hji]
  have hout : evalW (e1 c) v C.out = evalW (e2 c i) v C.out := by
    cases e : C.out with
    | inp j =>
      obtain ⟨⟨u, hu⟩, hu'⟩ := hC.2 (e1 j)
      exact absurd ((hu' u hu).mp (by simp [e, evalW, e1])) (single j)
    | gate k => rfl
    | zero => rfl
  exact single c ((hu v hv).mp (hout.trans (((hC.2 _).2 v hv').mpr pair)))

/-- With no unused gates, the N inputs and all gate wires occur among the
    two operand slots per gate and the single output slot. Sharing is allowed. -/
private theorem count_read_wires {C : Circ} {N : Nat} (hnd : C.ids.Nodup)
    (hin : ∀ i, i < N → ∃ k ∈ C.ids, (C.defn k).reads (.inp i))
    (hg : ∀ k ∈ C.ids, C.out = .gate k ∨ ∃ j ∈ C.ids, (C.defn j).reads (.gate k)) :
    N ≤ C.size + 1 := by
  let wires := (List.range N).map W.inp ++ C.ids.map W.gate
  let slots := C.out :: (C.ids.map (fun k => (C.defn k).l) ++ C.ids.map (fun k => (C.defn k).r))
  have nd : wires.Nodup := by
    refine List.nodup_append.mpr ⟨?_, ?_, ?_⟩
    · simpa [List.Nodup, List.pairwise_map] using (List.nodup_range (n := N))
    · simpa [List.Nodup, List.pairwise_map] using hnd
    · simp
  have read : ∀ w, (∃ k ∈ C.ids, (C.defn k).reads w) → w ∈ slots := by
    rintro w ⟨k, hk, hl | hr⟩
    · exact List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨k, hk, hl⟩)))
    · exact List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨k, hk, hr⟩)))
  have sub : wires ⊆ slots := by
    intro w hw
    rcases List.mem_append.mp hw with h | h
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
      exact read _ (hin i (List.mem_range.mp hi))
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp h
      rcases hg k hk with h | h
      · exact List.mem_cons.mpr (Or.inl h.symm)
      · exact read _ h
  have bound := nd.length_le_of_subset sub
  simp only [wires, slots, List.length_append, List.length_map, List.length_range,
    List.length_cons] at bound
  unfold Circ.size
  omega

/-- every vertex has a neighbour (no isolated vertex): at least N - 1 gates (a circuit reading N inputs) -/
theorem gfeasible_relevant_lower (adj : Nat → Nat → Prop) (N s : Nat)
    (hrel : ∀ v, v < N → ∃ c, c < N ∧ c ≠ v ∧ (adj v c ∨ adj c v)) (h : GFeasible adj N s) :
    N ≤ s + 1 := by
  obtain ⟨C, hC, hZ, hI, hs⟩ := h
  clear hZ hI
  induction s using Nat.strongRecOn generalizing C with
  | _ s ih =>
    by_cases hg : ∀ k ∈ C.ids, C.out = .gate k ∨ ∃ j ∈ C.ids, (C.defn j).reads (.gate k)
    · have hin := fun i hi => relevant_input_read hC hi (hrel i hi)
      exact Nat.le_trans (count_read_wires hC.1.1 hin hg) (Nat.succ_le_succ hs)
    -- An unused gate can be deleted without changing the computed predicate.
    obtain ⟨k, hk⟩ := Classical.not_forall.mp hg
    obtain ⟨hmem, hdead⟩ := Classical.not_imp.mp hk
    obtain ⟨hD, hsize⟩ := delete_dead C _ hC k hmem (fun e => hdead (Or.inl e))
      (fun j hj _ hr => hdead (Or.inr ⟨j, hj, hr⟩))
    have hlt : (C.del k).size < s := by omega
    have := ih _ hlt (C.del k) hD (Nat.le_refl _)
    omega

private theorem gfeasible_size_mono {adj : Nat → Nat → Prop} {N k s : Nat}
    (h : GFeasible adj N k) (hle : k ≤ s) : GFeasible adj N s := by
  obtain ⟨C, hC, hZ, hI, hs⟩ := h
  exact ⟨C, hC, hZ, hI, Nat.le_trans hs hle⟩

private theorem complete_bipartite_upper (a b s : Nat) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hs : a + b ≤ s + 1) :
    GFeasible (fun i j => (i < a ∧ a ≤ j ∧ j < a + b) ∨ (j < a ∧ a ≤ i ∧ i < a + b)) (a + b) s := by
  have h := gfeasible_biclique (a + b) (List.range a) (List.range' a b)
    (List.length_pos_iff.mp (by rw [List.length_range]; exact ha))
    (List.length_pos_iff.mp (by rw [List.length_range']; exact hb))
    List.nodup_range (List.nodup_range' 1)
    (fun _ h => Nat.lt_of_lt_of_le (List.mem_range.mp h) (Nat.le_add_right _ _))
    (fun _ h => (List.mem_range'_1.mp h).2)
    (fun _ h h' => Nat.not_le_of_lt (List.mem_range.mp h) (List.mem_range'_1.mp h').1)
  refine gfeasible_size_mono (gfeasible_congr _ _ _ _ ?_ h) ?_
  · intro i j _ _
    simp only [List.mem_range, List.mem_range'_1]
    exact or_congr Iff.rfl and_comm
  · simp only [List.length_range, List.length_range']
    omega

/-- the complete bipartite graph on parts {0..a-1} and {a..a+b-1} costs exactly a + b - 1 gates -/
theorem gfeasible_complete_bipartite (a b s : Nat) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    GFeasible (fun i j => (i < a ∧ a ≤ j ∧ j < a + b) ∨ (j < a ∧ a ≤ i ∧ i < a + b)) (a + b) s
      ↔ a + b ≤ s + 1 := by
  constructor
  · intro h
    refine gfeasible_relevant_lower _ _ _ ?_ h
    intro v hv
    by_cases hleft : v < a
    · exact ⟨a, by omega, by omega, Or.inl (Or.inl ⟨hleft, Nat.le_refl _, by omega⟩)⟩
    · exact ⟨0, by omega, by omega, Or.inl (Or.inr ⟨ha, by omega, hv⟩)⟩
  · exact complete_bipartite_upper a b s ha hb

#print axioms gfeasible_relevant_lower
#print axioms gfeasible_complete_bipartite

end Thr2Bound
