import Bound.GraphFunctions
namespace Thr2Bound
open Thr2

/- Adapted from the private helpers in Bound.Grid, with either operation at the output.
   Move one circuit to fresh gate names, keeping the input names fixed. -/
private def shiftWire (d : Nat) : W → W
  | .gate i => .gate (d + i)
  | w => w

private def shiftGate (d : Nat) (g : Gate) : Gate :=
  ⟨g.op, shiftWire d g.l, shiftWire d g.r⟩

private theorem shift_eval (d : Nat) (x v : Nat → Bool) (w : W) :
    evalW x v (shiftWire d w) = evalW x (fun i => v (d + i)) w := by
  cases w <;> rfl

private theorem shift_circuit {C : Circ} {P : (Nat → Bool) → Prop} {n : Nat}
    (hc : C.Computes P) (hz : C.ZF) (hi : C.InLt n) (d : Nat) :
    ∃ D : Circ, D.Computes P ∧ D.ZF ∧ D.InLt n ∧ D.size = C.size ∧
      ∀ i ∈ D.ids, d ≤ i := by
  obtain ⟨hnd, rk, hrk, hout⟩ := hc.1
  let D : Circ := ⟨C.ids.map (d + ·), fun i => shiftGate d (C.defn (i - d)), shiftWire d C.out⟩
  have mem (i) (h : i ∈ C.ids) : d + i ∈ D.ids := List.mem_map.mpr ⟨i, h, rfl⟩
  have defn (i) : D.defn (d + i) = shiftGate d (C.defn i) := by simp [D]
  have gate (w m) (h : shiftWire d w = .gate m) : ∃ j, w = .gate j ∧ d + j = m := by
    cases w with
    | gate j => exact ⟨j, rfl, W.gate.inj h⟩
    | _ => cases h
  have inp (w m) : shiftWire d w = .inp m ↔ w = .inp m := by
    cases w <;> simp [shiftWire]
  have nz (w) : w ≠ .zero → shiftWire d w ≠ .zero := by
    cases w <;> simp [shiftWire]
  have wf : D.WF := by
    refine ⟨?_, fun i => rk (i - d), ?_, ?_⟩
    · apply List.pairwise_map.mpr
      exact List.Pairwise.imp (fun h e => h (Nat.add_left_cancel e)) hnd
    · intro k hk m hm
      obtain ⟨i, hi', rfl⟩ := List.mem_map.mp hk
      rw [defn] at hm
      have read : ∃ j, (C.defn i).reads (.gate j) ∧ d + j = m := by
        rcases hm with hl | hr
        · obtain ⟨j, hj, e⟩ := gate _ _ hl
          exact ⟨j, Or.inl hj, e⟩
        · obtain ⟨j, hj, e⟩ := gate _ _ hr
          exact ⟨j, Or.inr hj, e⟩
      obtain ⟨j, hj, rfl⟩ := read
      obtain ⟨hm', hlt⟩ := hrk i hi' j hj
      exact ⟨mem j hm', by simpa using hlt⟩
    · intro m hm
      obtain ⟨j, hj, rfl⟩ := gate _ _ hm
      exact mem j (hout j hj)
  refine ⟨D, ⟨wf, ?_⟩, ⟨?_, nz _ hz.2⟩, ⟨?_, fun m h => hi.2 m ((inp _ _).mp h)⟩,
    List.length_map _, ?_⟩
  · intro x
    refine ⟨exists_sat D wf x, ?_⟩
    intro v hv
    have sat : C.Sat x (fun i => v (d + i)) := by
      intro i hi'
      have h := hv _ (mem i hi')
      rw [defn] at h
      simpa only [evalG, shiftGate, shift_eval] using h
    rw [show D.out = shiftWire d C.out from rfl, shift_eval]
    exact (hc.2 x).2 _ sat
  · intro k hk
    obtain ⟨i, hi', rfl⟩ := List.mem_map.mp hk
    rw [defn]
    exact ⟨nz _ (hz.1 i hi').1, nz _ (hz.1 i hi').2⟩
  · intro k hk m hm
    obtain ⟨i, hi', rfl⟩ := List.mem_map.mp hk
    rw [defn] at hm
    exact hi.1 i hi' m (by simpa only [Gate.reads, shiftGate, inp] using hm)
  · intro k hk
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hk
    exact Nat.le_add_right d i

/-- Place the final gate between the two ranges of gate names, above both in rank. -/
private theorem joinCircuits (op : Op) {A B : Circ} {P Q : (Nat → Bool) → Prop} {n : Nat}
    (hA : A.Computes P) (zA : A.ZF) (iA : A.InLt n)
    (hB : B.Computes Q) (zB : B.ZF) (iB : B.InLt n) :
    ∃ D : Circ, D.Computes (fun x => match op with
      | .and => P x ∧ Q x
      | .or => P x ∨ Q x) ∧ D.ZF ∧ D.InLt n ∧
      D.size = A.size + B.size + 1 := by
  obtain ⟨g, below⟩ := exists_rank_bound A.ids (fun i => i)
  obtain ⟨C, hC, zC, iC, sizeC, above⟩ := shift_circuit hB zB iB (g + 1)
  obtain ⟨ndA, ra, depA, outA⟩ := hA.1
  obtain ⟨ndC, rc, depC, outC⟩ := hC.1
  let D : Circ := ⟨g :: (A.ids ++ C.ids), fun i =>
    if i = g then ⟨op, A.out, C.out⟩ else if i < g then A.defn i else C.defn i, .gate g⟩
  have mem (i) : i ∈ D.ids ↔ i = g ∨ i ∈ A.ids ∨ i ∈ C.ids := by simp [D]
  have left (i) (hi : i ∈ A.ids) : D.defn i = A.defn i := by
    simp [D, below i hi, Nat.ne_of_lt (below i hi)]
  have right (i) (hi : i ∈ C.ids) : D.defn i = C.defn i := by
    have h : g < i := above i hi
    simp [D, Nat.ne_of_gt h, Nat.not_lt_of_ge (Nat.le_of_lt h)]
  have top : D.defn g = ⟨op, A.out, C.out⟩ := by simp [D]
  have nd : (A.ids ++ C.ids).Nodup := by
    refine List.nodup_append.mpr ⟨ndA, ndC, ?_⟩
    intro i hi j hj
    exact Nat.ne_of_lt (Nat.lt_trans (below i hi) (above j hj))
  have fresh : g ∉ A.ids ++ C.ids := by
    intro h
    rcases List.mem_append.mp h with h | h
    · exact Nat.lt_irrefl g (below g h)
    · exact Nat.lt_irrefl g (above g h)
  obtain ⟨a, ha⟩ := exists_rank_bound A.ids ra
  obtain ⟨c, hc⟩ := exists_rank_bound C.ids rc
  let rank := fun i => if i = g then a + c else if i < g then ra i else rc i
  have rA (i) (hi : i ∈ A.ids) : rank i = ra i := by
    simp [rank, below i hi, Nat.ne_of_lt (below i hi)]
  have rC (i) (hi : i ∈ C.ids) : rank i = rc i := by
    have h : g < i := above i hi
    simp [rank, Nat.ne_of_gt h, Nat.not_lt_of_ge (Nat.le_of_lt h)]
  have wf : D.WF := by
    refine ⟨List.nodup_cons.mpr ⟨fresh, nd⟩, rank, ?_, ?_⟩
    · intro i hi m hm
      rcases (mem i).mp hi with rfl | hi | hi
      · rw [top] at hm
        have rg : rank i = a + c := by simp [rank]
        rcases hm with h | h
        · have h' := outA m h
          exact ⟨(mem m).mpr (.inr (.inl h')), by rw [rA m h', rg]; have := ha m h'; omega⟩
        · have h' := outC m h
          exact ⟨(mem m).mpr (.inr (.inr h')), by rw [rC m h', rg]; have := hc m h'; omega⟩
      · rw [left i hi] at hm
        obtain ⟨hm', hlt⟩ := depA i hi m hm
        exact ⟨(mem m).mpr (.inr (.inl hm')), by rwa [rA m hm', rA i hi]⟩
      · rw [right i hi] at hm
        obtain ⟨hm', hlt⟩ := depC i hi m hm
        exact ⟨(mem m).mpr (.inr (.inr hm')), by rwa [rC m hm', rC i hi]⟩
    · intro m hm
      cases hm
      exact List.mem_cons_self
  refine ⟨D, ⟨wf, ?_⟩, ⟨?_, by simp [D]⟩, ⟨?_, by simp [D]⟩, ?_⟩
  · intro x
    refine ⟨exists_sat D wf x, ?_⟩
    intro v hv
    have satA : A.Sat x v := by
      intro i hi
      rw [← left i hi]
      exact hv i ((mem i).mpr (.inr (.inl hi)))
    have satC : C.Sat x v := by
      intro i hi
      rw [← right i hi]
      exact hv i ((mem i).mpr (.inr (.inr hi)))
    change v g = true ↔ _
    rw [hv g List.mem_cons_self, top]
    cases op <;> simp only [evalG, Bool.or_eq_true, Bool.and_eq_true,
      (hA.2 x).2 v satA, (hC.2 x).2 v satC]
  · intro i hi
    rcases (mem i).mp hi with rfl | hi | hi
    · rw [top]; exact ⟨zA.2, zC.2⟩
    · rw [left i hi]; exact zA.1 i hi
    · rw [right i hi]; exact zC.1 i hi
  · intro i hi m hm
    rcases (mem i).mp hi with rfl | hi | hi
    · rw [top] at hm
      exact hm.elim (iA.2 m) (iC.2 m)
    · rw [left i hi] at hm
      exact iA.1 i hi m hm
    · rw [right i hi] at hm
      exact iC.1 i hi m hm
  · rw [← sizeC]
    simp [D, Circ.size]

/-- OR of two graph functions on the same vertex set: the two circuits side by side plus one OR gate -/
theorem gfeasible_or (adj1 adj2 : Nat → Nat → Prop) (N s t : Nat)
    (h1 : GFeasible adj1 N s) (h2 : GFeasible adj2 N t) :
    GFeasible (fun a b => adj1 a b ∨ adj2 a b) N (s + t + 1) := by
  obtain ⟨A, hA, zA, iA, sA⟩ := h1
  obtain ⟨B, hB, zB, iB, sB⟩ := h2
  obtain ⟨D, hD, zD, iD, sD⟩ := joinCircuits .or hA zA iA hB zB iB
  have he : (fun x => gP adj1 N x ∨ gP adj2 N x) = gP (fun a b => adj1 a b ∨ adj2 a b) N := by
    funext x
    apply propext
    constructor
    · rintro (⟨a, b, ha, hb, hab, e, hx⟩ | ⟨a, b, ha, hb, hab, e, hx⟩)
      · exact ⟨a, b, ha, hb, hab, Or.inl e, hx⟩
      · exact ⟨a, b, ha, hb, hab, Or.inr e, hx⟩
    · rintro ⟨a, b, ha, hb, hab, e | e, hx⟩
      · exact Or.inl ⟨a, b, ha, hb, hab, e, hx⟩
      · exact Or.inr ⟨a, b, ha, hb, hab, e, hx⟩
  refine ⟨D, ?_, zD, iD, by omega⟩
  rw [← he]
  exact hD

/-- A single input needs no gates. -/
private theorem inputCircuit {N i : Nat} (hi : i < N) :
    ∃ D : Circ, D.Computes (fun x => x i = true) ∧ D.ZF ∧ D.InLt N ∧ D.size = 0 := by
  let D : Circ := ⟨[], fun _ => ⟨.or, .inp i, .inp i⟩, .inp i⟩
  have wf : D.WF := ⟨by simp [D], fun _ => 0, by simp [D], by simp [D]⟩
  refine ⟨D, ⟨wf, fun x => ⟨exists_sat _ wf x, fun _ _ => Iff.rfl⟩⟩,
    by simp [D, Circ.ZF], by simp [D, Circ.InLt, hi], rfl⟩

/-- The tail supplies the left operand of each new OR. -/
private theorem inputChain {N : Nat} (L : List Nat) (hne : L ≠ []) (hb : ∀ i ∈ L, i < N) :
    ∃ D : Circ, D.Computes (fun x => ∃ i ∈ L, x i = true) ∧ D.ZF ∧ D.InLt N ∧
      D.size + 1 = L.length := by
  induction L with
  | nil => exact absurd rfl hne
  | cons i t ih =>
    obtain ⟨B, hB, zB, iB, sB⟩ := inputCircuit (hb i List.mem_cons_self)
    by_cases ht : t = []
    · subst t
      exact ⟨B, by simpa using hB, zB, iB, by simp [sB]⟩
    obtain ⟨A, hA, zA, iA, sA⟩ := ih ht (fun j hj => hb j (List.mem_cons_of_mem _ hj))
    obtain ⟨D, hD, zD, iD, sD⟩ := joinCircuits .or hA zA iA hB zB iB
    refine ⟨D, ?_, zD, iD, by rw [List.length_cons]; omega⟩
    simpa [List.mem_cons, or_and_right, exists_or, or_comm] using hD

/-- one biclique (A, B): (OR over A) AND (OR over B), |A| + |B| - 1 gates -/
theorem gfeasible_biclique (N : Nat) (A B : List Nat) (hA : A ≠ []) (hB : B ≠ [])
    (hAn : A.Nodup) (hBn : B.Nodup) (hAN : ∀ a ∈ A, a < N) (hBN : ∀ b ∈ B, b < N)
    (hdisj : ∀ a ∈ A, a ∉ B) :
    GFeasible (fun a b => (a ∈ A ∧ b ∈ B) ∨ (a ∈ B ∧ b ∈ A)) N (A.length + B.length - 1) := by
  -- The chains count occurrences, so repeated inputs within either side would also work.
  have _ := And.intro hAn hBn
  obtain ⟨C, hC, zC, iC, sC⟩ := inputChain A hA hAN
  obtain ⟨D, hD, zD, iD, sD⟩ := inputChain B hB hBN
  obtain ⟨E, hE, zE, iE, sE⟩ := joinCircuits .and hC zC iC hD zD iD
  have he : (fun x : Nat → Bool => (∃ a ∈ A, x a = true) ∧ (∃ b ∈ B, x b = true)) =
      gP (fun a b => (a ∈ A ∧ b ∈ B) ∨ (a ∈ B ∧ b ∈ A)) N := by
    funext x
    apply propext
    constructor
    · rintro ⟨⟨a, ha, hxa⟩, ⟨b, hb, hxb⟩⟩
      exact ⟨a, b, hAN a ha, hBN b hb, fun e => hdisj b (e ▸ ha) hb, Or.inl ⟨ha, hb⟩, hxa, hxb⟩
    · rintro ⟨a, b, _, _, _, (⟨ha, hb⟩ | ⟨ha, hb⟩), hxa, hxb⟩
      · exact ⟨⟨a, ha, hxa⟩, ⟨b, hb, hxb⟩⟩
      · exact ⟨⟨b, hb, hxb⟩, ⟨a, ha, hxa⟩⟩
  refine ⟨E, ?_, zE, iE, by omega⟩
  rw [← he]
  exact hE

/-- biclique cover: the sum of |A_i| + |B_i| over the cover, minus one -/
theorem gfeasible_biclique_cover (N : Nat) (L : List (List Nat × List Nat)) (hL : L ≠ [])
    (hv : ∀ p ∈ L, p.1 ≠ [] ∧ p.2 ≠ [] ∧ p.1.Nodup ∧ p.2.Nodup ∧ (∀ a ∈ p.1, a < N ∧ a ∉ p.2) ∧
      (∀ b ∈ p.2, b < N)) :
    GFeasible (fun a b => ∃ p ∈ L, (a ∈ p.1 ∧ b ∈ p.2) ∨ (a ∈ p.2 ∧ b ∈ p.1)) N
      ((L.map (fun p => p.1.length + p.2.length)).sum - 1) := by
  induction L with
  | nil => exact absurd rfl hL
  | cons p t ih =>
    obtain ⟨ha, hb, na, nb, ba, bb⟩ := hv p List.mem_cons_self
    have head := gfeasible_biclique N p.1 p.2 ha hb na nb
      (fun a h => (ba a h).1) bb (fun a h => (ba a h).2)
    cases t with
    | nil => simpa using head
    | cons q u =>
      have tail := ih (by simp) (fun r hr => hv r (List.mem_cons_of_mem _ hr))
      have both := gfeasible_or _ _ _ _ _ head tail
      have hp := List.length_pos_iff.mpr ha
      have hq := List.length_pos_iff.mpr (hv q (by simp)).1
      have cost : (p.1.length + p.2.length - 1) +
          (((q :: u).map (fun r => r.1.length + r.2.length)).sum - 1) + 1 =
          ((p :: q :: u).map (fun r => r.1.length + r.2.length)).sum - 1 := by
        simp only [List.map_cons, List.sum_cons]
        omega
      rw [cost] at both
      refine gfeasible_congr _ _ _ _ ?_ both
      intro a b _ _
      simp [List.mem_cons, or_and_right, exists_or]

#print axioms gfeasible_or
#print axioms gfeasible_biclique
#print axioms gfeasible_biclique_cover

end Thr2Bound
