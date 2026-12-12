import Bound.GraphFunctions
import Circuits.Upper5
import Circuits.Merge3
namespace Thr2Bound
open Thr2

/- Move one circuit to fresh gate names, keeping the input names fixed. -/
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

/-- Place the final OR between the two ranges of gate names, above both in rank. -/
private theorem join_or {A B : Circ} {P Q : (Nat → Bool) → Prop} {n : Nat}
    (hA : A.Computes P) (zA : A.ZF) (iA : A.InLt n)
    (hB : B.Computes Q) (zB : B.ZF) (iB : B.InLt n) :
    ∃ D : Circ, D.Computes (fun x => P x ∨ Q x) ∧ D.ZF ∧ D.InLt n ∧
      D.size = A.size + B.size + 1 := by
  obtain ⟨g, below⟩ := exists_rank_bound A.ids (fun i => i)
  obtain ⟨C, hC, zC, iC, sizeC, above⟩ := shift_circuit hB zB iB (g + 1)
  obtain ⟨ndA, ra, depA, outA⟩ := hA.1
  obtain ⟨ndC, rc, depC, outC⟩ := hC.1
  let D : Circ := ⟨g :: (A.ids ++ C.ids), fun i =>
    if i = g then ⟨.or, A.out, C.out⟩ else if i < g then A.defn i else C.defn i, .gate g⟩
  have mem (i) : i ∈ D.ids ↔ i = g ∨ i ∈ A.ids ∨ i ∈ C.ids := by simp [D]
  have left (i) (hi : i ∈ A.ids) : D.defn i = A.defn i := by
    simp [D, below i hi, Nat.ne_of_lt (below i hi)]
  have right (i) (hi : i ∈ C.ids) : D.defn i = C.defn i := by
    have h : g < i := above i hi
    simp [D, Nat.ne_of_gt h, Nat.not_lt_of_ge (Nat.le_of_lt h)]
  have top : D.defn g = ⟨.or, A.out, C.out⟩ := by simp [D]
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
    rw [hv g List.mem_cons_self, top, Thr2.evalG_or, Bool.or_eq_true,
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

/-- Repeatedly adding a twin ORs the inputs in each residue class.
    The first p inputs give one representative per class. -/
private theorem mod_parts {p n s : Nat} (hp : 2 ≤ p) (hn : p ≤ n) (h : Feasible p s) :
    MFeasible (fun i => i % p) n (n - p + s) := by
  apply (mfeasible_iff _ p n _ hp hn (fun _ hi => Nat.mod_eq_of_lt hi)
    (fun _ _ => Nat.mod_lt _ (by omega))).mpr
  exact ⟨Nat.le_add_right _ _, by rw [Nat.add_sub_cancel_left]; exact h⟩

private theorem parts_graph (f : Nat → Nat) (n s : Nat) :
    MFeasible f n s ↔ GFeasible (fun i j => f i ≠ f j) n s := by
  have e : mpP f n = gP (fun i j => f i ≠ f j) n :=
    funext fun x => propext (mpP_eq_gP f n x)
  unfold MFeasible GFeasible
  rw [e]

/-- The transpose sends row r, column c to index c*a + r. -/
private def transposeIdx (a b i : Nat) := i / b + a * (i % b)

private theorem transpose_spec {a b i : Nat} (ha : 0 < a) (hb : 0 < b) (hi : i < a * b) :
    transposeIdx a b i < b * a ∧ transposeIdx a b i % a = i / b ∧
    transposeIdx b a (transposeIdx a b i) = i := by
  have hr := (Nat.div_lt_iff_lt_mul hb).mpr hi
  have hd : transposeIdx a b i / a = i % b := by
    unfold transposeIdx
    rw [Nat.add_mul_div_left _ _ ha, Nat.div_eq_of_lt hr, Nat.zero_add]
  have hm : transposeIdx a b i % a = i / b := by
    unfold transposeIdx
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
  refine ⟨(Nat.div_lt_iff_lt_mul ha).mp (by rw [hd]; exact Nat.mod_lt _ hb), hm, ?_⟩
  change transposeIdx a b i / a + b * (transposeIdx a b i % a) = i
  rw [hd, hm, Nat.mod_add_div]

private theorem row_parts {a b s : Nat} (ha : 2 ≤ a) (hb : 2 ≤ b) (h : Feasible a s) :
    MFeasible (fun i => i / b) (a * b) (a * b - a + s) := by
  have h₁ {i : Nat} (hi : i < a * b) := transpose_spec (by omega) (by omega) hi
  have h₂ {i : Nat} (hi : i < a * b) := transpose_spec (a := b) (b := a) (i := i) (by omega) (by omega) (by rwa [Nat.mul_comm b a])
  have hab := Nat.mul_comm a b
  have hpart := mod_parts ha (n := a * b) (Nat.le_mul_of_pos_right _ (by omega)) h
  apply (parts_graph _ _ _).mpr
  have ht := gfeasible_perm _ _ _ (transposeIdx a b) (transposeIdx b a)
    (fun _ hi => by rw [hab]; exact (h₁ hi).1)
    (fun _ hi => (h₂ hi).1)
    (fun _ hi => (h₁ hi).2.2)
    (fun _ hi => (h₂ hi).2.2) ((parts_graph _ _ _).mp hpart)
  refine gfeasible_congr _ _ _ _ ?_ ht
  intro i j hi hj
  rw [(h₁ hi).2.1, (h₁ hj).2.1]

private theorem grid_truth (a b : Nat) :
    (fun x => mpP (fun i => i / b) (a * b) x ∨ mpP (fun i => i % b) (a * b) x) =
      thr2P (a * b) := by
  funext x
  apply propext
  constructor
  · rintro (⟨i, j, hi, hj, h, hx⟩ | ⟨i, j, hi, hj, h, hx⟩)
    · exact ⟨i, j, hi, hj, fun e => h (congrArg (· / b) e), hx⟩
    · exact ⟨i, j, hi, hj, fun e => h (congrArg (· % b) e), hx⟩
  · rintro ⟨i, j, hi, hj, h, hx⟩
    by_cases hr : i / b = j / b
    · refine Or.inr ⟨i, j, hi, hj, ?_, hx⟩
      intro hc
      change i % b = j % b at hc
      apply h
      calc
        i = i % b + b * (i / b) := (Nat.mod_add_div i b).symm
        _ = j := by rw [hr, hc, Nat.mod_add_div]
    · exact Or.inl ⟨i, j, hi, hj, hr, hx⟩

/-- composition: arrange a*b inputs in a grid (input r*b + c in row r, column c); T2(x) = T2(row ORs) OR T2(column ORs).
    Cost: a(b-1) row gates, b(a-1) column gates, one circuit for T2 on the a row signals, one for the b column signals, one final OR. -/
theorem feasible_grid (a b sa sb : Nat) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hA : Feasible a sa) (hB : Feasible b sb) :
    Feasible (a * b) (2 * a * b - a - b + sa + sb + 1) := by
  have hrow : a ≤ a * b := Nat.le_mul_of_pos_right _ (by omega)
  have hcol : b ≤ a * b := Nat.le_mul_of_pos_left _ (by omega)
  obtain ⟨A, hcA, zA, iA, sA⟩ := row_parts ha hb hA
  obtain ⟨B, hcB, zB, iB, sB⟩ := mod_parts hb hcol hB
  obtain ⟨D, hcD, zD, iD, sD⟩ := join_or hcA zA iA hcB zB iB
  rw [grid_truth] at hcD
  refine ⟨D, hcD, zD, iD, ?_⟩
  rw [sD, Nat.mul_assoc]
  omega

private theorem change_cost {n s t : Nat} (h : Feasible n s) (e : s = t) : Feasible n t := e ▸ h

theorem grid_upper (a b : Nat) (ha : 9 ≤ a) (hb : 9 ≤ b) :
    Feasible (a * b) (2 * a * b + 2 * a + 2 * b - 11) := by
  have h := feasible_grid a b _ _ (by omega) (by omega)
    (feasible_3n_minus_6 a ha) (feasible_3n_minus_6 b hb)
  have hrow : a ≤ a * b := Nat.le_mul_of_pos_right _ (by omega)
  have hcol : b ≤ a * b := Nat.le_mul_of_pos_left _ (by omega)
  rw [Nat.mul_assoc] at h ⊢
  apply change_cost h
  omega

theorem grid_upper_fourth (k : Nat) (hk : 9 ≤ k) :
    Feasible (k * k * (k * k)) (2 * (k * k) * (k * k) + 2 * (k * k) + 8 * k - 21) := by
  have hl : k ≤ k * k := Nat.le_mul_of_pos_right _ (by omega)
  have hsq : k * k ≤ k * k * (k * k) := Nat.le_mul_of_pos_right _ (by omega)
  have h := feasible_grid (k * k) (k * k) _ _ (by omega) (by omega)
    (grid_upper k k hk hk) (grid_upper k k hk hk)
  rw [Nat.mul_assoc 2 k k] at h
  rw [Nat.mul_assoc 2 (k * k) (k * k)] at h ⊢
  apply change_cost h
  omega

#print axioms feasible_grid
#print axioms grid_upper
#print axioms grid_upper_fourth
end Thr2Bound
