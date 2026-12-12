import Bound.Sums
import Bound.Fan1
/-! Double counting of operand slots, with weights, and the fan-out identity (1) of the report:
    size + 1 = sum over inputs of fan-out + sum over gates of (fan-out - 1)   (truncated subtraction; the output has fan-out 0,
    every other gate fan-out >= 1). -/
namespace Thr2Bound
open Thr2

/-- weight of a wire: `cg m` for gate m, `ci j` for input j, 0 for the constant -/
def Fw (cg ci : Nat → Nat) : W → Nat
  | .gate m => cg m
  | .inp j => ci j
  | .zero => 0

theorem slotc_ind (g : Gate) (w : W) : slotc g w = ind (g.l = w) + ind (g.r = w) := by
  unfold slotc
  by_cases h1 : g.l = w <;> by_cases h2 : g.r = w <;> simp [h1, h2, ind]

theorem Fw_expand (l : List Nat) (hnd : l.Nodup) (n : Nat) (cg ci : Nat → Nat) (o : W)
    (hg : ∀ m, o = .gate m → m ∈ l) (hi : ∀ j, o = .inp j → j < n ∨ ci j = 0) :
    Fw cg ci o = lsum l (fun m => cg m * ind (o = .gate m)) + lsum (List.range n) (fun j => ci j * ind (o = .inp j)) := by
  cases o with
  | zero =>
    have h1 : lsum l (fun m => cg m * ind (W.zero = .gate m)) = 0 := by
      rw [← lsum_zero l]; apply lsum_congr; intro a _; rw [ind_neg (by intro e; cases e)]; rfl
    have h2 : lsum (List.range n) (fun j => ci j * ind (W.zero = .inp j)) = 0 := by
      rw [← lsum_zero (List.range n)]; apply lsum_congr; intro a _; rw [ind_neg (by intro e; cases e)]; rfl
    rw [h1, h2]; rfl
  | gate m =>
    have h1 : lsum l (fun a => cg a * ind (W.gate m = .gate a)) = cg m := by
      rw [← lsum_pick l hnd m (hg m rfl) cg]
      apply lsum_congr; intro a _
      by_cases e : a = m
      · rw [e, ind_pos rfl, ind_pos rfl, Nat.mul_comm]
      · rw [ind_neg e, ind_neg (by intro e'; cases e'; exact e rfl)]; simp
    have h2 : lsum (List.range n) (fun j => ci j * ind (W.gate m = .inp j)) = 0 := by
      rw [← lsum_zero (List.range n)]; apply lsum_congr; intro a _; rw [ind_neg (by intro e; cases e)]; rfl
    rw [h1, h2]; rfl
  | inp j =>
    have h1 : lsum l (fun a => cg a * ind (W.inp j = .gate a)) = 0 := by
      rw [← lsum_zero l]; apply lsum_congr; intro a _; rw [ind_neg (by intro e; cases e)]; rfl
    have h2 : lsum (List.range n) (fun a => ci a * ind (W.inp j = .inp a)) = ci j := by
      rcases hi j rfl with hj | hj
      · rw [← lsum_pick (List.range n) List.nodup_range j (List.mem_range.mpr hj) ci]
        apply lsum_congr; intro a _
        by_cases e : a = j
        · rw [e, ind_pos rfl, ind_pos rfl, Nat.mul_comm]
        · rw [ind_neg e, ind_neg (by intro e'; cases e'; exact e rfl)]; simp
      · rw [hj, ← lsum_zero (List.range n)]; apply lsum_congr; intro a _
        by_cases e : a = j
        · rw [e, hj]; simp
        · rw [ind_neg (by intro e'; cases e'; exact e rfl)]; rfl
    rw [h1, h2, Nat.zero_add]; rfl

/-- weighted double counting of operand slots -/
theorem slot_double_count (C : Circ) (n : Nat) (hnd : C.ids.Nodup)
    (hg : ∀ g ∈ C.ids, ∀ m, (C.defn g).reads (.gate m) → m ∈ C.ids)
    (cg ci : Nat → Nat) (hi : ∀ g ∈ C.ids, ∀ j, (C.defn g).reads (.inp j) → j < n ∨ ci j = 0) :
    lsum C.ids (fun g => Fw cg ci (C.defn g).l + Fw cg ci (C.defn g).r)
      = lsum C.ids (fun m => cg m * fan C (.gate m)) + lsum (List.range n) (fun j => ci j * fan C (.inp j)) := by
  have step : ∀ g ∈ C.ids, Fw cg ci (C.defn g).l + Fw cg ci (C.defn g).r
      = lsum C.ids (fun m => cg m * slotc (C.defn g) (.gate m)) +
        lsum (List.range n) (fun j => ci j * slotc (C.defn g) (.inp j)) := by
    intro g hgm
    rw [Fw_expand C.ids hnd n cg ci (C.defn g).l (fun m e => hg g hgm m (Or.inl e)) (fun j e => hi g hgm j (Or.inl e)),
      Fw_expand C.ids hnd n cg ci (C.defn g).r (fun m e => hg g hgm m (Or.inr e)) (fun j e => hi g hgm j (Or.inr e))]
    have e1 : lsum C.ids (fun m => cg m * slotc (C.defn g) (.gate m))
        = lsum C.ids (fun m => cg m * ind ((C.defn g).l = .gate m)) + lsum C.ids (fun m => cg m * ind ((C.defn g).r = .gate m)) := by
      rw [← lsum_add]; apply lsum_congr; intro a _; rw [slotc_ind, Nat.mul_add]
    have e2 : lsum (List.range n) (fun j => ci j * slotc (C.defn g) (.inp j))
        = lsum (List.range n) (fun j => ci j * ind ((C.defn g).l = .inp j)) +
          lsum (List.range n) (fun j => ci j * ind ((C.defn g).r = .inp j)) := by
      rw [← lsum_add]; apply lsum_congr; intro a _; rw [slotc_ind, Nat.mul_add]
    rw [e1, e2]; omega
  rw [lsum_congr C.ids _ _ step, lsum_add, lsum_swap, lsum_swap C.ids (List.range n)]
  have e1 : lsum C.ids (fun b => lsum C.ids (fun a => cg b * slotc (C.defn a) (.gate b)))
      = lsum C.ids (fun m => cg m * fan C (.gate m)) := by
    apply lsum_congr; intro a _; rw [lsum_mul]; rfl
  have e2 : lsum (List.range n) (fun b => lsum C.ids (fun a => ci b * slotc (C.defn a) (.inp b)))
      = lsum (List.range n) (fun j => ci j * fan C (.inp j)) := by
    apply lsum_congr; intro a _; rw [lsum_mul]; rfl
  rw [e1, e2]

/-- every gate reaches the output (from minimality fact M1) -/
theorem Ctx.reaches_out {n : Nat} {C : Circ} (X : Ctx n C) {o : Nat} (ho : C.out = .gate o) :
    ∀ g ∈ C.ids, Reaches C g o := by
  obtain ⟨hnd, rk, hrk, hout⟩ := X.wf
  obtain ⟨N0, hN0⟩ := exists_rank_bound C.ids rk
  have key : ∀ N, ∀ g ∈ C.ids, N0 - rk g ≤ N → Reaches C g o := by
    intro N
    induction N with
    | zero => intro g hg h; have := hN0 g hg; omega
    | succ N ih =>
      intro g hg h
      rcases X.m1 g hg with e | ⟨id, hid, hr⟩
      · rw [ho] at e; cases e; exact Reaches.refl _
      · have h1 := (hrk id hid g hr).2
        have h2 := hN0 id hid
        exact reaches_trans (Reaches.step hid hr (Reaches.refl _)) (ih id hid (by omega))
  intro g hg
  exact key (N0 - rk g) g hg (Nat.le_refl _)

/-- the output gate has fan-out 0 -/
theorem Ctx.out_fan_zero {n : Nat} {C : Circ} (X : Ctx n C) {o : Nat} (ho : C.out = .gate o) : fan C (.gate o) = 0 := by
  refine Classical.byContradiction fun h => ?_
  obtain ⟨g, hg, k, hk⟩ := fan_pos_slot (w := .gate o) (C := C) (by omega)
  exact no_cycle X.wf hg (reads_of_arg hk) (X.reaches_out ho g hg)

/-- every gate other than the output has fan-out at least 1 -/
theorem Ctx.fan_pos {n : Nat} {C : Circ} (X : Ctx n C) {g : Nat} (hg : g ∈ C.ids) (hne : C.out ≠ .gate g) :
    1 ≤ fan C (.gate g) := by
  rcases X.m1 g hg with e | ⟨id, hid, hr⟩
  · exact absurd e hne
  · obtain ⟨k, hk⟩ := arg_of_reads hr
    exact fan_ge_one hid hk

/-- a gate that is not soft, not the output, has fan-out at least 2 if it is an OR gate (it is a branch gate) -/
theorem Ctx.branch_of_not_soft {n : Nat} {C : Circ} (X : Ctx n C) {g : Nat} (hg : g ∈ C.ids) (hne : C.out ≠ .gate g)
    (hor : (C.defn g).op = .or) (hs : ¬ Soft C g) : 2 ≤ fan C (.gate g) := by
  have h1 := X.fan_pos hg hne
  refine Classical.byContradiction fun h => ?_
  exact hs ⟨hor, by omega, hne⟩

/-- Identity (1): size + 1 = (sum of the fan-outs of the inputs) + (sum over gates of fan-out - 1). -/
theorem fanout_identity {n : Nat} {C : Circ} (X : Ctx n C) (hZ : C.ZF) (hI : C.InLt n) :
    C.size + 1 = lsum (List.range n) (fun j => fan C (.inp j)) + lsum C.ids (fun g => fan C (.gate g) - 1) := by
  obtain ⟨o, ho, hoi⟩ := X.out_gate
  obtain ⟨hnd, rk, hrk, hout⟩ := X.wf
  have h1 := slot_double_count C n hnd (fun g hg m hr => (hrk g hg m hr).1) (fun _ => 1) (fun _ => 1)
    (fun g hg j hr => Or.inl (hI.1 g hg j hr))
  have hw : ∀ w : W, w ≠ .zero → Fw (fun _ => 1) (fun _ => 1) w = 1 := by
    intro w hw; cases w with
    | zero => exact absurd rfl hw
    | inp j => rfl
    | gate m => rfl
  have h2 : lsum C.ids (fun g => Fw (fun _ => 1) (fun _ => 1) (C.defn g).l + Fw (fun _ => 1) (fun _ => 1) (C.defn g).r)
      = 2 * C.size := by
    have : lsum C.ids (fun g => Fw (fun _ => 1) (fun _ => 1) (C.defn g).l + Fw (fun _ => 1) (fun _ => 1) (C.defn g).r)
        = lsum C.ids (fun _ => 2) := by
      apply lsum_congr; intro g hg
      rw [hw _ (hZ.1 g hg).1, hw _ (hZ.1 g hg).2]
    rw [this]
    have h3 := lsum_mul C.ids 2 (fun _ => 1)
    rw [lsum_one] at h3
    simp only [Nat.mul_one] at h3
    rw [h3]; rfl
  rw [h2] at h1
  have h4 : lsum C.ids (fun m => 1 * fan C (.gate m)) + 1 = lsum C.ids (fun g => fan C (.gate g) - 1) + C.size := by
    have e : ∀ m ∈ C.ids, 1 * fan C (.gate m) + ind (m = o) = (fan C (.gate m) - 1) + 1 := by
      intro m hm
      by_cases hmo : m = o
      · rw [hmo, X.out_fan_zero ho, ind_pos rfl]
      · have := X.fan_pos hm (by rw [ho]; intro e; cases e; exact hmo rfl)
        rw [ind_neg hmo]; omega
    have s1 := lsum_congr C.ids _ _ e
    rw [lsum_add, lsum_add, lsum_ind_eq_mem C.ids hnd o hoi, lsum_one] at s1
    exact s1
  have h5 : lsum (List.range n) (fun j => 1 * fan C (.inp j)) = lsum (List.range n) (fun j => fan C (.inp j)) := by
    apply lsum_congr; intro a _; simp
  rw [h5] at h1
  omega

end Thr2Bound
