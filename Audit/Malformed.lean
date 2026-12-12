import Circuits.Defs
/-! Mechanical checks (12 Dec 2026) that the circuit model rejects malformed circuits.  Each theorem is kernel-checked. -/
namespace Thr2
open Thr2

/-- a gate reading itself is not WF -/
theorem selfloop_not_wf : ¬ ({ ids := [0], defn := fun _ => ⟨.or, .gate 0, .inp 0⟩, out := .gate 0 } : Circ).WF := by
  intro ⟨_, rk, h1, _⟩
  have := (h1 0 (by simp) 0 (Or.inl rfl)).2
  exact Nat.lt_irrefl _ this

/-- a two-cycle is not WF -/
theorem twocycle_not_wf : ¬ ({ ids := [0, 1], defn := fun i => if i = 0 then ⟨.or, .gate 1, .inp 0⟩ else ⟨.and, .gate 0, .inp 1⟩, out := .gate 0 } : Circ).WF := by
  intro ⟨_, rk, h1, _⟩
  have a := (h1 0 (by simp) 1 (Or.inl (by simp))).2
  have b := (h1 1 (by simp) 0 (Or.inl (by simp))).2
  omega

/-- reading an id that is not listed is not WF -/
theorem unlisted_not_wf : ¬ ({ ids := [0], defn := fun _ => ⟨.or, .gate 5, .inp 0⟩, out := .gate 0 } : Circ).WF := by
  intro ⟨_, rk, h1, _⟩
  have := (h1 0 (by simp) 5 (Or.inl rfl)).1
  simp at this

/-- a duplicated id is not WF (cannot double-count one gate) -/
theorem dup_not_wf : ¬ ({ ids := [0, 0], defn := fun _ => ⟨.or, .inp 0, .inp 1⟩, out := .gate 0 } : Circ).WF := by
  intro ⟨hnd, _⟩
  simp at hnd

/-- a zero wire is rejected by ZF -/
theorem zero_not_zf : ¬ ({ ids := [0], defn := fun _ => ⟨.or, .zero, .inp 0⟩, out := .gate 0 } : Circ).ZF := by
  intro ⟨h, _⟩
  exact (h 0 (by simp)).1 rfl

/-- an input index 3 is rejected by InLt 3 -/
theorem big_input_not_inlt : ¬ ({ ids := [0], defn := fun _ => ⟨.or, .inp 3, .inp 0⟩, out := .gate 0 } : Circ).InLt 3 := by
  intro ⟨h, _⟩
  have := h 0 (by simp) 3 (Or.inl rfl)
  omega

/-- a circuit whose output is a raw input does not compute threshold-2 on 3 inputs -/
theorem input_out_not_thr2 : ¬ ({ ids := [], defn := fun _ => ⟨.or, .inp 0, .inp 0⟩, out := .inp 0 } : Circ).Computes (thr2P 3) := by
  intro ⟨_, h⟩
  obtain ⟨⟨v, hv⟩, hu⟩ := h (fun i => decide (i = 0))
  have := (hu v hv).mp (by simp [evalW])
  obtain ⟨a, b, ha, hb, hab, h1, h2⟩ := this
  have e1 : a = 0 := by
    by_cases ha0 : a = 0
    · exact ha0
    · simp [ha0] at h1
  have e2 : b = 0 := by
    by_cases hb0 : b = 0
    · exact hb0
    · simp [hb0] at h2
  exact hab (e1.trans e2.symm)

/-- the claimed 4-gate circuit for n = 3 -/
def c3gate : Nat → Gate
  | 0 => ⟨.or, .inp 0, .inp 1⟩
  | 1 => ⟨.and, .inp 0, .inp 1⟩
  | 2 => ⟨.and, .inp 2, .gate 0⟩
  | _ => ⟨.or, .gate 1, .gate 2⟩

def c3 : Circ := { ids := [0, 1, 2, 3], defn := c3gate, out := .gate 3 }

theorem c3_wf : c3.WF := by
  refine ⟨by decide, fun i => i, ?_, ?_⟩
  · intro id hid m hm
    have hid' : id = 0 ∨ id = 1 ∨ id = 2 ∨ id = 3 := by simpa [c3] using hid
    rcases hid' with h | h | h | h <;> subst h <;> simp [c3, c3gate, Gate.reads] at hm ⊢ <;> omega
  · intro m hm
    have : m = 3 := by simp [c3] at hm; omega
    subst this; simp [c3]

theorem c3_size : c3.size = 4 := rfl
theorem c3_zf : c3.ZF := by
  refine ⟨fun id hid => ?_, by simp [c3]⟩
  have hid' : id = 0 ∨ id = 1 ∨ id = 2 ∨ id = 3 := by simpa [c3] using hid
  rcases hid' with h | h | h | h <;> subst h <;> simp [c3, c3gate]
theorem c3_inlt : c3.InLt 3 := by
  refine ⟨fun id hid m hm => ?_, fun m hm => ?_⟩
  · have hid' : id = 0 ∨ id = 1 ∨ id = 2 ∨ id = 3 := by simpa [c3] using hid
    rcases hid' with h | h | h | h <;> subst h <;> simp [c3, c3gate, Gate.reads] at hm <;> omega
  · simp [c3] at hm

/-- c3 computes threshold-2 on 3 inputs (all 8 inputs, through the unique valuation) -/
theorem c3_computes : c3.Computes (thr2P 3) := by
  refine ⟨c3_wf, fun x => ?_⟩
  let v : Nat → Bool := fun i => if i = 0 then (x 0 || x 1) else if i = 1 then (x 0 && x 1)
    else if i = 2 then (x 2 && (x 0 || x 1)) else ((x 0 && x 1) || (x 2 && (x 0 || x 1)))
  have hs : c3.Sat x v := by
    intro id hid
    have hid' : id = 0 ∨ id = 1 ∨ id = 2 ∨ id = 3 := by simpa [c3] using hid
    rcases hid' with h | h | h | h <;> subst h <;> simp [c3, c3gate, v, evalG, evalW]
  refine ⟨⟨v, hs⟩, fun v' hv' => ?_⟩
  have h0 := hv' 0 (by simp [c3]); have h1 := hv' 1 (by simp [c3])
  have h2 := hv' 2 (by simp [c3]); have h3 := hv' 3 (by simp [c3])
  simp [c3, c3gate, evalG, evalW] at h0 h1 h2 h3
  simp only [c3, evalW]
  rw [h3, h1, h2, h0]
  constructor
  · intro hh
    by_cases a0 : x 0 = true <;> by_cases a1 : x 1 = true <;> by_cases a2 : x 2 = true <;> simp [a0, a1, a2] at hh <;>
      first
      | exact ⟨0, 1, by omega, by omega, by omega, a0, a1⟩
      | exact ⟨0, 2, by omega, by omega, by omega, a0, a2⟩
      | exact ⟨1, 2, by omega, by omega, by omega, a1, a2⟩
  · rintro ⟨a, b, ha, hb, hab, h1', h2'⟩
    have ha' : a = 0 ∨ a = 1 ∨ a = 2 := by omega
    have hb' : b = 0 ∨ b = 1 ∨ b = 2 := by omega
    rcases ha' with rfl | rfl | rfl <;> rcases hb' with rfl | rfl | rfl <;>
      first | exact absurd rfl hab | simp [h1', h2']

end Thr2
