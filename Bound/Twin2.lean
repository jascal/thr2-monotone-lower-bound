import Bound.Twin1
/-! The third surgery behind `NoTwin` (minimality fact M4):  if two slots of the wire v sit on soft OR gates g1 = OR(v, u1) and
    g2 = OR(v, u2) whose chains reach opposite sides of the AND gate h, i.e. h = (v OR S) AND (v OR T), then the circuit with
    g2 deleted, g1 := AND(S, T) and h := OR(v, g1) computes the same function with one gate less. -/
namespace Thr2Bound
open Thr2

/-- substitute u1 for gate g1 and u2 for gate g2 -/
def sg (g1 g2 : Nat) (u1 u2 : W) (o : W) : W := (o.subst g1 u1).subst g2 u2

theorem sg_cases (g1 g2 : Nat) (u1 u2 : W) (hne : g1 ≠ g2) (hu : u1 ≠ .gate g2) (o : W) :
    (o = .gate g1 ∧ sg g1 g2 u1 u2 o = u1) ∨ (o = .gate g2 ∧ sg g1 g2 u1 u2 o = u2) ∨
    (o ≠ .gate g1 ∧ o ≠ .gate g2 ∧ sg g1 g2 u1 u2 o = o) := by
  cases o with
  | zero => right; right; exact ⟨by simp, by simp, rfl⟩
  | inp j => right; right; exact ⟨by simp, by simp, rfl⟩
  | gate m =>
    by_cases h1 : m = g1
    · left
      subst h1
      refine ⟨rfl, ?_⟩
      simp only [sg, W.subst, ite_true]
      cases u1 with
      | zero => rfl
      | inp j => rfl
      | gate p =>
        have : p ≠ g2 := fun e => hu (by rw [e])
        simp [this]
    · by_cases h2 : m = g2
      · right; left
        subst h2
        refine ⟨rfl, ?_⟩
        simp [sg, W.subst, h1]
      · right; right
        refine ⟨by simp [h1], by simp [h2], ?_⟩
        simp [sg, W.subst, h1, h2]

/-- the rewritten circuit -/
def twinCirc (C : Circ) (g1 g2 h : Nat) (k : Bool) (v u1 u2 : W) : Circ :=
  { ids := C.ids.erase g2
    defn := fun m =>
      if m = g1 then ⟨.and, sg g1 g2 u1 u2 (arg C h k), sg g1 g2 u1 u2 (arg C h (!k))⟩
      else if m = h then ⟨.or, v, .gate g1⟩
      else ⟨(C.defn m).op, sg g1 g2 u1 u2 (C.defn m).l, sg g1 g2 u1 u2 (C.defn m).r⟩
    out := C.out }

/-- the two soft chains -/
def Ch2 (C : Circ) (g1 g2 m : Nat) : Prop := Inn C (.gate g1) m ∨ Inn C (.gate g2) m

open Classical in
/-- the valuation of the rewritten circuit -/
noncomputable def twinVal (C : Circ) (g1 g2 h : Nat) (k : Bool) (a : Nat → Bool) (wF vl : Nat → Bool) : Nat → Bool :=
  fun m => if m = g1 then (evalW a wF (arg C h k) && evalW a wF (arg C h (!k)))
    else if Ch2 C g1 g2 m then wF m else vl m

theorem twinVal_g1 (C : Circ) (g1 g2 h : Nat) (k : Bool) (a : Nat → Bool) (wF vl : Nat → Bool) :
    twinVal C g1 g2 h k a wF vl g1 = (evalW a wF (arg C h k) && evalW a wF (arg C h (!k))) := by
  simp [twinVal]

theorem twinVal_ch (C : Circ) (g1 g2 h : Nat) (k : Bool) (a : Nat → Bool) (wF vl : Nat → Bool) {m : Nat}
    (h1 : m ≠ g1) (h2 : Ch2 C g1 g2 m) : twinVal C g1 g2 h k a wF vl m = wF m := by
  simp [twinVal, h1, h2]

theorem twinVal_out (C : Circ) (g1 g2 h : Nat) (k : Bool) (a : Nat → Bool) (wF vl : Nat → Bool) {m : Nat}
    (h1 : m ≠ g1) (h2 : ¬ Ch2 C g1 g2 m) : twinVal C g1 g2 h k a wF vl m = vl m := by
  simp [twinVal, h1, h2]

/-- last step of a chain -/
theorem feeds_last {C : Circ} {w : W} {t : Nat} {k : Bool} (h : Feeds C w t k) :
    arg C t k = w ∨ ∃ m, Inn C w m ∧ arg C t k = .gate m := by
  induction h with
  | direct _ hw => exact Or.inl hw
  | via hg hw hs _ ih =>
    right
    rcases ih with e | ⟨m, ⟨⟨kk, hf⟩, hsm⟩, e⟩
    · exact ⟨_, ⟨⟨_, Feeds.direct hg hw⟩, hs⟩, e⟩
    · exact ⟨m, ⟨⟨kk, Feeds.via hg hw hs hf⟩, hsm⟩, e⟩

end Thr2Bound
