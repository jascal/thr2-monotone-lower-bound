/-! Lemma 9 of the claimed bound, stand-alone: a counting lemma on formulas (trees of AND/OR over leaf slots).
    Leaves carry a forced value; some AND nodes are designated ("private AND gates"); in a good formula every designated node
    has a child whose forced value is 1.  Then (number of designated nodes) <= (number of leaves with forced value 1), and
    strictly less if the whole formula has forced value 1. -/
namespace Thr2Bound

inductive Fm
  | leaf (l : Nat)
  | and (designated : Bool) (a b : Fm)
  | or (a b : Fm)

/-- forced value of a formula, given the forced values `lv` of its leaf slots -/
def Fm.val (lv : Nat → Bool) : Fm → Bool
  | .leaf l => lv l
  | .and _ a b => a.val lv && b.val lv
  | .or a b => a.val lv || b.val lv

/-- number of leaf slots with forced value 1 -/
def Fm.beta (lv : Nat → Bool) : Fm → Nat
  | .leaf l => if lv l then 1 else 0
  | .and _ a b => a.beta lv + b.beta lv
  | .or a b => a.beta lv + b.beta lv

/-- number of designated AND nodes -/
def Fm.eta : Fm → Nat
  | .leaf _ => 0
  | .and d a b => (if d then 1 else 0) + a.eta + b.eta
  | .or a b => a.eta + b.eta

/-- every designated node has a child with forced value 1 -/
def Fm.Good (lv : Nat → Bool) : Fm → Prop
  | .leaf _ => True
  | .and d a b => (d = true → a.val lv = true ∨ b.val lv = true) ∧ a.Good lv ∧ b.Good lv
  | .or a b => a.Good lv ∧ b.Good lv

theorem Fm.count_le (lv : Nat → Bool) (F : Fm) (hF : F.Good lv) :
    F.eta ≤ F.beta lv ∧ (F.val lv = true → F.eta + 1 ≤ F.beta lv) := by
  induction F with
  | leaf l =>
    cases h : lv l <;> simp [Fm.eta, Fm.beta, Fm.val, h]
  | and d a b iha ihb =>
    obtain ⟨hd, ha, hb⟩ := hF
    obtain ⟨ia1, ia2⟩ := iha ha
    obtain ⟨ib1, ib2⟩ := ihb hb
    simp only [Fm.eta, Fm.beta, Fm.val]
    constructor
    · cases d
      · simp only [Bool.false_eq_true, ite_false]; omega
      · simp only [ite_true]
        rcases hd rfl with h | h
        · have := ia2 h; omega
        · have := ib2 h; omega
    · intro hv
      have hva : a.val lv = true := by cases h : a.val lv <;> simp_all
      have hvb : b.val lv = true := by cases h : b.val lv <;> simp_all
      have := ia2 hva; have := ib2 hvb
      cases d <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> omega
  | or a b iha ihb =>
    obtain ⟨ha, hb⟩ := hF
    obtain ⟨ia1, ia2⟩ := iha ha
    obtain ⟨ib1, ib2⟩ := ihb hb
    simp only [Fm.eta, Fm.beta, Fm.val]
    constructor
    · omega
    · intro hv
      rcases Bool.or_eq_true_iff.mp hv with h | h
      · have := ia2 h; omega
      · have := ib2 h; omega

end Thr2Bound
