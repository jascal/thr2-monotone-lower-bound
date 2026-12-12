/-! Monotone AND/OR circuits with named gates, valuation semantics, and the Replace / Restrict transformations.
    Core Lean only (no Mathlib).  Part 1: definitions and the generic gate-replacement lemma. -/
namespace Thr2

inductive Op | and | or deriving DecidableEq

inductive W | inp (i : Nat) | gate (k : Nat) | zero deriving DecidableEq

structure Gate where
  op : Op
  l : W
  r : W

structure Circ where
  ids : List Nat
  defn : Nat → Gate
  out : W

def evalW (x v : Nat → Bool) : W → Bool
  | .inp i => x i
  | .gate k => v k
  | .zero => false

def evalG (x v : Nat → Bool) (g : Gate) : Bool :=
  match g.op with
  | .and => evalW x v g.l && evalW x v g.r
  | .or => evalW x v g.l || evalW x v g.r

def Gate.reads (g : Gate) (w : W) : Prop := g.l = w ∨ g.r = w

def Circ.Sat (C : Circ) (x v : Nat → Bool) : Prop := ∀ id ∈ C.ids, v id = evalG x v (C.defn id)

def Circ.WF (C : Circ) : Prop :=
  C.ids.Nodup ∧ ∃ rk : Nat → Nat,
    (∀ id ∈ C.ids, ∀ m, (C.defn id).reads (.gate m) → m ∈ C.ids ∧ rk m < rk id) ∧
    (∀ m, C.out = .gate m → m ∈ C.ids)

def Circ.Computes (C : Circ) (P : (Nat → Bool) → Prop) : Prop :=
  C.WF ∧ ∀ x, (∃ v, C.Sat x v) ∧ ∀ v, C.Sat x v → (evalW x v C.out = true ↔ P x)

def Circ.size (C : Circ) : Nat := C.ids.length

/-- no constant wires -/
def Circ.ZF (C : Circ) : Prop :=
  (∀ id ∈ C.ids, (C.defn id).l ≠ .zero ∧ (C.defn id).r ≠ .zero) ∧ C.out ≠ .zero

/-- all input indices are < N -/
def Circ.InLt (N : Nat) (C : Circ) : Prop :=
  (∀ id ∈ C.ids, ∀ m, (C.defn id).reads (.inp m) → m < N) ∧ (∀ m, C.out = .inp m → m < N)

/-- threshold-2 on inputs 0..N-1 -/
def thr2P (N : Nat) (x : Nat → Bool) : Prop := ∃ a b, a < N ∧ b < N ∧ a ≠ b ∧ x a = true ∧ x b = true

/-! ### substitution of a wire for a gate -/
def W.subst (o : W) (k : Nat) (w : W) : W :=
  match o with
  | .gate m => if m = k then w else .gate m
  | o => o

def Gate.subst (g : Gate) (k : Nat) (w : W) : Gate := { g with l := g.l.subst k w, r := g.r.subst k w }

theorem evalW_subst (x v : Nat → Bool) (k : Nat) (w : W) (hv : v k = evalW x v w) (o : W) :
    evalW x v (o.subst k w) = evalW x v o := by
  cases o with
  | inp i => simp [W.subst, evalW]
  | zero => simp [W.subst, evalW]
  | gate m =>
    by_cases h : m = k
    · subst h; simp [W.subst, evalW, hv]
    · simp [W.subst, evalW, h]

theorem evalG_subst (x v : Nat → Bool) (k : Nat) (w : W) (hv : v k = evalW x v w) (g : Gate) :
    evalG x v (g.subst k w) = evalG x v g := by
  unfold evalG Gate.subst
  simp only [evalW_subst x v k w hv]

theorem evalW_congr (x v v' : Nat → Bool) (o : W) (h : ∀ m, o = .gate m → v m = v' m) :
    evalW x v o = evalW x v' o := by
  cases o with
  | inp i => rfl
  | zero => rfl
  | gate m => simpa [evalW] using h m rfl

theorem evalG_congr (x v v' : Nat → Bool) (g : Gate) (h : ∀ m, g.reads (.gate m) → v m = v' m) :
    evalG x v g = evalG x v' g := by
  unfold evalG
  have hl := evalW_congr x v v' g.l (fun m hm => h m (Or.inl hm))
  have hr := evalW_congr x v v' g.r (fun m hm => h m (Or.inr hm))
  rw [hl, hr]

def Circ.replace (C : Circ) (k : Nat) (w : W) : Circ :=
  { ids := C.ids.erase k, defn := fun m => (C.defn m).subst k w, out := C.out.subst k w }

theorem subst_gate_ne (o : W) (k : Nat) (w : W) (m : Nat) (hm : o.subst k w = .gate m) :
    (o = .gate m ∧ m ≠ k) ∨ (o = .gate k ∧ w = .gate m) := by
  cases o with
  | inp i => simp [W.subst] at hm
  | zero => simp [W.subst] at hm
  | gate j =>
    by_cases h : j = k
    · subst h; simp [W.subst] at hm; right; exact ⟨rfl, hm⟩
    · simp [W.subst, h] at hm; left; subst hm; exact ⟨rfl, h⟩

theorem mem_erase_iff' {l : List Nat} (hnd : l.Nodup) {a b : Nat} : a ∈ l.erase b ↔ a ≠ b ∧ a ∈ l := by
  exact hnd.mem_erase_iff

/-- Generic Replace: gate k equals (for every valuation) the wire w, and w is zero or an operand of k. -/
theorem replace_computes (C : Circ) (P : (Nat → Bool) → Prop) (hC : C.Computes P) (k : Nat) (hk : k ∈ C.ids) (w : W)
    (hval : ∀ x v, evalG x v (C.defn k) = evalW x v w) (hw : w = .zero ∨ (C.defn k).reads w) :
    (C.replace k w).Computes P ∧ (C.replace k w).size + 1 = C.size := by
  obtain ⟨⟨hnd, rk, hrk, hout⟩, hx⟩ := hC
  have hwk : ∀ m, w = .gate m → m ∈ C.ids ∧ m ≠ k ∧ rk m < rk k := by
    intro m hm
    rcases hw with h | h
    · rw [h] at hm; cases hm
    · have := hrk k hk m (by rw [← hm]; exact h)
      exact ⟨this.1, by intro e; subst e; exact absurd this.2 (Nat.lt_irrefl _), this.2⟩
  have hsize : (C.replace k w).size + 1 = C.size := by
    have h1 := List.length_erase_of_mem hk
    have hpos : 0 < C.ids.length := List.length_pos_of_mem hk
    simp only [Circ.replace, Circ.size]; omega
  have hne : ∀ (o : W) (m : Nat), o.subst k w = W.gate m → m ≠ k := by
    intro o m hm
    rcases subst_gate_ne o k w m hm with ⟨_, h⟩ | ⟨_, h⟩
    · exact h
    · exact (hwk m h).2.1
  refine ⟨⟨⟨hnd.erase k, rk, ?_, ?_⟩, ?_⟩, hsize⟩
  · intro id hid m hm
    have hid' := (mem_erase_iff' hnd).mp hid
    have hread : ((C.defn id).subst k w).reads (.gate m) := hm
    have key : ∀ o : W, o.subst k w = .gate m → (o = .gate m ∧ m ≠ k) ∨ (o = .gate k ∧ w = .gate m) :=
      fun o ho => subst_gate_ne o k w m ho
    have main : ((C.defn id).reads (.gate m) ∧ m ≠ k) ∨ ((C.defn id).reads (.gate k) ∧ w = .gate m) := by
      rcases hread with h | h
      · rcases key _ h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨Or.inl h1, h2⟩
        · exact Or.inr ⟨Or.inl h1, h2⟩
      · rcases key _ h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨Or.inr h1, h2⟩
        · exact Or.inr ⟨Or.inr h1, h2⟩
    rcases main with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have := hrk id hid'.2 m h1
      exact ⟨(mem_erase_iff' hnd).mpr ⟨h2, this.1⟩, this.2⟩
    · have h3 := hrk id hid'.2 k h1
      have h4 := hwk m h2
      exact ⟨(mem_erase_iff' hnd).mpr ⟨h4.2.1, h4.1⟩, Nat.lt_trans h4.2.2 h3.2⟩
  · intro m hm
    rcases subst_gate_ne C.out k w m hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact (mem_erase_iff' hnd).mpr ⟨h2, hout m h1⟩
    · have h4 := hwk m h2
      exact (mem_erase_iff' hnd).mpr ⟨h4.2.1, h4.1⟩
  · intro x
    obtain ⟨⟨v, hv⟩, hu⟩ := hx x
    constructor
    · refine ⟨v, ?_⟩
      have hvk : v k = evalW x v w := by rw [hv k hk]; exact hval x v
      intro id hid
      have hid' := (mem_erase_iff' hnd).mp hid
      show v id = evalG x v ((C.defn id).subst k w)
      rw [evalG_subst x v k w hvk]
      exact hv id hid'.2
    · intro v' hv'
      let v'' : Nat → Bool := fun m => if m = k then evalW x v' w else v' m
      have hww : evalW x v'' w = evalW x v' w := by
        apply evalW_congr
        intro m hm
        have := (hwk m hm).2.1
        simp [v'', this]
      have hv''k : v'' k = evalW x v'' w := by simp [v'', hww]
      have hSat : C.Sat x v'' := by
        intro id hid
        by_cases hik : id = k
        · subst hik
          rw [hval x v'']
          exact hv''k
        · have h1 : v'' id = v' id := by simp [v'', hik]
          have h2 : v' id = evalG x v' ((C.defn id).subst k w) := hv' id ((mem_erase_iff' hnd).mpr ⟨hik, hid⟩)
          have h3 : evalG x v' ((C.defn id).subst k w) = evalG x v'' ((C.defn id).subst k w) := by
            apply evalG_congr
            intro m hm
            have := hne
            have hmk : m ≠ k := by
              rcases hm with h | h
              · exact hne _ m h
              · exact hne _ m h
            simp [v'', hmk]
          rw [h1, h2, h3, evalG_subst x v'' k w hv''k]
      have hres := (hu v'' hSat)
      have h4 : evalW x v' (C.out.subst k w) = evalW x v'' (C.out.subst k w) := by
        apply evalW_congr
        intro m hm
        have hmk := hne _ m hm
        simp [v'', hmk]
      show evalW x v' (C.out.subst k w) = true ↔ P x
      rw [h4, evalW_subst x v'' k w hv''k]
      exact hres
end Thr2
