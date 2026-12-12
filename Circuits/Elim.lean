import Circuits.Restrict
namespace Thr2

/-! Part 3: zero-reading gates, equal-operand gates, dead gates, zero elimination. -/

/-- the wire a gate with a zero operand is equal to -/
def zw (g : Gate) : W :=
  match g.op with
  | .and => .zero
  | .or => if g.l = .zero then g.r else g.l

theorem zw_val (g : Gate) (hz : g.l = .zero ∨ g.r = .zero) (x v : Nat → Bool) :
    evalG x v g = evalW x v (zw g) := by
  unfold evalG zw
  cases hop : g.op with
  | and => rcases hz with h | h <;> simp [h, evalW]
  | or =>
    by_cases hl : g.l = .zero
    · simp [hl, evalW]
    · have hr : g.r = .zero := by rcases hz with h | h; exact absurd h hl; exact h
      simp [hl, hr, evalW]

theorem zw_reads (g : Gate) (hz : g.l = .zero ∨ g.r = .zero) : zw g = .zero ∨ g.reads (zw g) := by
  unfold zw
  cases hop : g.op with
  | and => left; rfl
  | or =>
    by_cases hl : g.l = .zero
    · simp only [hl, ite_true]; right; exact Or.inr rfl
    · simp only [hl, ite_false]; right; exact Or.inl rfl

theorem equal_val (g : Gate) (he : g.l = g.r) (x v : Nat → Bool) : evalG x v g = evalW x v g.l := by
  unfold evalG
  cases hop : g.op <;> simp [he]

theorem subst_reads_inp (g : Gate) (k : Nat) (w : W) (m : Nat) (h : (g.subst k w).reads (.inp m)) :
    g.reads (.inp m) ∨ w = .inp m := by
  have key : ∀ o : W, o.subst k w = .inp m → o = .inp m ∨ w = .inp m := by
    intro o ho
    cases o with
    | inp j => left; simpa [W.subst] using ho
    | zero => simp [W.subst] at ho
    | gate j =>
      by_cases hj : j = k
      · subst hj; right; simpa [W.subst] using ho
      · simp [W.subst, hj] at ho
  rcases h with h | h
  · rcases key _ h with h1 | h1
    · exact Or.inl (Or.inl h1)
    · exact Or.inr h1
  · rcases key _ h with h1 | h1
    · exact Or.inl (Or.inr h1)
    · exact Or.inr h1

theorem subst_inp_out (o : W) (k : Nat) (w : W) (m : Nat) (h : o.subst k w = .inp m) : o = .inp m ∨ w = .inp m := by
  cases o with
  | inp j => left; simpa [W.subst] using h
  | zero => simp [W.subst] at h
  | gate j =>
    by_cases hj : j = k
    · subst hj; right; simpa [W.subst] using h
    · simp [W.subst, hj] at h

theorem replace_InLt (C : Circ) (N k : Nat) (w : W) (hI : C.InLt N) (hk : k ∈ C.ids)
    (hw : w = .zero ∨ (C.defn k).reads w) : (C.replace k w).InLt N := by
  have hwin : ∀ m, w = .inp m → m < N := by
    intro m hm
    rcases hw with h | h
    · rw [h] at hm; cases hm
    · exact hI.1 k hk m (by rw [← hm]; exact h)
  refine ⟨?_, ?_⟩
  · intro id hid m hm
    have hid' : id ∈ C.ids := List.mem_of_mem_erase hid
    rcases subst_reads_inp (C.defn id) k w m hm with h | h
    · exact hI.1 id hid' m h
    · exact hwin m h
  · intro m hm
    rcases subst_inp_out C.out k w m hm with h | h
    · exact hI.2 m h
    · exact hwin m h

theorem replace_ZF (C : Circ) (k : Nat) (w : W) (hZ : C.ZF) (hw : w ≠ .zero) : (C.replace k w).ZF := by
  have key : ∀ o : W, o ≠ .zero → o.subst k w ≠ .zero := by
    intro o ho
    cases o with
    | inp j => simp [W.subst]
    | zero => exact absurd rfl ho
    | gate j => by_cases hj : j = k <;> simp [W.subst, hj, hw]
  refine ⟨?_, key _ hZ.2⟩
  intro id hid
  have hid' : id ∈ C.ids := List.mem_of_mem_erase hid
  exact ⟨key _ (hZ.1 id hid').1, key _ (hZ.1 id hid').2⟩

/-- Replace a gate that has a zero operand (size drops by one). -/
theorem replace_zero_step (C : Circ) (P : (Nat → Bool) → Prop) (hC : C.Computes P) (k : Nat) (hk : k ∈ C.ids)
    (hz : (C.defn k).l = .zero ∨ (C.defn k).r = .zero) :
    (C.replace k (zw (C.defn k))).Computes P ∧ (C.replace k (zw (C.defn k))).size + 1 = C.size :=
  replace_computes C P hC k hk (zw (C.defn k)) (fun x v => zw_val _ hz x v) (zw_reads _ hz)

/-- Replace a gate whose two operands are the same wire. -/
theorem replace_equal_step (C : Circ) (P : (Nat → Bool) → Prop) (hC : C.Computes P) (k : Nat) (hk : k ∈ C.ids)
    (he : (C.defn k).l = (C.defn k).r) :
    (C.replace k (C.defn k).l).Computes P ∧ (C.replace k (C.defn k).l).size + 1 = C.size :=
  replace_computes C P hC k hk _ (fun x v => equal_val _ he x v) (Or.inr (Or.inl rfl))

/-- delete a gate nobody reads -/
def Circ.del (C : Circ) (k : Nat) : Circ := { C with ids := C.ids.erase k }

theorem delete_dead (C : Circ) (P : (Nat → Bool) → Prop) (hC : C.Computes P) (k : Nat) (hk : k ∈ C.ids)
    (hout : C.out ≠ .gate k) (hdead : ∀ id ∈ C.ids, id ≠ k → ¬ (C.defn id).reads (.gate k)) :
    (C.del k).Computes P ∧ (C.del k).size + 1 = C.size := by
  obtain ⟨⟨hnd, rk, hrk, hout'⟩, hx⟩ := hC
  have hsize : (C.del k).size + 1 = C.size := by
    have h1 := List.length_erase_of_mem hk
    have hpos : 0 < C.ids.length := List.length_pos_of_mem hk
    simp only [Circ.del, Circ.size]; omega
  refine ⟨⟨⟨hnd.erase k, rk, ?_, ?_⟩, ?_⟩, hsize⟩
  · intro id hid m hm
    have hid' := (mem_erase_iff' hnd).mp hid
    have := hrk id hid'.2 m hm
    refine ⟨(mem_erase_iff' hnd).mpr ⟨?_, this.1⟩, this.2⟩
    intro e; subst e; exact hdead id hid'.2 hid'.1 hm
  · intro m hm
    refine (mem_erase_iff' hnd).mpr ⟨?_, hout' m hm⟩
    intro e; subst e; exact hout hm
  · intro x
    obtain ⟨⟨v, hv⟩, hu⟩ := hx x
    constructor
    · exact ⟨v, fun id hid => hv id (List.mem_of_mem_erase hid)⟩
    · intro v' hv'
      let v'' : Nat → Bool := fun m => if m = k then evalG x v' (C.defn k) else v' m
      have hSat : C.Sat x v'' := by
        intro id hid
        by_cases hik : id = k
        · subst hik; simp [v'']
          apply evalG_congr
          intro m hm
          have : m ≠ id := by intro e; subst e; exact (hrk m hid m hm).2 |> Nat.lt_irrefl _
          simp [v'', this]
        · have h1 : v'' id = v' id := by simp [v'', hik]
          rw [h1, hv' id ((mem_erase_iff' hnd).mpr ⟨hik, hid⟩)]
          apply evalG_congr
          intro m hm
          have : m ≠ k := by intro e; subst e; exact hdead id hid hik hm
          simp [v'', this]
      have := hu v'' hSat
      have hh : evalW x v'' C.out = evalW x v' C.out := by
        apply evalW_congr
        intro m hm
        have : m ≠ k := by intro e; subst e; exact hout hm
        simp [v'', this]
      show evalW x v' C.out = true ↔ P x
      rw [← hh]; exact this

/-- Zero elimination: any computing circuit can be made zero-free without growing. -/
theorem elim_zero (P : (Nat → Bool) → Prop) (hP : ∃ x, P x) (N : Nat) :
    ∀ s (C : Circ), C.size = s → C.Computes P → C.InLt N →
      ∃ C' : Circ, C'.Computes P ∧ C'.ZF ∧ C'.InLt N ∧ C'.size ≤ C.size := by
  intro s
  induction s using Nat.strongRecOn with
  | _ s ih =>
    intro C hs hC hI
    by_cases hex : ∃ k ∈ C.ids, (C.defn k).l = .zero ∨ (C.defn k).r = .zero
    · obtain ⟨k, hk, hz⟩ := hex
      obtain ⟨hC', hsz⟩ := replace_zero_step C P hC k hk hz
      have hI' := replace_InLt C N k _ hI hk (zw_reads _ hz)
      obtain ⟨C', h1, h2, h3, h4⟩ := ih (C.replace k (zw (C.defn k))).size (by omega) _ rfl hC' hI'
      exact ⟨C', h1, h2, h3, by omega⟩
    · have hex' : ∀ k ∈ C.ids, (C.defn k).l ≠ .zero ∧ (C.defn k).r ≠ .zero := by
        intro k hk
        exact ⟨fun h => hex ⟨k, hk, Or.inl h⟩, fun h => hex ⟨k, hk, Or.inr h⟩⟩
      refine ⟨C, hC, ⟨fun id hid => hex' id hid, ?_⟩, hI, Nat.le_refl _⟩
      intro hout0
      obtain ⟨x, hx⟩ := hP
      obtain ⟨⟨v, hv⟩, hu⟩ := hC.2 x
      have := (hu v hv).mpr hx
      rw [hout0] at this
      simp [evalW] at this
end Thr2
