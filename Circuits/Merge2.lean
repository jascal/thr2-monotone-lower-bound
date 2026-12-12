import Circuits.Merge1
namespace Thr2

/-! Merge step, part 2: the circuit.  Given a circuit C for thr2 on inputs 0..n-1 and a new input n, add
    g = OR(x_0, x_n) (id M), a = AND(x_0, x_n) (id M+1), out = OR(C.out, a) (id M+2);  every reader of x_0 reads g. -/

def W.rdI (M : Nat) (o : W) : W :=
  match o with
  | .inp j => if j = 0 then .gate M else .inp j
  | o => o

def Gate.rdI (M : Nat) (g : Gate) : Gate := { g with l := g.l.rdI M, r := g.r.rdI M }

theorem evalW_rdI (x v : Nat → Bool) (M n : Nat) (hv : v M = (x 0 || x n)) (o : W) :
    evalW x v (o.rdI M) = evalW (updI x n) v o := by
  cases o with
  | inp j => by_cases h : j = 0 <;> simp [W.rdI, evalW, updI, h, hv]
  | gate k => simp [W.rdI, evalW]
  | zero => simp [W.rdI, evalW]

theorem evalG_rdI (x v : Nat → Bool) (M n : Nat) (hv : v M = (x 0 || x n)) (g : Gate) :
    evalG x v (g.rdI M) = evalG (updI x n) v g := by
  unfold evalG Gate.rdI
  simp only [evalW_rdI x v M n hv]

theorem rdI_eq_gate (o : W) (M m : Nat) (h : o.rdI M = .gate m) : o = .gate m ∨ (o = .inp 0 ∧ m = M) := by
  cases o with
  | inp j => by_cases hj : j = 0
             · subst hj; simp [W.rdI] at h; right; exact ⟨rfl, h.symm⟩
             · simp [W.rdI, hj] at h
  | gate k => simp [W.rdI] at h; left; simp [h]
  | zero => simp [W.rdI] at h

theorem rdI_eq_inp (o : W) (M j : Nat) (h : o.rdI M = .inp j) : o = .inp j ∧ j ≠ 0 := by
  cases o with
  | inp i => by_cases hi : i = 0
             · subst hi; simp [W.rdI] at h
             · simp [W.rdI, hi] at h; subst h; exact ⟨rfl, hi⟩
  | gate k => simp [W.rdI] at h
  | zero => simp [W.rdI] at h

theorem rdI_ne_zero (o : W) (M : Nat) (h : o ≠ .zero) : o.rdI M ≠ .zero := by
  cases o with
  | inp j => by_cases hj : j = 0 <;> simp [W.rdI, hj]
  | gate k => simp [W.rdI]
  | zero => exact absurd rfl h

theorem rdI_reads_gate (g : Gate) (M m : Nat) (h : (g.rdI M).reads (.gate m)) : g.reads (.gate m) ∨ m = M := by
  rcases h with h | h
  · rcases rdI_eq_gate _ M m h with h1 | ⟨_, h2⟩
    · exact Or.inl (Or.inl h1)
    · exact Or.inr h2
  · rcases rdI_eq_gate _ M m h with h1 | ⟨_, h2⟩
    · exact Or.inl (Or.inr h1)
    · exact Or.inr h2

theorem rdI_reads_inp (g : Gate) (M j : Nat) (h : (g.rdI M).reads (.inp j)) : g.reads (.inp j) ∧ j ≠ 0 := by
  rcases h with h | h
  · have := rdI_eq_inp _ M j h; exact ⟨Or.inl this.1, this.2⟩
  · have := rdI_eq_inp _ M j h; exact ⟨Or.inr this.1, this.2⟩

def mergeCirc (C : Circ) (n M : Nat) : Circ where
  ids := C.ids ++ [M, M + 1, M + 2]
  defn := fun m =>
    if m = M then ⟨.or, .inp 0, .inp n⟩
    else if m = M + 1 then ⟨.and, .inp 0, .inp n⟩
    else if m = M + 2 then ⟨.or, C.out.rdI M, .gate (M + 1)⟩
    else (C.defn m).rdI M
  out := .gate (M + 2)

theorem evalG_or (x v : Nat → Bool) (l r : W) : evalG x v ⟨.or, l, r⟩ = (evalW x v l || evalW x v r) := rfl

theorem evalW_gate (x v : Nat → Bool) (k : Nat) : evalW x v (.gate k) = v k := rfl

theorem md_old (C : Circ) (n M m : Nat) (hm : m < M) : (mergeCirc C n M).defn m = (C.defn m).rdI M := by
  have h1 : m ≠ M := by omega
  have h2 : m ≠ M + 1 := by omega
  have h3 : m ≠ M + 2 := by omega
  simp [mergeCirc, h1, h2, h3]
theorem md_M (C : Circ) (n M : Nat) : (mergeCirc C n M).defn M = ⟨.or, .inp 0, .inp n⟩ := by simp [mergeCirc]
theorem md_M1 (C : Circ) (n M : Nat) : (mergeCirc C n M).defn (M + 1) = ⟨.and, .inp 0, .inp n⟩ := by simp [mergeCirc]
theorem md_M2 (C : Circ) (n M : Nat) : (mergeCirc C n M).defn (M + 2) = ⟨.or, C.out.rdI M, .gate (M + 1)⟩ := by simp [mergeCirc]

theorem mem_merge (C : Circ) (n M id : Nat) : id ∈ (mergeCirc C n M).ids ↔ id ∈ C.ids ∨ id = M ∨ id = M + 1 ∨ id = M + 2 := by
  simp [mergeCirc, List.mem_append]

theorem le_foldr (l : List Nat) (f : Nat → Nat) : ∀ m ∈ l, f m ≤ l.foldr (fun a acc => max (f a) acc) 0 := by
  induction l with
  | nil => intro m hm; simp at hm
  | cons h t ih =>
    intro m hm
    rcases List.mem_cons.mp hm with e | e
    · subst e; simp [List.foldr]; omega
    · have := ih m e; simp [List.foldr]; omega

theorem merge_computes (C : Circ) (n M : Nat) (hn : 1 ≤ n) (hM : ∀ m ∈ C.ids, m < M) (hC : C.Computes (thr2P n)) :
    (mergeCirc C n M).Computes (thr2P (n + 1)) := by
  obtain ⟨⟨hnd, rk, hrk, hout⟩, hx⟩ := hC
  let R : Nat := C.ids.foldr (fun a acc => max (rk a + 1) acc) 0 + 1
  have hR : ∀ m ∈ C.ids, rk m + 1 < R := by
    intro m hm; have := le_foldr C.ids (fun a => rk a + 1) m hm; simp only [R]; omega
  let rk' : Nat → Nat := fun m => if m = M ∨ m = M + 1 then 0 else if m = M + 2 then R else rk m + 1
  have rk_old : ∀ m, m ∈ C.ids → rk' m = rk m + 1 := by
    intro m hm; have := hM m hm
    have h1 : ¬ (m = M ∨ m = M + 1) := by omega
    have h2 : m ≠ M + 2 := by omega
    simp [rk', h1, h2]
  have rk_M : rk' M = 0 := by simp [rk']
  have rk_M1 : rk' (M + 1) = 0 := by simp [rk']
  have rk_M2 : rk' (M + 2) = R := by simp [rk']
  have hRpos : 0 < R := by simp only [R]; omega
  refine ⟨⟨?_, rk', ?_, ?_⟩, ?_⟩
  · refine List.nodup_append.mpr ⟨hnd, by simp, ?_⟩
    intro a ha b hb
    have := hM a ha
    simp at hb
    omega
  · intro id hid m hm
    rcases (mem_merge C n M id).mp hid with hid | hid | hid | hid
    · rw [md_old C n M id (hM id hid)] at hm
      rcases rdI_reads_gate _ M m hm with h | h
      · have := hrk id hid m h
        refine ⟨(mem_merge C n M m).mpr (Or.inl this.1), ?_⟩
        rw [rk_old m this.1, rk_old id hid]; omega
      · refine ⟨(mem_merge C n M m).mpr (Or.inr (Or.inl h)), ?_⟩
        rw [h, rk_M, rk_old id hid]; omega
    · rw [hid, md_M] at hm; rcases hm with h | h <;> simp at h
    · subst hid; rw [md_M1] at hm; rcases hm with h | h <;> simp at h
    · subst hid; rw [md_M2] at hm
      rcases hm with h | h
      · rcases rdI_eq_gate _ M m h with h1 | ⟨_, h2⟩
        · have := hout m h1
          refine ⟨(mem_merge C n M m).mpr (Or.inl this), ?_⟩
          rw [rk_old m this, rk_M2]; exact hR m this
        · refine ⟨(mem_merge C n M m).mpr (Or.inr (Or.inl h2)), ?_⟩
          rw [h2, rk_M, rk_M2]; exact hRpos
      · have : m = M + 1 := by simpa using h.symm
        subst this
        refine ⟨(mem_merge C n M _).mpr (Or.inr (Or.inr (Or.inl rfl))), ?_⟩
        rw [rk_M1, rk_M2]; exact hRpos
  · intro m hm
    have : m = M + 2 := by simpa [mergeCirc] using hm.symm
    subst this
    exact (mem_merge C n M _).mpr (Or.inr (Or.inr (Or.inr rfl)))
  · intro x
    obtain ⟨⟨v0, hv0⟩, hu0⟩ := hx (updI x n)
    constructor
    · let v : Nat → Bool := fun m =>
        if m = M then (x 0 || x n)
        else if m = M + 1 then (x 0 && x n)
        else if m = M + 2 then (evalW (updI x n) v0 C.out || (x 0 && x n))
        else v0 m
      have hvold : ∀ m, m < M → v m = v0 m := by
        intro m hm
        have h1 : m ≠ M := by omega
        have h2 : m ≠ M + 1 := by omega
        have h3 : m ≠ M + 2 := by omega
        simp [v, h1, h2, h3]
      have hvM : v M = (x 0 || x n) := by simp [v]
      have hvM1 : v (M + 1) = (x 0 && x n) := by simp [v]
      have hvM2 : v (M + 2) = (evalW (updI x n) v0 C.out || (x 0 && x n)) := by simp [v]
      refine ⟨v, ?_⟩
      intro id hid
      rcases (mem_merge C n M id).mp hid with hid | hid | hid | hid
      · rw [md_old C n M id (hM id hid), evalG_rdI x v M n hvM, hvold id (hM id hid), hv0 id hid]
        apply evalG_congr
        intro m hm
        have := hrk id hid m hm
        rw [hvold m (hM m this.1)]
      · rw [hid, md_M]; simp [evalG, evalW, hvM]
      · subst hid; rw [md_M1]; simp [evalG, evalW, hvM1]
      · subst hid; rw [md_M2, evalG_or, evalW_rdI x v M n hvM, hvM2, evalW_gate, hvM1]
        have : evalW (updI x n) v C.out = evalW (updI x n) v0 C.out := by
          apply evalW_congr
          intro m hm
          exact hvold m (hM m (hout m hm))
        rw [this]
    · intro v hv
      have hvM : v M = (x 0 || x n) := by
        have := hv M ((mem_merge C n M M).mpr (Or.inr (Or.inl rfl)))
        rw [md_M] at this; simpa [evalG, evalW] using this
      have hvM1 : v (M + 1) = (x 0 && x n) := by
        have := hv (M + 1) ((mem_merge C n M _).mpr (Or.inr (Or.inr (Or.inl rfl))))
        rw [md_M1] at this; simpa [evalG, evalW] using this
      have hvM2 := hv (M + 2) ((mem_merge C n M _).mpr (Or.inr (Or.inr (Or.inr rfl))))
      rw [md_M2] at hvM2
      have hSat : C.Sat (updI x n) v := by
        intro id hid
        have := hv id ((mem_merge C n M id).mpr (Or.inl hid))
        rw [md_old C n M id (hM id hid), evalG_rdI x v M n hvM] at this
        exact this
      have h1 := hu0 v hSat
      have h2 : v (M + 2) = (evalW (updI x n) v C.out || (x 0 && x n)) := by
        rw [hvM2, evalG_or, evalW_rdI x v M n hvM, evalW_gate, hvM1]
      show evalW x v (mergeCirc C n M).out = true ↔ thr2P (n + 1) x
      have : evalW x v (mergeCirc C n M).out = v (M + 2) := by simp [mergeCirc, evalW]
      rw [this, h2, thr2P_merge n hn x]
      simp only [Bool.or_eq_true, Bool.and_eq_true, h1]
end Thr2
