import Circuits.Upper1
namespace Thr2

/-- gates 0..k-1 of `defn` are satisfied by v -/
def SatK (defn : Nat → Gate) (k : Nat) (x v : Nat → Bool) : Prop := ∀ m, m < k → v m = evalG x v (defn m)

structure GoodK (N k : Nat) (defn : Nat → Gate) (t o : Nat) : Prop where
  topo : ∀ m, m < k → ∀ j, (defn m).reads (.gate j) → j < m
  zf : ∀ m, m < k → (defn m).l ≠ .zero ∧ (defn m).r ≠ .zero
  inl : ∀ m, m < k → ∀ i, (defn m).reads (.inp i) → i < N
  tk : t < k
  ok : o < k
  sem : ∀ x, (∃ v, SatK defn k x v) ∧
    ∀ v, SatK defn k x v → ((v t = true ↔ thr2P N x) ∧ (v o = true ↔ orAll N x))

def stepDefn (defn : Nat → Gate) (k N t o : Nat) : Nat → Gate := fun m =>
  if m = k then ⟨.and, .inp N, .gate o⟩
  else if m = k + 1 then ⟨.or, .gate t, .gate k⟩
  else if m = k + 2 then ⟨.or, .gate o, .inp N⟩
  else defn m

theorem stepDefn_old (defn : Nat → Gate) (k N t o m : Nat) (hm : m < k) : stepDefn defn k N t o m = defn m := by
  have h1 : m ≠ k := by omega
  have h2 : m ≠ k + 1 := by omega
  have h3 : m ≠ k + 2 := by omega
  simp [stepDefn, h1, h2, h3]

theorem stepDefn_k (defn : Nat → Gate) (k N t o : Nat) : stepDefn defn k N t o k = ⟨.and, .inp N, .gate o⟩ := by
  simp [stepDefn]

theorem stepDefn_k1 (defn : Nat → Gate) (k N t o : Nat) : stepDefn defn k N t o (k + 1) = ⟨.or, .gate t, .gate k⟩ := by
  simp [stepDefn]

theorem stepDefn_k2 (defn : Nat → Gate) (k N t o : Nat) : stepDefn defn k N t o (k + 2) = ⟨.or, .gate o, .inp N⟩ := by
  simp [stepDefn]

theorem SatK_mono (defn : Nat → Gate) (k : Nat) (N t o : Nat) (x v : Nat → Bool)
    (htopo : ∀ m, m < k → ∀ j, (defn m).reads (.gate j) → j < m)
    (h : SatK (stepDefn defn k N t o) (k + 3) x v) : SatK defn k x v := by
  intro m hm
  have := h m (by omega)
  rw [stepDefn_old defn k N t o m hm] at this
  exact this

theorem GoodK_step {N k : Nat} {defn : Nat → Gate} {t o : Nat} (hg : GoodK N k defn t o) :
    GoodK (N + 1) (k + 3) (stepDefn defn k N t o) (k + 1) (k + 2) := by
  refine ⟨?_, ?_, ?_, by omega, by omega, ?_⟩
  · intro m hm j hj
    by_cases hmk : m < k
    · rw [stepDefn_old defn k N t o m hmk] at hj
      exact hg.topo m hmk j hj
    · have : m = k ∨ m = k + 1 ∨ m = k + 2 := by omega
      rcases this with rfl | rfl | rfl
      · rw [stepDefn_k] at hj
        rcases hj with h | h <;> simp at h
        have := hg.ok; omega
      · rw [stepDefn_k1] at hj
        have := hg.tk
        rcases hj with h | h <;> simp at h <;> omega
      · rw [stepDefn_k2] at hj
        rcases hj with h | h <;> simp at h
        have := hg.ok; omega
  · intro m hm
    by_cases hmk : m < k
    · rw [stepDefn_old defn k N t o m hmk]; exact hg.zf m hmk
    · have : m = k ∨ m = k + 1 ∨ m = k + 2 := by omega
      rcases this with rfl | rfl | rfl
      · rw [stepDefn_k]; simp
      · rw [stepDefn_k1]; simp
      · rw [stepDefn_k2]; simp
  · intro m hm i hi
    by_cases hmk : m < k
    · rw [stepDefn_old defn k N t o m hmk] at hi
      have := hg.inl m hmk i hi; omega
    · have : m = k ∨ m = k + 1 ∨ m = k + 2 := by omega
      rcases this with rfl | rfl | rfl
      · rw [stepDefn_k] at hi
        rcases hi with h | h <;> simp at h <;> omega
      · rw [stepDefn_k1] at hi
        rcases hi with h | h <;> simp at h
      · rw [stepDefn_k2] at hi
        rcases hi with h | h <;> simp at h <;> omega
  · intro x
    obtain ⟨⟨v, hv⟩, hu⟩ := hg.sem x
    constructor
    · let v2 : Nat → Bool := fun m =>
        if m = k then (x N && v o)
        else if m = k + 1 then (v t || (x N && v o))
        else if m = k + 2 then (v o || x N)
        else v m
      have hv2old : ∀ m, m < k → v2 m = v m := by
        intro m hm
        have h1 : m ≠ k := by omega
        have h2 : m ≠ k + 1 := by omega
        have h3 : m ≠ k + 2 := by omega
        simp [v2, h1, h2, h3]
      refine ⟨v2, ?_⟩
      intro m hm
      by_cases hmk : m < k
      · rw [stepDefn_old defn k N t o m hmk, hv2old m hmk, hv m hmk]
        apply evalG_congr
        intro j hj
        have := hg.topo m hmk j hj
        rw [hv2old j (by omega)]
      · have : m = k ∨ m = k + 1 ∨ m = k + 2 := by omega
        have e1 : v2 k = (x N && v o) := by simp [v2]
        have e2 : v2 (k + 1) = (v t || (x N && v o)) := by simp [v2]
        have e3 : v2 (k + 2) = (v o || x N) := by simp [v2]
        have eo : v2 o = v o := hv2old o hg.ok
        have et : v2 t = v t := hv2old t hg.tk
        rcases this with rfl | rfl | rfl
        · rw [stepDefn_k, e1]; simp [evalG, evalW, eo]
        · rw [stepDefn_k1, e2]; simp [evalG, evalW, et, e1]
        · rw [stepDefn_k2, e3]; simp [evalG, evalW, eo]
    · intro v' hv'
      have hold := hu v' (SatK_mono defn k N t o x v' hg.topo hv')
      have e1 : v' k = (x N && v' o) := by
        have := hv' k (by omega); rw [stepDefn_k] at this; simpa [evalG, evalW] using this
      have e2 : v' (k + 1) = (v' t || v' k) := by
        have := hv' (k + 1) (by omega); rw [stepDefn_k1] at this; simpa [evalG, evalW] using this
      have e3 : v' (k + 2) = (v' o || x N) := by
        have := hv' (k + 2) (by omega); rw [stepDefn_k2] at this; simpa [evalG, evalW] using this
      constructor
      · rw [e2, e1, thr2P_succ]
        simp only [Bool.or_eq_true, Bool.and_eq_true, hold.1, hold.2]
      · rw [e3, orAll_succ]
        simp only [Bool.or_eq_true, hold.2]
end Thr2
