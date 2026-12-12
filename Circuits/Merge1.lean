import Circuits.Main2
namespace Thr2

/-! Merge step, part 1: the combinatorics of merging input 0 with a new input n. -/

def updI (x : Nat → Bool) (n : Nat) : Nat → Bool := fun j => if j = 0 then (x 0 || x n) else x j

theorem updI_ge (x : Nat → Bool) (n j : Nat) (h : x j = true) : updI x n j = true := by
  unfold updI; split <;> simp_all

theorem updI_ne (x : Nat → Bool) (n j : Nat) (hj : j ≠ 0) : updI x n j = x j := by
  simp [updI, hj]

theorem updI_zero (x : Nat → Bool) (n : Nat) : updI x n 0 = (x 0 || x n) := by
  simp [updI]

theorem thr2P_merge (n : Nat) (hn : 1 ≤ n) (x : Nat → Bool) :
    thr2P (n + 1) x ↔ thr2P n (updI x n) ∨ (x 0 = true ∧ x n = true) := by
  constructor
  · rintro ⟨a, b, ha, hb, hab, hxa, hxb⟩
    by_cases h1 : a < n
    · by_cases h2 : b < n
      · exact Or.inl ⟨a, b, h1, h2, hab, updI_ge x n a hxa, updI_ge x n b hxb⟩
      · have hbn : b = n := by omega
        have hxn : x n = true := by rw [← hbn]; exact hxb
        by_cases ha0 : a = 0
        · have : x 0 = true := by rw [← ha0]; exact hxa
          exact Or.inr ⟨this, hxn⟩
        · refine Or.inl ⟨a, 0, h1, by omega, ha0, updI_ge x n a hxa, ?_⟩
          simp [updI_zero, hxn]
    · have han : a = n := by omega
      have hxn : x n = true := by rw [← han]; exact hxa
      have hbn : b < n := by omega
      by_cases hb0 : b = 0
      · have : x 0 = true := by rw [← hb0]; exact hxb
        exact Or.inr ⟨this, hxn⟩
      · refine Or.inl ⟨0, b, by omega, hbn, fun h => hb0 h.symm, ?_, updI_ge x n b hxb⟩
        simp [updI_zero, hxn]
  · rintro (⟨a, b, ha, hb, hab, hua, hub⟩ | ⟨h0, hn'⟩)
    · by_cases ha0 : a = 0
      · have hb0 : b ≠ 0 := fun h => hab (by omega)
        have hxb : x b = true := by rw [← updI_ne x n b hb0]; exact hub
        have hua' : (x 0 || x n) = true := by rw [← updI_zero]; rw [← ha0]; exact hua
        by_cases hx0 : x 0 = true
        · exact ⟨0, b, by omega, by omega, fun h => hb0 h.symm, hx0, hxb⟩
        · have hxn : x n = true := by simpa [hx0] using hua'
          exact ⟨n, b, by omega, by omega, by omega, hxn, hxb⟩
      · have hxa : x a = true := by rw [← updI_ne x n a ha0]; exact hua
        by_cases hb0 : b = 0
        · have hub' : (x 0 || x n) = true := by rw [← updI_zero]; rw [← hb0]; exact hub
          by_cases hx0 : x 0 = true
          · exact ⟨a, 0, by omega, by omega, ha0, hxa, hx0⟩
          · have hxn : x n = true := by simpa [hx0] using hub'
            exact ⟨a, n, by omega, by omega, by omega, hxa, hxn⟩
        · have hxb : x b = true := by rw [← updI_ne x n b hb0]; exact hub
          exact ⟨a, b, by omega, by omega, hab, hxa, hxb⟩
    · exact ⟨0, n, by omega, by omega, by omega, h0, hn'⟩
end Thr2
