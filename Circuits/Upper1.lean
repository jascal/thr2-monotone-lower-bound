import Circuits.Main2
namespace Thr2

def orAll (N : Nat) (x : Nat → Bool) : Prop := ∃ a, a < N ∧ x a = true

theorem orAll_zero (x : Nat → Bool) : ¬ orAll 0 x := by
  rintro ⟨a, ha, _⟩; omega

theorem orAll_succ (N : Nat) (x : Nat → Bool) : orAll (N + 1) x ↔ orAll N x ∨ x N = true := by
  constructor
  · rintro ⟨a, ha, hx⟩
    by_cases h : a < N
    · exact Or.inl ⟨a, h, hx⟩
    · have : a = N := by omega
      subst this; exact Or.inr hx
  · rintro (⟨a, ha, hx⟩ | hx)
    · exact ⟨a, by omega, hx⟩
    · exact ⟨N, by omega, hx⟩

theorem thr2P_zero (x : Nat → Bool) : ¬ thr2P 0 x := by
  rintro ⟨a, b, ha, _⟩; omega

theorem thr2P_one (x : Nat → Bool) : ¬ thr2P 1 x := by
  rintro ⟨a, b, ha, hb, hab, _⟩; omega

theorem thr2P_succ (N : Nat) (x : Nat → Bool) : thr2P (N + 1) x ↔ thr2P N x ∨ (x N = true ∧ orAll N x) := by
  constructor
  · rintro ⟨a, b, ha, hb, hab, hxa, hxb⟩
    by_cases h1 : a < N
    · by_cases h2 : b < N
      · exact Or.inl ⟨a, b, h1, h2, hab, hxa, hxb⟩
      · have : b = N := by omega
        subst this; exact Or.inr ⟨hxb, a, h1, hxa⟩
    · have : a = N := by omega
      subst this
      have h2 : b < a := by omega
      exact Or.inr ⟨hxa, b, h2, hxb⟩
  · rintro (⟨a, b, ha, hb, hab, hxa, hxb⟩ | ⟨hN, a, ha, hxa⟩)
    · exact ⟨a, b, by omega, by omega, hab, hxa, hxb⟩
    · exact ⟨a, N, by omega, by omega, by omega, hxa, hN⟩

end Thr2
