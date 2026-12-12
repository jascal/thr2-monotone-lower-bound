import Bound.Stability
namespace Thr2Bound
open Thr2

/-- arithmetic of the stability corollary: if F <= r + c with r*r <= 2n, the heavy excess H and the extra excess t are small -/
theorem stab_arith (n r c F t H : Nat) (hr : r * r ≤ 2 * n) (hF : F ≤ r + c)
    (hI : 2 * n + t * t + 5 * t + H * (F + 5) ≤ F * F + 7 * F + 10) :
    r + 2 ≤ F + 5 ∧ t * t ≤ (2 * c + 7) * r + c * c + 7 * c + 10 ∧
      H * (r + 2) ≤ (2 * c + 7) * r + c * c + 7 * c + 10 := by
  have hgap : r + 2 ≤ F + 5 := by
    have hs : F * F + 7 * F + 10 < (F + 4) * (F + 4) := by
      simp only [Nat.add_mul, Nat.mul_add]
      omega
    by_cases h : F + 4 ≤ r
    · have := Nat.mul_le_mul h h
      omega
    · omega
  have hexpand : (r + c) * (r + c) + 7 * (r + c) + 10 =
      r * r + (2 * c + 7) * r + c * c + 7 * c + 10 := by
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_comm r c, Nat.mul_assoc 2 c r]
    omega
  have hsquare := Nat.mul_le_mul hF hF
  have hheavy := Nat.mul_le_mul_left H hgap
  exact ⟨hgap, by omega, by omega⟩

theorem stab_heavy_small (n r c F t H : Nat) (hr : r * r ≤ 2 * n) (hF : F ≤ r + c)
    (hI : 2 * n + t * t + 5 * t + H * (F + 5) ≤ F * F + 7 * F + 10) (hlarge : c * c + 3 * c ≤ r + 2) :
    H ≤ 2 * c + 8 := by
  have hbound := (stab_arith n r c F t H hr hF hI).2.2
  by_cases h : 2 * c + 9 ≤ H
  · have hlower := Nat.mul_le_mul_right (r + 2) h
    have hexpand : (2 * c + 9) * (r + 2) = (2 * c + 7) * r + 2 * r + 4 * c + 18 := by
      simp only [Nat.mul_add, Nat.add_mul]
      omega
    omega
  · omega

/-- the statement for circuits: a minimum threshold-2 circuit whose F = size + 2 - 2n is at most r + c has at most 2c + 8 heavy excess -/
theorem thr2_heavy_small (n : Nat) (hn : 3 ≤ n) (C : Circ) (hC : C.Computes (thr2P n)) (hZ : C.ZF)
    (hI : C.InLt n) (hmin : ¬ Feasible n (C.size - 1)) (r c : Nat) (hr : r * r ≤ 2 * n)
    (hF : C.size + 2 ≤ 2 * n + r + c) (hlarge : c * c + 3 * c ≤ r + 2) :
    heavy C n ≤ 2 * c + 8 := by
  obtain ⟨F, t, P2, S2, SR, hsize, _, _, _, _, _, hstab⟩ :=
    thr2_stability n hn C hC hZ hI hmin
  exact stab_heavy_small n r c F t (heavy C n) hr (by omega) (by omega) hlarge

#print axioms stab_arith
#print axioms stab_heavy_small
#print axioms thr2_heavy_small

end Thr2Bound
