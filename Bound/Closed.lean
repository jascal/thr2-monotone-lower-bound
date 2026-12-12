import Bound.General
/-! Square-root-free closed form of Theorem A.  With F = s + 2 - 2n the integer bound 2n <= F^2 + 7F + 10 is equivalent to
    (2F + 7)^2 >= 8n + 9, i.e. 2F + 7 >= sqrt(8n + 9), i.e. s >= 2n + sqrt(2n + 9/4) - 11/2 (real form, not stated in Lean:
    core Lean has no reals).  Here: 4n <= 2s + 11 and 8n + 9 <= (2s + 11 - 4n)^2 for every feasible size s. -/
namespace Thr2Bound
open Thr2

theorem thr2_feasible_sq (n : Nat) (hn : 3 ≤ n) (s : Nat) (h : Feasible n s) :
    4 * n ≤ 2 * s + 11 ∧ 8 * n + 9 ≤ (2 * s + 11 - 4 * n) * (2 * s + 11 - 4 * n) := by
  obtain ⟨h1, h2⟩ := thr2_feasible_lower n hn s h
  obtain ⟨F, hF⟩ : ∃ F, s + 2 = 2 * n + F := ⟨s + 2 - 2 * n, by omega⟩
  have hb := h2 F hF
  have hG : 2 * s + 11 - 4 * n = 2 * F + 7 := by omega
  refine ⟨by omega, ?_⟩
  rw [hG]
  have e : (2 * F + 7) * (2 * F + 7) = 4 * (F * F) + 28 * F + 49 := by
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc]
    have e2 : F * (2 * F) = 2 * (F * F) := Nat.mul_left_comm F 2 F
    omega
  omega

end Thr2Bound
