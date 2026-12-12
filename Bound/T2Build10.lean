import Bound.T2Build9
import Bound.Closed
/-! Part 10: the upper bound for every n in integer form, and the two-sided statement
    (upper bound of this development, lower bound `thr2_feasible_sq` of `Bound/Closed.lean`). -/
namespace T2Build
open Thr2 Thr2Bound

/-- For every n ≥ 3 and every i with n ≤ 2 (i+1)⁶: at most 2n + 2i³ + 16i² + 40i + 32 gates.
    (With i least, 2i⁶ < n, so 2i³ < sqrt(2n) and i² < (n/2)^(1/3).) -/
theorem t2_upper_all (n i : Nat) (hn : 3 ≤ n) (h : n ≤ 2 * (i + 1) ^ 6) :
    Feasible n (2 * n + 2 * i ^ 3 + 16 * i ^ 2 + 40 * i + 32) := by
  have hcap : 2 * n ≤ ((i + 2) * (i + 2) - (i + 2)) * ((2 * (i + 1) ^ 2) * (2 * (i + 1) ^ 2)) := by
    have e : (i + 2) * (i + 2) - (i + 2) = (i + 1) * (i + 1) + (i + 1) := by grind
    rw [e]
    have : 2 * (2 * (i + 1) ^ 6) ≤ ((i + 1) * (i + 1) + (i + 1)) * ((2 * (i + 1) ^ 2) * (2 * (i + 1) ^ 2)) := by
      generalize i + 1 = j
      grind
    omega
  obtain ⟨C, h1, h2, h3, h4⟩ := t2_upper_uniform n (i + 2) (2 * (i + 1) ^ 2) hn hcap
  refine ⟨C, h1, h2, h3, Nat.le_trans h4 ?_⟩
  have hs : isqrt (2 * (i + 1) ^ 2 - 1) ≤ 2 * (i + 1) := by
    apply Classical.byContradiction
    intro hc
    have h5 : 2 * (i + 1) + 1 ≤ isqrt (2 * (i + 1) ^ 2 - 1) := by omega
    have h6 := Nat.mul_le_mul h5 h5
    have h7 := (isqrt_spec (2 * (i + 1) ^ 2 - 1)).1
    have h8 : (2 * (i + 1) + 1) * (2 * (i + 1) + 1) = 4 * (i + 1) ^ 2 + 4 * (i + 1) + 1 := by grind
    omega
  have h9 : (i + 2) * isqrt (2 * (i + 1) ^ 2 - 1) ≤ (i + 2) * (2 * (i + 1)) := Nat.mul_le_mul_left _ hs
  have e : 2 * n + (i + 2) * (2 * (i + 1) ^ 2) + 4 * ((i + 2) * (2 * (i + 1))) + 6 * (i + 2)
      = 2 * n + 2 * i ^ 3 + 16 * i ^ 2 + 40 * i + 32 := by grind
  omega

theorem sixth_root (n : Nat) (hn : 1 ≤ n) : ∃ i, 2 * i ^ 6 < n ∧ n ≤ 2 * (i + 1) ^ 6 := by
  have key : ∀ k, n ≤ 2 * (k + 1) ^ 6 → ∃ i, 2 * i ^ 6 < n ∧ n ≤ 2 * (i + 1) ^ 6 := by
    intro k
    induction k with
    | zero => intro h; exact ⟨0, by simp; omega, h⟩
    | succ k ih =>
      intro h
      by_cases hk : n ≤ 2 * (k + 1) ^ 6
      · exact ih hk
      · exact ⟨k + 1, by omega, h⟩
  apply key n
  have : n + 1 ≤ (n + 1) ^ 6 := Nat.le_self_pow (by omega) _
  omega

/-- **Two-sided.** For every n ≥ 3 there are i and s with 2i⁶ < n, a monotone threshold-2 circuit with
    s ≤ 2n + 2i³ + 16i² + 40i + 32 gates, while every such circuit size s' satisfies
    8n + 9 ≤ (2s' + 11 - 4n)², i.e. s' ≥ 2n + sqrt(2n + 9/4) - 11/2. -/
theorem t2_two_sided (n : Nat) (hn : 3 ≤ n) :
    ∃ i, 2 * i ^ 6 < n ∧ Feasible n (2 * n + 2 * i ^ 3 + 16 * i ^ 2 + 40 * i + 32) ∧
      ∀ s, Feasible n s → 4 * n ≤ 2 * s + 11 ∧ 8 * n + 9 ≤ (2 * s + 11 - 4 * n) ^ 2 := by
  obtain ⟨i, h1, h2⟩ := sixth_root n (by omega)
  exact ⟨i, h1, t2_upper_all n i hn h2, fun s hs => by
    have := thr2_feasible_sq n hn s hs
    simpa [Nat.pow_two] using this⟩

#print axioms t2_upper_all
#print axioms t2_two_sided
end T2Build
