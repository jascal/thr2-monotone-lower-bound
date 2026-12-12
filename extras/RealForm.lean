import Mathlib.Analysis.Real.Sqrt
import Bound.Closed
/-! The real-number form of Theorem A (needs Mathlib; the rest of this folder is core Lean only).
    For n >= 3 and every circuit size s for which threshold-2 on n inputs is feasible,
    2n + sqrt(2n + 9/4) - 11/2 <= s over the reals.  Proof: `thr2_feasible_sq` (core Lean, kernel-checked) plus real arithmetic. -/
namespace Thr2Bound
open Thr2

theorem thr2_size_lower_real (n : Nat) (hn : 3 ≤ n) (s : Nat) (h : Feasible n s) :
    (2 * (n : ℝ)) + Real.sqrt (2 * (n : ℝ) + 9 / 4) - 11 / 2 ≤ (s : ℝ) := by
  obtain ⟨h1, h2⟩ := thr2_feasible_sq n hn s h
  have hD : ((2 * s + 11 - 4 * n : Nat) : ℝ) = 2 * (s : ℝ) + 11 - 4 * (n : ℝ) := by
    rw [Nat.cast_sub h1]; push_cast; ring
  have h2' : (8 * (n : ℝ) + 9) ≤ (2 * (s : ℝ) + 11 - 4 * (n : ℝ)) ^ 2 := by
    have := (Nat.cast_le (α := ℝ)).mpr h2
    rw [Nat.cast_mul, hD] at this
    push_cast at this
    nlinarith [this]
  have h1' : (0 : ℝ) ≤ 2 * (s : ℝ) + 11 - 4 * (n : ℝ) := by
    rw [← hD]; exact Nat.cast_nonneg _
  have hs : Real.sqrt (2 * (n : ℝ) + 9 / 4) ≤ (2 * (s : ℝ) + 11 - 4 * (n : ℝ)) / 2 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by linarith, ?_⟩
    nlinarith [h2']
  linarith

end Thr2Bound
