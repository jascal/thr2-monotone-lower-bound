import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Sqrt
import Bound.T2Build10
/-! The real-number form of the upper bound and the two-sided statement (needs Mathlib).
    Inputs from core Lean (kernel-checked, imported as compiled modules, no hypotheses):
    `T2Build.t2_two_sided` (`Bound/T2Build10.lean`) and `Thr2Bound.thr2_feasible_sq` (`Bound/Closed.lean`).
    Everything here is real arithmetic on top of those. -/
namespace T2Build
open Thr2 Thr2Bound

/-- arithmetic core: 2 i⁶ < n gives 2i³ + 16i² + 40i + 32 ≤ sqrt(2n) + 88 n^(1/3). -/
theorem tail_le (n i : Nat) (h : 2 * i ^ 6 < n) :
    2 * (i : ℝ) ^ 3 + 16 * (i : ℝ) ^ 2 + 40 * (i : ℝ) + 32
      ≤ Real.sqrt (2 * (n : ℝ)) + 88 * (n : ℝ) ^ (1 / 3 : ℝ) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
    have : 1 ≤ n := by omega
    exact_mod_cast this
  have hR : 2 * (i : ℝ) ^ 6 < (n : ℝ) := by exact_mod_cast h
  have hx : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
  have hxx : (i : ℝ) ≤ (i : ℝ) ^ 2 := by
    have : i ≤ i ^ 2 := by
      rw [Nat.pow_two]; exact Nat.le_mul_self i
    exact_mod_cast this
  -- t = n^(1/3), t^3 = n, t ≥ 1
  have ht0 : (0 : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_nonneg (by linarith) _
  have ht3 : ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = (n : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num
  generalize (n : ℝ) ^ (1 / 3 : ℝ) = t at ht0 ht3 ⊢
  have ht1 : 1 ≤ t := by
    by_contra hc
    have hlt : t < 1 := lt_of_not_ge hc
    have : t ^ 3 < 1 ^ 3 := pow_lt_pow_left₀ hlt ht0 (by norm_num)
    linarith
  have hsq : (i : ℝ) ^ 2 ≤ t := by
    by_contra hc
    have hlt : t < (i : ℝ) ^ 2 := lt_of_not_ge hc
    have h3 : t ^ 3 < ((i : ℝ) ^ 2) ^ 3 := pow_lt_pow_left₀ hlt ht0 (by norm_num)
    have e : ((i : ℝ) ^ 2) ^ 3 = (i : ℝ) ^ 6 := by ring
    have h6 : (0 : ℝ) ≤ (i : ℝ) ^ 6 := by positivity
    linarith
  have hs : 2 * (i : ℝ) ^ 3 ≤ Real.sqrt (2 * (n : ℝ)) := by
    apply Real.le_sqrt_of_sq_le
    have e : (2 * (i : ℝ) ^ 3) ^ 2 = 4 * (i : ℝ) ^ 6 := by ring
    rw [e]; linarith
  linarith

/-- **Upper bound, real form.** There is a constant C (88 works) such that for every n ≥ 3 some
    monotone threshold-2 circuit on n inputs has s ≤ 2n + sqrt(2n) + C n^(1/3) gates. -/
theorem t2_upper_real :
    ∃ C : ℝ, ∀ n : Nat, 3 ≤ n → ∃ s : Nat, Feasible n s ∧
      (s : ℝ) ≤ 2 * (n : ℝ) + Real.sqrt (2 * (n : ℝ)) + C * (n : ℝ) ^ (1 / 3 : ℝ) := by
  refine ⟨88, fun n hn => ?_⟩
  obtain ⟨i, h1, h2, _⟩ := t2_two_sided n hn
  refine ⟨_, h2, ?_⟩
  have := tail_le n i h1
  push_cast
  linarith

/-- lower bound, real form (same proof as `extras/RealForm.lean`, repeated so this file needs only core modules) -/
theorem t2_lower_real (n : Nat) (hn : 3 ≤ n) (s : Nat) (h : Feasible n s) :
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

/-- **Two-sided, real form.** Constants C = 88 and c = 11/2: for every n ≥ 3 there is a feasible size
    s ≤ 2n + sqrt(2n) + C n^(1/3), and every feasible size s satisfies s ≥ 2n + sqrt(2n) - c. -/
theorem t2_two_sided_real :
    ∃ C c : ℝ, ∀ n : Nat, 3 ≤ n →
      (∃ s : Nat, Feasible n s ∧
        (s : ℝ) ≤ 2 * (n : ℝ) + Real.sqrt (2 * (n : ℝ)) + C * (n : ℝ) ^ (1 / 3 : ℝ)) ∧
      (∀ s : Nat, Feasible n s → 2 * (n : ℝ) + Real.sqrt (2 * (n : ℝ)) - c ≤ (s : ℝ)) := by
  obtain ⟨C, hC⟩ := t2_upper_real
  refine ⟨C, 11 / 2, fun n hn => ⟨hC n hn, fun s hs => ?_⟩⟩
  have h1 := t2_lower_real n hn s hs
  have h2 : Real.sqrt (2 * (n : ℝ)) ≤ Real.sqrt (2 * (n : ℝ) + 9 / 4) :=
    Real.sqrt_le_sqrt (by linarith)
  linarith

#print axioms t2_upper_real
#print axioms t2_two_sided_real
end T2Build
