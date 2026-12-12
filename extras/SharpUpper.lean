import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Sqrt
import Bound.T2Sharp
/-! The second-order constant of the gate-list family `G n Q` is 3 (needs Mathlib).

    `G_sharp`: for every n ≥ 1 there is a size list Q with `n ≤ cap Q` and
        G n Q ≤ 2n + sqrt(2n) + 3 n^(1/3) + (19 x + 22 + 8 (x + 2) sqrt(2x + 1)),   x = (n/8)^(1/6),
    and the bracket is at most `72 n^(1/4)` for n ≥ 3 (`G_sharp_fourth`; it is about 6.73 n^(1/4) for large n).
    With `G_floor` of `extras/FamilyFloor.lean` (`G n Q ≥ 2n + sqrt(2n) + 3 n^(1/3) - 13` for every Q) this gives
        min over Q of G n Q = 2n + sqrt(2n) + 3 n^(1/3) + O(n^(1/4)).
    `t2_upper_sharp` is the consequence for circuits.

    The list is p parts of q vertices with p = ceil(x) + 1 and q = ceil(sqrt(2n) / sqrt(p (p - 1))).
    Inputs from core Lean: `T2Build.G_le_uniform` (`Bound/T2Sharp.lean`) and `t2_upper_exact`. -/
namespace T2SharpUpper
open T2Build Thr2 Thr2Bound

/-- with n = 8 x⁶: sqrt(2n) = 4x³ and n^(1/3) = 2x² -/
theorem roots (N x : ℝ) (hx : 0 < x) (hN : N = 8 * x ^ 6) :
    Real.sqrt (2 * N) = 4 * x ^ 3 ∧ N ^ (1 / 3 : ℝ) = 2 * x ^ 2 := by
  constructor
  · have e : 2 * N = (4 * x ^ 3) ^ 2 := by rw [hN]; ring
    rw [e, Real.sqrt_sq (by positivity)]
  · have e : N = (2 * x ^ 2) ^ (3 : ℕ) := by rw [hN]; ring
    rw [e, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num

/-- the choice of p and q, in real numbers -/
theorem choice_bounds (x : ℝ) (hx : 0 < x) (p q : ℕ) (hp : p = ⌈x⌉₊ + 1)
    (hq : q = ⌈4 * x ^ 3 / Real.sqrt ((p : ℝ) * ((p : ℝ) - 1))⌉₊) :
    16 * x ^ 6 ≤ ((p : ℝ) * p - p) * ((q : ℝ) * q) ∧ (p : ℝ) ≤ x + 2 ∧ x + 1 ≤ (p : ℝ) ∧
    (p : ℝ) * q ≤ 4 * x ^ 3 + 2 * x ^ 2 + p ∧ (q : ℝ) ≤ 4 * x ^ 2 + 1 := by
  have hc1 : x ≤ (⌈x⌉₊ : ℝ) := Nat.le_ceil x
  have hc2 : (⌈x⌉₊ : ℝ) < x + 1 := Nat.ceil_lt_add_one hx.le
  have hP : (p : ℝ) = (⌈x⌉₊ : ℝ) + 1 := by rw [hp]; push_cast; ring
  generalize (p : ℝ) = P at hP hq ⊢
  have hP1 : x + 1 ≤ P := by linarith
  have hP2 : P ≤ x + 2 := by linarith
  have hy : 0 ≤ P * (P - 1) := by nlinarith
  have hr2 : Real.sqrt (P * (P - 1)) ^ 2 = P * (P - 1) := Real.sq_sqrt hy
  have hrx : P - 1 ≤ Real.sqrt (P * (P - 1)) := Real.le_sqrt_of_sq_le (by nlinarith)
  generalize Real.sqrt (P * (P - 1)) = r at hr2 hrx hq
  have hr : 0 < r := by linarith
  have hA : 0 ≤ 4 * x ^ 3 / r := by positivity
  have hq1 : 4 * x ^ 3 / r ≤ (q : ℝ) := by rw [hq]; exact Nat.le_ceil _
  have hq2 : (q : ℝ) < 4 * x ^ 3 / r + 1 := by rw [hq]; exact Nat.ceil_lt_add_one hA
  generalize (q : ℝ) = Q at hq1 hq2 ⊢
  have hQ0 : 0 ≤ Q := le_trans hA hq1
  -- A / r ≤ A / x = 4 x²
  have hdiv : 4 * x ^ 3 / r ≤ 4 * x ^ 2 := by
    rw [div_le_iff₀ hr]
    nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 4 * x ^ 2) (by linarith : (0 : ℝ) ≤ r - x)]
  -- A ≤ Q r
  have hAr : 4 * x ^ 3 ≤ Q * r := by
    have := (div_le_iff₀ hr).mp hq1
    linarith
  -- 2 x P ≤ (2x + 1) r
  have hkey : 2 * x * P ≤ (2 * x + 1) * r := by
    by_contra hc
    have hlt : (2 * x + 1) * r < 2 * x * P := lt_of_not_ge hc
    have h2 : ((2 * x + 1) * r) ^ 2 < (2 * x * P) ^ 2 :=
      pow_lt_pow_left₀ hlt (by positivity) (by norm_num)
    have e1 : ((2 * x + 1) * r) ^ 2 = (2 * x + 1) ^ 2 * (P * (P - 1)) := by rw [mul_pow, hr2]
    rw [e1] at h2
    have hP0 : 0 ≤ P := by linarith
    nlinarith [mul_nonneg hP0 (mul_nonneg (by linarith : (0 : ℝ) ≤ 4 * x + 1) (by linarith : (0 : ℝ) ≤ P - 1 - x)),
      mul_nonneg hP0 hx.le]
  -- P (A / r) ≤ A + 2 x²
  have hPA : P * (4 * x ^ 3 / r) ≤ 4 * x ^ 3 + 2 * x ^ 2 := by
    rw [mul_div_assoc', div_le_iff₀ hr]
    have := mul_le_mul_of_nonneg_left hkey (by positivity : (0 : ℝ) ≤ 2 * x ^ 2)
    nlinarith [this]
  refine ⟨?_, hP2, hP1, ?_, by linarith⟩
  · have h1 : (4 * x ^ 3) ^ 2 ≤ (Q * r) ^ 2 := pow_le_pow_left₀ (by positivity) hAr 2
    have e : (P * P - P) * (Q * Q) = (Q * r) ^ 2 := by rw [mul_pow, hr2]; ring
    rw [e]
    nlinarith [h1]
  · have hP0 : 0 ≤ P := by linarith
    have := mul_le_mul_of_nonneg_left hq2.le hP0
    nlinarith [this, hPA]

/-- natural square roots against real bounds -/
theorem isqrt_real (m : ℕ) (b : ℝ) (hb : 0 ≤ b) (h : (m : ℝ) ≤ b ^ 2) : (isqrt m : ℝ) ≤ b := by
  have h1 : isqrt m * isqrt m ≤ m := (isqrt_spec m).1
  have h2 : ((isqrt m : ℕ) : ℝ) * (isqrt m : ℝ) ≤ (m : ℝ) := by exact_mod_cast h1
  by_contra hc
  have hlt : b < (isqrt m : ℝ) := lt_of_not_ge hc
  nlinarith [mul_self_lt_mul_self hb hlt]

/-- **The family reaches the constant 3.** -/
theorem G_sharp (n : ℕ) (hn : 1 ≤ n) :
    ∃ Q : List ℕ, n ≤ cap Q ∧
      (G n Q : ℝ) ≤ 2 * (n : ℝ) + Real.sqrt (2 * (n : ℝ)) + 3 * (n : ℝ) ^ (1 / 3 : ℝ)
        + (19 * ((n : ℝ) / 8) ^ (1 / 6 : ℝ) + 22
          + 8 * (((n : ℝ) / 8) ^ (1 / 6 : ℝ) + 2) * Real.sqrt (2 * ((n : ℝ) / 8) ^ (1 / 6 : ℝ) + 1)) := by
  have hn0 : (0 : ℝ) < (n : ℝ) / 8 := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hx : 0 < ((n : ℝ) / 8) ^ (1 / 6 : ℝ) := Real.rpow_pos_of_pos hn0 _
  have hx6 : (((n : ℝ) / 8) ^ (1 / 6 : ℝ)) ^ 6 = (n : ℝ) / 8 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
    norm_num
  generalize ((n : ℝ) / 8) ^ (1 / 6 : ℝ) = x at hx hx6 ⊢
  have hN : (n : ℝ) = 8 * x ^ 6 := by linarith
  obtain ⟨hs, ht⟩ := roots (n : ℝ) x hx hN
  rw [hs, ht]
  obtain ⟨c1, c2, c3, c4, c5⟩ := choice_bounds x hx (⌈x⌉₊ + 1)
    ⌈4 * x ^ 3 / Real.sqrt (((⌈x⌉₊ + 1 : ℕ) : ℝ) * (((⌈x⌉₊ + 1 : ℕ) : ℝ) - 1))⌉₊ rfl rfl
  generalize ⌈4 * x ^ 3 / Real.sqrt (((⌈x⌉₊ + 1 : ℕ) : ℝ) * (((⌈x⌉₊ + 1 : ℕ) : ℝ) - 1))⌉₊ = q at c1 c4 c5
  generalize ⌈x⌉₊ + 1 = p at c1 c2 c3 c4
  have hcap : 2 * n ≤ (p * p - p) * (q * q) := by
    have e : (((p * p - p) * (q * q) : ℕ) : ℝ) = ((p : ℝ) * p - p) * ((q : ℝ) * q) := by
      rw [Nat.cast_mul ((p * p - p)) (q * q), Nat.cast_sub (Nat.le_mul_self p)]
      push_cast
      ring
    have h : ((2 * n : ℕ) : ℝ) ≤ (((p * p - p) * (q * q) : ℕ) : ℝ) := by
      rw [e]
      push_cast
      linarith
    exact_mod_cast h
  obtain ⟨hc, hG⟩ := G_le_uniform n p q hcap
  refine ⟨_, hc, ?_⟩
  have hGR : (G n (List.replicate p q) : ℝ) ≤ 2 * (n : ℝ) + (p : ℝ) * q + 2 * ((p : ℝ) * (isqrt (q - 1) : ℝ))
      + 8 * ((p : ℝ) * (isqrt (isqrt (q - 1)) : ℝ)) + 8 * (p : ℝ) := by exact_mod_cast hG
  have hq1 : ((q - 1 : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.sub_le q 1
  have hi : (isqrt (q - 1) : ℝ) ≤ 2 * x + 1 :=
    isqrt_real (q - 1) (2 * x + 1) (by positivity) (by nlinarith)
  have hw0 : 0 ≤ Real.sqrt (2 * x + 1) := Real.sqrt_nonneg _
  have hw2 : Real.sqrt (2 * x + 1) ^ 2 = 2 * x + 1 := Real.sq_sqrt (by positivity)
  have hj : (isqrt (isqrt (q - 1)) : ℝ) ≤ Real.sqrt (2 * x + 1) :=
    isqrt_real (isqrt (q - 1)) _ hw0 (by rw [hw2]; exact hi)
  generalize Real.sqrt (2 * x + 1) = w at hw0 hw2 hj ⊢
  generalize (isqrt (isqrt (q - 1)) : ℝ) = j at hj hGR
  generalize (isqrt (q - 1) : ℝ) = i at hi hGR
  generalize (G n (List.replicate p q) : ℝ) = g at hGR ⊢
  generalize (p : ℝ) = P at c2 c3 c4 hGR
  generalize (q : ℝ) = Q' at c4 c5 hGR
  have hP0 : 0 ≤ P := by linarith
  have m1 := mul_le_mul_of_nonneg_left hi hP0
  have m2 := mul_le_mul_of_nonneg_left hj hP0
  have m3 : P * (4 * x + 11 + 8 * w) ≤ (x + 2) * (4 * x + 11 + 8 * w) :=
    mul_le_mul_of_nonneg_right c2 (by positivity)
  nlinarith [m1, m2, m3]

/-- the lower-order bracket is at most 72 n^(1/4) for n ≥ 3 -/
theorem bracket_le (N x : ℝ) (hx : 0 < x) (hN : N = 8 * x ^ 6) (h3 : 3 ≤ N) :
    19 * x + 22 + 8 * (x + 2) * Real.sqrt (2 * x + 1) ≤ 72 * N ^ (1 / 4 : ℝ) := by
  have hN0 : 0 ≤ N := by linarith
  have hy0 : 0 ≤ N ^ (1 / 4 : ℝ) := Real.rpow_nonneg hN0 _
  have hy4 : (N ^ (1 / 4 : ℝ)) ^ 4 = N := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN0]
    norm_num
  generalize N ^ (1 / 4 : ℝ) = y at hy0 hy4 ⊢
  have hs0 : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
  have hs2 : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx.le
  generalize Real.sqrt x = s at hs0 hs2
  subst hs2
  -- s ≥ 0.92
  have hs : (0.92 : ℝ) ≤ s := by
    by_contra hc
    have hlt : s < 0.92 := lt_of_not_ge hc
    have h12 : s ^ 12 < (0.92 : ℝ) ^ 12 := pow_lt_pow_left₀ hlt hs0 (by norm_num)
    have e : (s ^ 2) ^ 6 = s ^ 12 := by ring
    norm_num at h12
    nlinarith
  -- y ≥ 1.68 s³
  have hy : 1.68 * s ^ 3 ≤ y := by
    by_contra hc
    have hlt : y < 1.68 * s ^ 3 := lt_of_not_ge hc
    have h4 : y ^ 4 < (1.68 * s ^ 3) ^ 4 := pow_lt_pow_left₀ hlt hy0 (by norm_num)
    have e : (1.68 * s ^ 3) ^ 4 = (1.68 : ℝ) ^ 4 * s ^ 12 := by ring
    have e2 : (s ^ 2) ^ 6 = s ^ 12 := by ring
    have hpos : 0 < s ^ 12 := by positivity
    rw [e, hy4, hN, e2] at h4
    norm_num at h4
    nlinarith
  -- sqrt(2x + 1) ≤ 1.415 s + 1
  have hw : Real.sqrt (2 * s ^ 2 + 1) ≤ 1.415 * s + 1 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    nlinarith [mul_nonneg hs0 hs0]
  have hw0 : 0 ≤ Real.sqrt (2 * s ^ 2 + 1) := Real.sqrt_nonneg _
  generalize Real.sqrt (2 * s ^ 2 + 1) = w at hw hw0 ⊢
  have ht : 0 ≤ s - 0.92 := by linarith
  have m1 : 8 * (s ^ 2 + 2) * w ≤ 8 * (s ^ 2 + 2) * (1.415 * s + 1) :=
    mul_le_mul_of_nonneg_left hw (by positivity)
  nlinarith [m1, hy, mul_nonneg ht ht, mul_nonneg (mul_nonneg ht ht) ht]

/-- **Second-order constant 3 with an n^(1/4) remainder.** -/
theorem G_sharp_fourth (n : ℕ) (hn : 3 ≤ n) :
    ∃ Q : List ℕ, n ≤ cap Q ∧
      (G n Q : ℝ) ≤ 2 * (n : ℝ) + Real.sqrt (2 * (n : ℝ)) + 3 * (n : ℝ) ^ (1 / 3 : ℝ) + 72 * (n : ℝ) ^ (1 / 4 : ℝ) := by
  obtain ⟨Q, hc, hG⟩ := G_sharp n (by omega)
  refine ⟨Q, hc, ?_⟩
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < (n : ℝ) / 8 := by linarith
  have hx : 0 < ((n : ℝ) / 8) ^ (1 / 6 : ℝ) := Real.rpow_pos_of_pos hn0 _
  have hx6 : (((n : ℝ) / 8) ^ (1 / 6 : ℝ)) ^ 6 = (n : ℝ) / 8 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
    norm_num
  have hb := bracket_le (n : ℝ) _ hx (by linarith) hn3
  linarith

/-- **Circuits.** For every n ≥ 3 some monotone threshold-2 circuit has at most
    2n + sqrt(2n) + 3 n^(1/3) + 72 n^(1/4) gates. -/
theorem t2_upper_sharp (n : ℕ) (hn : 3 ≤ n) :
    ∃ s : ℕ, Feasible n s ∧
      (s : ℝ) ≤ 2 * (n : ℝ) + Real.sqrt (2 * (n : ℝ)) + 3 * (n : ℝ) ^ (1 / 3 : ℝ) + 72 * (n : ℝ) ^ (1 / 4 : ℝ) := by
  obtain ⟨Q, hc, hG⟩ := G_sharp_fourth n hn
  obtain ⟨C, h1, h2, h3, h4⟩ := t2_upper_exact n Q hn hc
  exact ⟨G n Q, ⟨C, h1, h2, h3, by omega⟩, hG⟩

#print axioms G_sharp
#print axioms G_sharp_fourth
#print axioms t2_upper_sharp
end T2SharpUpper
