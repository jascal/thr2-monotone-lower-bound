/-! Counting arithmetic of the claimed bound  size >= 2n + sqrt(2n + 9/4) - 11/2  (natural numbers only, no square roots).
    Statement of the final inequality `2 n <= F^2 + 7 F + 10` from the counting facts of the proof (Lemmas 4-10 supply the hypotheses). -/
namespace Thr2Bound

/-- 2 G(k) bound: from the three counting facts, with S = k + s, Eg = S + t. -/
theorem step_G (k s t Q T1 T2 R : Nat)
    (hT1 : 2 * (T1 + Q) + k ≤ k * k)
    (hT2 : T2 ≤ 3 * k + R)
    (hR : R + s ≤ (k + s) + k * s + Q + k * t) :
    2 * (T1 + T2) + k * k ≤ 2 * k * (k + s + t) + 7 * k := by
  have e1 : k * (k + s + t) = k * k + k * s + k * t := by rw [Nat.mul_add, Nat.mul_add]
  have e2 : 2 * k * (k + s + t) = 2 * (k * (k + s + t)) := by rw [Nat.mul_assoc]
  rw [e2, e1]
  omega

/-- monotonicity: if k + m0 <= Eg then 2 k Eg - k^2 + 7k <= Eg^2 - m0^2 + 7 Eg - 7 m0  (stated without subtraction) -/
theorem step_mono (k m0 Eg : Nat) (h : k + m0 ≤ Eg) :
    2 * k * Eg + 7 * k + m0 * m0 + 7 * m0 ≤ Eg * Eg + 7 * Eg + k * k := by
  obtain ⟨u, hu⟩ : ∃ u, Eg = k + m0 + u := ⟨Eg - (k + m0), by omega⟩
  subst hu
  -- expand everything into monomials in k, m0, u
  have e1 : 2 * k * (k + m0 + u) = 2 * (k * k) + 2 * (k * m0) + 2 * (k * u) := by
    simp only [Nat.mul_assoc, Nat.mul_add]
  have e2 : (k + m0 + u) * (k + m0 + u)
      = k * k + m0 * m0 + u * u + 2 * (k * m0) + 2 * (k * u) + 2 * (m0 * u) := by
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_comm m0 k, Nat.mul_comm u k, Nat.mul_comm u m0]; omega
  rw [e1, e2]
  have hmu : 0 ≤ m0 * u := Nat.zero_le _
  omega

/-- the whole count: n <= (normal atoms) + H + 1 and the atom classes T1..T4 give 2 n <= F^2 + 7 F + 10 -/
theorem count_final (n k s t Q T1 T2 T3 T4 R m0 H F : Nat)
    (hn : n ≤ T1 + T2 + T3 + T4 + H + 1)
    (hT1 : 2 * (T1 + Q) + k ≤ k * k)
    (hT2 : T2 ≤ 3 * k + R)
    (hR : R + s ≤ (k + s) + k * s + Q + k * t)
    (hT3 : T3 ≤ m0) (hT4 : T4 ≤ 4)
    (hk : k + m0 ≤ k + s + t)
    (hF : (k + s + t) + H ≤ F) :
    2 * n ≤ F * F + 7 * F + 10 := by
  have hG := step_G k s t Q T1 T2 R hT1 hT2 hR
  have hM := step_mono k m0 (k + s + t) hk
  have hFF : (k + s + t) * (k + s + t) + 7 * (k + s + t) + 2 * H ≤ F * F + 7 * F := by
    -- Eg + H <= F gives Eg^2 + 7 Eg + 2 H <= F^2 + 7 F
    have h1 : (k + s + t) * (k + s + t) ≤ F * F := Nat.mul_le_mul (by omega) (by omega)
    omega
  omega

end Thr2Bound
