import Bound.TwinFree
/-! Stability form of the threshold-2 count (12 Dec 2026).  The count of `Count.lean` with its slack kept:
    with F = size + 2 - 2n, k = number of B* gates, t = (excess of non-gate-atom gates) - k, H = heavy excess,
      2n + t^2 + 5t + P2 + 2 S2 + 2 SR + H (F + 5) <= F^2 + 7F + 10,
    where P2 = 2 * (number of pairs of B* gates carrying neither a root-root atom nor a loud relation),
    S2 = unused private-AND capacity (3k + R - T2) and SR = unused loudness (k + Q + k t - R). -/
namespace Thr2Bound
open Thr2

/-- the arithmetic: the hypotheses of `count_final` (s = 0), three of them as equations with named slack -/
theorem count_stability (n k t Q T1 T2 T3 T4 R m0 H F P2 S2 SR : Nat)
    (hn : n ≤ T1 + T2 + T3 + T4 + H + 1)
    (hT1 : 2 * (T1 + Q) + k + P2 = k * k)
    (hT2 : T2 + S2 = 3 * k + R)
    (hR : R + SR = k + Q + k * t)
    (hT3 : T3 ≤ m0) (hT4 : T4 ≤ 4)
    (hk : m0 ≤ t)
    (hF : k + t + H ≤ F) :
    2 * n + t * t + 5 * t + P2 + 2 * S2 + 2 * SR + H * (F + 5) ≤ F * F + 7 * F + 10 := by
  have e1 : (k + t) * (k + t) = k * k + 2 * (k * t) + t * t := by
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_comm t k]; omega
  have main1 : 2 * n + t * t + 5 * t + P2 + 2 * S2 + 2 * SR ≤ (k + t) * (k + t) + 7 * (k + t) + 2 * H + 10 := by
    rw [e1]; omega
  obtain ⟨a, ha⟩ : ∃ a, F = k + t + H + a := ⟨F - (k + t + H), by omega⟩
  have h1 : (k + t) * (k + t) ≤ (k + t) * F := Nat.mul_le_mul_left _ (by omega)
  have e2 : F * F = (k + t) * F + H * F + a * F := by
    have h := congrArg (fun z => z * F) ha
    simp only [Nat.add_mul] at h
    rw [Nat.add_mul k t F]
    exact h
  have e3 : H * (F + 5) = H * F + H * 5 := Nat.mul_add _ _ _
  rw [e3, e2]
  have hz : 0 ≤ a * F := Nat.zero_le _
  omega

/-- stability inequality for every circuit with no dead gate and `NoTwin` -/
theorem thr2_stability_of_ctx (n : Nat) (C : Circ) (X : Ctx n C) (hZ : C.ZF) (hI : C.InLt n) (hNT : NoTwin C n) :
    ∃ F t P2 S2 SR, C.size + 2 = 2 * n + F ∧ excessG C n = numStar C n + t ∧
      2 * (cnt1 C n + numLoud C n) + numStar C n + P2 = numStar C n * numStar C n ∧
      cnt2 C n + S2 = 3 * numStar C n + loudTotal C n ∧
      loudTotal C n + SR = numStar C n + numLoud C n + numStar C n * t ∧
      cnt3 C n ≤ t ∧
      2 * n + t * t + 5 * t + P2 + 2 * S2 + 2 * SR + heavy C n * (F + 5) ≤ F * F + 7 * F + 10 := by
  have hF := count_hF X hZ hI
  have hk := count_hk X
  have hR := count_hR X
  have hT1 := count_hT1 X
  have hT2 := count_hT2 X
  have hT3 := count_hT3 X
  obtain ⟨t, ht⟩ : ∃ t, excessG C n = numStar C n + t := ⟨excessG C n - numStar C n, by omega⟩
  rw [ht, Nat.mul_add] at hR
  have hR' : loudTotal C n ≤ numStar C n + numLoud C n + numStar C n * t := by omega
  refine ⟨C.size + 2 - 2 * n, t, numStar C n * numStar C n - (2 * (cnt1 C n + numLoud C n) + numStar C n),
    3 * numStar C n + loudTotal C n - cnt2 C n, numStar C n + numLoud C n + numStar C n * t - loudTotal C n,
    by omega, ht, by omega, by omega, by omega, by omega, ?_⟩
  exact count_stability n (numStar C n) t (numLoud C n) (cnt1 C n) (cnt2 C n) (cnt3 C n) (cnt4 C n) (loudTotal C n)
    (numSingle C n) (heavy C n) (C.size + 2 - 2 * n) _ _ _ (count_hn X hNT) (by omega) (by omega) (by omega) hT3
    (count_hT4 X) (by omega) (by omega)

/-- stability inequality for a minimum-size circuit for threshold-2 on n >= 3 inputs -/
theorem thr2_stability (n : Nat) (hn : 3 ≤ n) (C : Circ) (hC : C.Computes (thr2P n)) (hZ : C.ZF) (hI : C.InLt n)
    (hmin : ¬ Feasible n (C.size - 1)) :
    ∃ F t P2 S2 SR, C.size + 2 = 2 * n + F ∧ excessG C n = numStar C n + t ∧
      2 * (cnt1 C n + numLoud C n) + numStar C n + P2 = numStar C n * numStar C n ∧
      cnt2 C n + S2 = 3 * numStar C n + loudTotal C n ∧
      loudTotal C n + SR = numStar C n + numLoud C n + numStar C n * t ∧
      cnt3 C n ≤ t ∧
      2 * n + t * t + 5 * t + P2 + 2 * S2 + 2 * SR + heavy C n * (F + 5) ≤ F * F + 7 * F + 10 :=
  thr2_stability_of_ctx n C (ctx_of_minimal n hn C hC hZ hI hmin) hZ hI
    (no_twin_of_minimal (ctx_of_minimal n hn C hC hZ hI hmin) hZ hI hmin)

end Thr2Bound

#print axioms Thr2Bound.count_stability
#print axioms Thr2Bound.thr2_stability_of_ctx
#print axioms Thr2Bound.thr2_stability
