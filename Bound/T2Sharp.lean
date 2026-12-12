import Bound.T2Build9
/-! A sharper closed form for the gate count `G n Q` of `T2Build7` (core Lean).
    `R_le2`: the in-part cost is `Rc m ≤ 2m + 2 isqrt(m-1) + 8 isqrt(isqrt(m-1)) + 2`, i.e. `2m + 2 sqrt m`
    to leading order, where `R_le` of `T2Build9` has `4 isqrt(m-1)` (one grid level is unfolded here and `R_le`
    is used for the rows and columns).
    `G_le_uniform`: for p parts of q vertices with `2n ≤ (p² - p) q²`,
    `G n Q ≤ 2n + pq + 2p isqrt(q-1) + 8p isqrt(isqrt(q-1)) + 8p`.
    The real-number consequence (second-order constant 3 for n^(1/3)) is in `extras/SharpUpper.lean`. -/
namespace T2Build
open Thr2 Thr2Bound

theorem R_le2 (m : Nat) : Rc m ≤ 2 * m + 2 * isqrt (m - 1) + 8 * isqrt (isqrt (m - 1)) + 2 := by
  by_cases h8 : m ≤ 8
  · have : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · obtain ⟨ha2, ham, hb2, hbm, _, _⟩ := dims_spec m (by omega)
    have hab := dims_le m (by omega)
    have e := P_grid m (by omega)
    have r := R_eq m (by omega)
    have ra := R_eq _ ha2
    have rb := R_eq _ hb2
    have la := R_le (dimA m)
    have lb := R_le (dimB m)
    have mono : isqrt (dimA m - 1) ≤ isqrt (dimB m - 1) := isqrt_mono (by omega)
    have hb : dimB m - 1 = isqrt (m - 1) := by unfold dimB; omega
    rw [hb] at mono lb
    have hb' : dimB m = isqrt (m - 1) + 1 := rfl
    omega

theorem sum_sharp (V : List (List (List Nat))) :
    (V.map (fun Ls => 2 * Ls.length + 2 * isqrt (Ls.length - 1) + 8 * isqrt (isqrt (Ls.length - 1)) + 2)).sum
      = 2 * (V.map List.length).sum + 2 * (V.map (fun Ls => isqrt (Ls.length - 1))).sum
        + 8 * (V.map (fun Ls => isqrt (isqrt (Ls.length - 1)))).sum + 2 * V.length := by
  induction V with
  | nil => rfl
  | cons Ls V ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; omega

/-- **Sharper closed form.** -/
theorem G_le_sharp (n : Nat) (Q : List Nat) (hcap : n ≤ cap Q) :
    G n Q ≤ 2 * n + Q.sum + 2 * (Q.map (fun q => isqrt (q - 1))).sum
      + 8 * (Q.map (fun q => isqrt (isqrt (q - 1)))).sum + 8 * Q.length := by
  unfold G
  have hV := jcost_total n Q hcap
  have hR := sum_le_sum (fun Ls : List (List Nat) => Rc Ls.length)
    (fun Ls => 2 * Ls.length + 2 * isqrt (Ls.length - 1) + 8 * isqrt (isqrt (Ls.length - 1)) + 2) (vlists n Q)
    (fun Ls _ => R_le2 _)
  rw [sum_sharp] at hR
  have s1 : ((vlists n Q).map List.length).sum ≤ Q.sum := by
    have := live_sum_le n Q (fun m => m) (fun _ _ h => h)
    simpa using this
  have s2 := live_sum_le n Q (fun m => isqrt (m - 1)) (fun a b h => isqrt_mono (by omega))
  have s3 := live_sum_le n Q (fun m => isqrt (isqrt (m - 1)))
    (fun a b h => isqrt_mono (isqrt_mono (by omega)))
  have hr : (vlists n Q).length ≤ Q.length := by
    unfold vlists
    have := List.length_filter_le (fun Ls : List (List Nat) => !Ls.isEmpty) ((List.range Q.length).map (part n Q))
    simpa using this
  have hc := List.countP_le_length (p := fun Ls : List (List Nat) => decide (2 ≤ Ls.length)) (l := vlists n Q)
  split <;> omega

/-- **Uniform parts, sharper form.** -/
theorem G_le_uniform (n p q : Nat) (hcap : 2 * n ≤ (p * p - p) * (q * q)) :
    n ≤ cap (List.replicate p q) ∧
    G n (List.replicate p q) ≤ 2 * n + p * q + 2 * (p * isqrt (q - 1)) + 8 * (p * isqrt (isqrt (q - 1))) + 8 * p := by
  have hc : n ≤ cap (List.replicate p q) := by have := cap_rep p q; omega
  refine ⟨hc, ?_⟩
  have h := G_le_sharp n (List.replicate p q) hc
  rw [List.sum_replicate_nat, List.map_replicate, List.sum_replicate_nat, List.map_replicate,
    List.sum_replicate_nat, List.length_replicate] at h
  exact h

theorem t2_upper_uniform_sharp (n p q : Nat) (hn : 3 ≤ n) (hcap : 2 * n ≤ (p * p - p) * (q * q)) :
    Feasible n (2 * n + p * q + 2 * (p * isqrt (q - 1)) + 8 * (p * isqrt (isqrt (q - 1))) + 8 * p) := by
  obtain ⟨hc, hG⟩ := G_le_uniform n p q hcap
  obtain ⟨C, h1, h2, h3, h4⟩ := t2_upper_exact n (List.replicate p q) hn hc
  exact ⟨C, h1, h2, h3, by omega⟩

end T2Build
