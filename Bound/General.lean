import Bound.TwinFree
/-! Theorem A for every circuit, not only minimum ones: if threshold-2 on n >= 3 inputs has a circuit of size at most s, then
    2n <= s + 2 and, writing s + 2 = 2n + F, 2n <= F^2 + 7F + 10. -/
namespace Thr2Bound
open Thr2

theorem size_pos_of_computes {n : Nat} {C : Circ} (hn : 3 ≤ n) (hC : C.Computes (thr2P n)) : 1 ≤ C.size := by
  have hg : ∃ o, o ∈ C.ids := by
    cases h : C.out with
    | inp m => exact absurd h (out_not_inp C n hn hC m)
    | zero =>
      obtain ⟨⟨v, hv⟩, hu⟩ := hC.2 (fun j => decide (j = 0 ∨ j = 1))
      have := (hu v hv).mpr (thr2P_pair n 0 1 (by omega) (by omega) (by omega))
      rw [h] at this
      simp [evalW] at this
    | gate o =>
      obtain ⟨_, _, _, hout⟩ := hC.1
      exact ⟨o, hout o h⟩
  obtain ⟨o, ho⟩ := hg
  exact List.length_pos_of_mem ho

theorem bound_mono {n F F' : Nat} (h : 2 * n ≤ F * F + 7 * F + 10) (hF : F ≤ F') : 2 * n ≤ F' * F' + 7 * F' + 10 := by
  have := Nat.mul_le_mul hF hF
  omega

theorem thr2_feasible_lower (n : Nat) (hn : 3 ≤ n) :
    ∀ s, Feasible n s → 2 * n ≤ s + 2 ∧ ∀ F, s + 2 = 2 * n + F → 2 * n ≤ F * F + 7 * F + 10 := by
  have key : ∀ N s, s < N → Feasible n s → 2 * n ≤ s + 2 ∧ ∀ F, s + 2 = 2 * n + F → 2 * n ≤ F * F + 7 * F + 10 := by
    intro N
    induction N with
    | zero => intro s h; exact absurd h (Nat.not_lt_zero _)
    | succ N ih =>
      intro s hs hF
      obtain ⟨C, hC, hZ, hI, hsz⟩ := hF
      have hpos := size_pos_of_computes hn hC
      by_cases hm : Feasible n (C.size - 1)
      · obtain ⟨h1, h2⟩ := ih (C.size - 1) (by omega) hm
        refine ⟨by omega, fun F hF => ?_⟩
        exact bound_mono (h2 (C.size - 1 + 2 - 2 * n) (by omega)) (by omega)
      · obtain ⟨F0, e, hb⟩ := thr2_size_lower n hn C hC hZ hI hm
        refine ⟨by omega, fun F hF => ?_⟩
        exact bound_mono hb (by omega)
  intro s
  exact key (s + 1) s (Nat.lt_succ_self s)

end Thr2Bound
