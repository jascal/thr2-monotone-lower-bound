import Bound.CountC
import Bound.CountF
import Bound.Count
/-! Assembly.  `thr2_size_lower_of_ctx`: the bound for every circuit that computes threshold-2 on n >= 3 inputs, has no dead gate
    (M1) and satisfies `NoTwin` (no normal atom has a single AND gate as its only terminal; a consequence of M3 and M4).
    `thr2_size_lower_cond`: the same for a minimum-size circuit, still assuming `NoTwin`. -/
namespace Thr2Bound
open Thr2

theorem thr2_size_lower_of_ctx (n : Nat) (C : Circ) (X : Ctx n C) (hZ : C.ZF) (hI : C.InLt n) (hNT : NoTwin C n) :
    ∃ F, C.size + 2 = 2 * n + F ∧ 2 * n ≤ F * F + 7 * F + 10 := by
  have hF := count_hF X hZ hI
  have hk := count_hk X
  have hR := count_hR X
  refine ⟨C.size + 2 - 2 * n, by omega, ?_⟩
  obtain ⟨t, ht⟩ : ∃ t, excessG C n = numStar C n + t := ⟨excessG C n - numStar C n, by omega⟩
  rw [ht, Nat.mul_add] at hR
  refine count_final n (numStar C n) 0 t (numLoud C n) (cnt1 C n) (cnt2 C n) (cnt3 C n) (cnt4 C n) (loudTotal C n)
    (numSingle C n) (heavy C n) (C.size + 2 - 2 * n) (count_hn X hNT) (count_hT1 X) (count_hT2 X) ?_ (count_hT3 X)
    (count_hT4 X) (by omega) (by omega)
  simp only [Nat.mul_zero, Nat.add_zero]
  omega

/-- minimality fact M1 for a minimum-size circuit, as the context of the proof -/
theorem ctx_of_minimal (n : Nat) (hn : 3 ≤ n) (C : Circ) (hC : C.Computes (thr2P n)) (hZ : C.ZF) (hI : C.InLt n)
    (hmin : ¬ Feasible n (C.size - 1)) : Ctx n C := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  refine ⟨hn, hC, fun k hk => ?_⟩
  rcases no_dead_gate m C hC hZ hI hmin k hk with h | ⟨id, hid, _, hr⟩
  · exact Or.inl h
  · exact Or.inr ⟨id, hid, hr⟩

/-- Theorem A for a minimum-size circuit, conditional on `NoTwin` -/
theorem thr2_size_lower_cond (n : Nat) (hn : 3 ≤ n) (C : Circ) (hC : C.Computes (thr2P n)) (hZ : C.ZF) (hI : C.InLt n)
    (hmin : ¬ Feasible n (C.size - 1)) (hNT : NoTwin C n) :
    ∃ F, C.size + 2 = 2 * n + F ∧ 2 * n ≤ F * F + 7 * F + 10 :=
  thr2_size_lower_of_ctx n C (ctx_of_minimal n hn C hC hZ hI hmin) hZ hI hNT

end Thr2Bound
