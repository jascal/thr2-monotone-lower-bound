import Bound.GraphFunctions
namespace Thr2Bound
open Thr2

/-- clique transfer: vertices 0..m-1 form a clique, every later vertex has a neighbour among the smaller ones
    (so the graph is built from the clique by adding vertices that each touch the part already built) -/
theorem clique_transfer (adj : Nat → Nat → Prop) (hsym : ∀ a b, adj a b → adj b a)
    (m N s : Nat) (hm : 2 ≤ m) (hmN : m ≤ N)
    (hcl : ∀ a b, a < m → b < m → a ≠ b → adj a b)
    (hconn : ∀ v, m ≤ v → v < N → ∃ u, u < v ∧ adj v u)
    (h : GFeasible adj N s) : N - m ≤ s ∧ Feasible m (s - (N - m)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmN
  clear hmN
  induction d generalizing s with
  | zero =>
    have he : gP adj m = thr2P m := by
      funext x
      apply propext
      constructor
      · rintro ⟨a, b, ha, hb, hab, _, hx⟩
        exact ⟨a, b, ha, hb, hab, hx⟩
      · rintro ⟨a, b, ha, hb, hab, hx⟩
        exact ⟨a, b, ha, hb, hab, hcl a b ha hb hab, hx⟩
    rw [Nat.add_zero, Nat.sub_self, Nat.sub_zero]
    refine ⟨Nat.zero_le _, ?_⟩
    rw [Nat.add_zero, GFeasible, he] at h
    exact h
  | succ d ih =>
    have hrel := hconn (m + d) (by omega) (by omega)
    have hne : ∃ a b, a < m + d ∧ b < m + d ∧ a ≠ b ∧ adj a b :=
      ⟨0, 1, by omega, by omega, by decide, hcl 0 1 (by omega) hm (by decide)⟩
    obtain ⟨hs, h'⟩ := gfeasible_down_last adj hsym (m + d) s hrel hne h
    obtain ⟨hd, hf⟩ := ih (s - 1) (fun v hv hv' => hconn v hv (by omega)) h'
    refine ⟨by omega, ?_⟩
    rw [show s - (m + d.succ - m) = s - 1 - (m + d - m) by omega]
    exact hf

theorem clique_transfer_lower (adj : Nat → Nat → Prop) (hsym : ∀ a b, adj a b → adj b a)
    (m N s : Nat) (hm : 3 ≤ m) (hmN : m ≤ N)
    (hcl : ∀ a b, a < m → b < m → a ≠ b → adj a b)
    (hconn : ∀ v, m ≤ v → v < N → ∃ u, u < v ∧ adj v u)
    (h : GFeasible adj N s) :
    N - m ≤ s ∧ 4 * m ≤ 2 * (s - (N - m)) + 11 ∧
      8 * m + 9 ≤ (2 * (s - (N - m)) + 11 - 4 * m) * (2 * (s - (N - m)) + 11 - 4 * m) := by
  obtain ⟨hs, hf⟩ := clique_transfer adj hsym m N s (by omega) hmN hcl hconn h
  exact ⟨hs, thr2_feasible_sq m hm (s - (N - m)) hf⟩

#print axioms clique_transfer
#print axioms clique_transfer_lower

end Thr2Bound
