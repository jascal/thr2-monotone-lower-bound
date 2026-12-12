import Bound.Amo
import Bound.AmoLowerGraph
namespace Amo

/-- The integer version of the bound for a formula with c clauses. -/
def Lower (n c : Nat) : Prop :=
  2 * n ≤ c + 2 ∧ n + 1 ≤ (c + 2 - 2 * n) * (c + 2 - 2 * n)

theorem square_bound {m n : Nat} (hn : 8 ≤ n) (h : n ≤ (m+3) * max 2 (m+1)) :
    n + 1 ≤ (m+2) * (m+2) := by
  have pos : 1 ≤ m := by
    cases m with
    | zero => simp at h; omega
    | succ => omega
  rw [Nat.max_eq_right (by omega)] at h
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.mul_comm m 2] at *
  omega

/-- Lemma 13. For m residual clauses there is a cover of size at most m+3
    and every degree is at most max 2 (m+1). -/
theorem regular_bound {X f} (p : PEncoding X f) (r : Regular X f) (hn : 8 ≤ X.length) :
    Lower X.length f.length := by
  obtain ⟨i,hi,_⟩ := outside X [] p.nd (by simp; omega)
  obtain ⟨S,hc,hs⟩ := small_cover p r hi
  have h := cover_bound p.nd hc (degree_bound p r)
  rw [hs] at h
  have eq := r.size p.nd
  have sub : f.length + 2 - 2 * X.length = (psi X f).length + 2 := by omega
  unfold Lower
  rw [sub]
  exact ⟨by omega, square_bound hn h⟩

#print axioms regular_bound
end Amo
