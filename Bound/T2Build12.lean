import Bound.T2Build10
import Bound.T2Build11
/-! Part 12: the literal parameters of arXiv 2603.28954 App. A.2 (p = r + 1 parts of q vertices with
    r⁶ ≥ n and q⁶ ≥ 8n²), and the side conditions that make the natural-number formula `G` the integer one. -/
namespace T2Build
open Thr2 Thr2Bound

/-- capacity of the literal parameters: r⁶ ≥ n and q⁶ ≥ 8n² give (r+1) r q² ≥ 2n -/
theorem cap_paper (n r q : Nat) (h1 : n ≤ r ^ 6) (h2 : 8 * n ^ 2 ≤ q ^ 6) :
    2 * n ≤ ((r + 1) * (r + 1) - (r + 1)) * (q * q) := by
  have e : (r + 1) * (r + 1) - (r + 1) = r * r + r := by grind
  rw [e]
  have key : 2 * n ≤ (r * r) * (q * q) := by
    apply Classical.byContradiction
    intro hc
    have hlt : (r * r) * (q * q) < 2 * n := by omega
    have h3 : ((r * r) * (q * q)) ^ 3 < (2 * n) ^ 3 := Nat.pow_lt_pow_left hlt (by omega)
    have h4 := Nat.mul_le_mul h1 h2
    have e1 : ((r * r) * (q * q)) ^ 3 = r ^ 6 * q ^ 6 := by grind
    have e2 : (2 * n) ^ 3 = n * (8 * n ^ 2) := by grind
    omega
  have : (r * r) * (q * q) ≤ (r * r + r) * (q * q) := Nat.mul_le_mul_right _ (by omega)
  omega

/-- **Literal parameters, exact count.** -/
theorem t2_upper_paper_exact (n r q : Nat) (hn : 3 ≤ n) (h1 : n ≤ r ^ 6) (h2 : 8 * n ^ 2 ≤ q ^ 6) :
    ∃ C : Circ, C.Computes (thr2P n) ∧ C.ZF ∧ C.InLt n ∧ C.size = G n (List.replicate (r + 1) q) :=
  t2_upper_exact n _ hn (by have := cap_rep (r + 1) q; have := cap_paper n r q h1 h2; omega)

/-- **Literal parameters, closed form.** 2n + (r+1) q + 4 (r+1) isqrt(q-1) + 6 (r+1) gates. -/
theorem t2_upper_paper (n r q : Nat) (hn : 3 ≤ n) (h1 : n ≤ r ^ 6) (h2 : 8 * n ^ 2 ≤ q ^ 6) :
    Feasible n (2 * n + (r + 1) * q + 4 * ((r + 1) * isqrt (q - 1)) + 6 * (r + 1)) :=
  t2_upper_uniform n (r + 1) q hn (cap_paper n r q h1 h2)

/-- the two truncated subtractions in `G` are exact: V ≤ 2n and h ≥ 1 -/
theorem G_side (n : Nat) (Q : List Nat) (hn : 2 ≤ n) (hcap : n ≤ cap Q) :
    ((vlists n Q).map List.length).sum ≤ 2 * n ∧
    1 ≤ (vlists n Q).countP (fun Ls => decide (2 ≤ Ls.length)) + (if 3 ≤ (vlists n Q).length then 1 else 0) := by
  refine ⟨by have := jcost_total n Q hcap; omega, ?_⟩
  obtain ⟨_, _, nh, vh⟩ := build_hits n Q
  rw [← nh]
  apply List.length_pos_iff.mpr
  intro h0
  have h1 := vh (fun _ => true)
  rw [h0] at h1
  have h2 : sem n Q (fun _ => true) = true :=
    (sem_thr2 n Q hcap _).mpr ⟨0, 1, by omega, by omega, by omega, rfl, rfl⟩
  rw [h2] at h1
  simp at h1

#print axioms t2_upper_paper_exact
#print axioms t2_upper_paper
#print axioms G_side
end T2Build
