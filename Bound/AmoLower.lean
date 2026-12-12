import Bound.Amo
import Bound.AmoLowerReduce
import Bound.AmoLowerCount

/-!
Theorem 2 of arXiv 2603.28954, following Appendix B.

* `PEncoding` keeps an arbitrary list of distinct input indices. Restricting
  an input removes its index. A single negative occurrence can be eliminated
  by identifying a signed auxiliary literal with the input throughout the
  remaining formula. This also handles positive occurrences of that input.
* `minimum_prime` minimizes clause count, then literal count. Each negative
  input clause can retain just the negative input and one literal true at
  its singleton witness. Primeness therefore already forces binary clauses.
* `regular_bound` counts edges using a cover and a uniform degree bound.
  At a fixed model, select one true literal per residual clause. Their
  opposites, the two reversed endpoints and one original endpoint cover
  every edge. Inside a star of degree at least three, the reversed endpoints
  are unnecessary by `spoke_vars`.
-/
namespace Amo

/-- Lemma 8. Minimize at each induction step before applying Lemma 4. -/
theorem linear_bound {X f} (p : PEncoding X f) (hn : 3 ≤ X.length) :
    min (2 * X.length) (3 * X.length - 6) ≤ f.length := by
  generalize eq : X.length = n at hn ⊢
  induction n using Nat.strongRecOn generalizing X f with
  | ind n ih =>
    obtain ⟨d,pd,md,pr,le⟩ := minimum_prime p
    by_cases h : 4 ≤ X.length
    · rcases regular_or_reduce pd md pr h with reg | ⟨i,hi,g,pg,lg⟩
      · have := reg.size pd.nd
        omega
      have := List.length_erase_of_mem hi
      have := ih (X.erase i).length (by omega) pg rfl (by omega)
      omega
    have := base_three pd md (by omega)
    omega

theorem Lower.mono {n c d} (h : Lower n c) (le : c ≤ d) : Lower n d := by
  obtain ⟨lo,sq⟩ := h
  exact ⟨by omega, Nat.le_trans sq (Nat.mul_le_mul (by omega) (by omega))⟩

theorem Lower.step {n c d} (h : Lower n c) (le : c + 3 ≤ d) : Lower (n+1) d := by
  obtain ⟨lo,sq⟩ := h
  let s := c + 2 - 2 * n
  have inc : s + 1 ≤ d + 2 - 2 * (n+1) := by unfold s; omega
  refine ⟨by omega,Nat.le_trans ?_ (Nat.mul_le_mul inc inc)⟩
  rw [Nat.succ_mul,Nat.mul_succ]
  unfold s
  omega

/-- Lemma 14. The base case uses the linear estimate on seven inputs. -/
theorem generalized_lower {X f} (p : PEncoding X f) (hn : 8 ≤ X.length) :
    Lower X.length f.length := by
  generalize eq : X.length = n at hn ⊢
  induction n using Nat.strongRecOn generalizing X f with
  | ind n ih =>
    obtain ⟨d,pd,md,pr,le⟩ := minimum_prime p
    apply Lower.mono _ le
    rcases regular_or_reduce pd md pr (by omega) with reg | ⟨i,hi,g,pg,lg⟩
    · rw [← eq]
      exact regular_bound pd reg (by omega)
    have len := List.length_erase_of_mem hi
    by_cases h : n = 8
    · have := linear_bound pg (by omega)
      subst n
      rw [h]
      exact Lower.mono (show Lower 8 17 by unfold Lower; decide) (by omega)
    have prev := ih (X.erase i).length (by omega) pg rfl (by omega)
    rw [show n = (X.erase i).length + 1 by omega]
    exact prev.step lg

/-- arXiv 2603.28954 Theorem 2: every encoding of AtMostOne on n >= 8 variables has at least 2n + sqrt(n+1) - 2 clauses
    (in integers: 2n <= c + 2 and n + 1 <= (c + 2 - 2n)^2) -/
theorem amo_lower (n : Nat) (hn : 8 ≤ n) (e : Enc n) :
    2 * n ≤ e.cls.length + 2 ∧ n + 1 ≤ (e.cls.length + 2 - 2 * n) * (e.cls.length + 2 - 2 * n) := by
  have h := generalized_lower (enc_p e) (by simpa)
  rw [List.length_range] at h
  exact h

#print axioms linear_bound
#print axioms generalized_lower
#print axioms amo_lower
end Amo
