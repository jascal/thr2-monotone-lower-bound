import Bound.T2Nested5
/-! Nested threshold-2 gate lists, part 6: a closed-form bound for a three-level table (core Lean only).
    Top level: p parts of q vertices.  Every part with more than q1 used vertices is a multipartite block with
    p1 parts of q1 vertices (with OR output); below that the table is the two-level table of
    `Bound/T2Nested5.lean` with parameters (p2, q2): parts with more than q2 used vertices are multipartite
    again, everything smaller is built as in the paper.
    `nested_three_level`: if `2n ≤ (p² - p) q²`, `2q ≤ (p1² - p1) q1²`, `2 q1 ≤ (p2² - p2) q2²` and
    `q2 < q1 < q < n`, the count is at most `2n + pq + p (p1 q1 + p1 innerB(p2, q2) + 6 p1 + 2) + 6p`.
    The real-number consequence is in `extras/NestedOrSecondOrder.lean`. -/
namespace T2Build
open Thr2 Thr2Bound

def threeTable (n p q p1 q1 p2 q2 : Nat) : Nat → Bool → Choice := fun m f =>
  if m = n ∧ f = false then .multi (List.replicate p q)
  else if q1 < m ∧ m ≤ q ∧ f = true then .multi (List.replicate p1 q1)
  else twoTable n p q1 p2 q2 m f

/-- sizes up to q1 are built by the two-level table -/
theorem three_sub (n p q p1 q1 p2 q2 : Nat) (hq1 : q1 < n) : ∀ (m : Nat) (f : Bool), m ≤ q1 →
    Nc (threeTable n p q p1 q1 p2 q2) m f = Nc (twoTable n p q1 p2 q2) m f := by
  intro m
  induction m using Nat.strongRecOn with
  | _ m ih =>
    intro f hm
    by_cases h1 : m ≤ 1
    · rw [Nc_le_one _ m f h1, Nc_le_one _ m f h1]
    · rw [Nc_step _ m f (by omega), Nc_step _ m f (by omega)]
      have hch : threeTable n p q p1 q1 p2 q2 m f = twoTable n p q1 p2 q2 m f := by
        unfold threeTable
        rw [ite_eq_right (by omega : ¬ (m = n ∧ f = false)), ite_eq_right (by omega : ¬ (q1 < m ∧ m ≤ q ∧ f = true))]
      rw [hch]
      exact stepCost_congr _ _ _ m f (fun j g hj => ih j hj g (by omega)) (by omega)

/-- the charge per top-level part beyond twice its size -/
def midB (p1 q1 p2 q2 : Nat) : Nat := p1 * q1 + p1 * innerB p2 q2 + 6 * p1 + 2

/-- a part with m ≤ q used vertices costs at most 2m + midB -/
theorem three_part (n p q p1 q1 p2 q2 : Nat) (hq : q < n) (hq1 : q1 < q) (hq2 : q2 < q1)
    (hcap1 : 2 * q ≤ (p1 * p1 - p1) * (q1 * q1)) (hcap2 : 2 * q1 ≤ (p2 * p2 - p2) * (q2 * q2))
    (m : Nat) (hm : m ≤ q) : Nc (threeTable n p q p1 q1 p2 q2) m true ≤ 2 * m + midB p1 q1 p2 q2 := by
  have hp1 : 1 ≤ p1 := by
    apply Classical.byContradiction
    intro hc
    have : p1 = 0 := by omega
    subst this
    simp at hcap1
    omega
  by_cases hsmall : m ≤ q1
  · rw [three_sub n p q p1 q1 p2 q2 (by omega) m true hsmall]
    have h := two_part n p q1 p2 q2 (by omega) hq2 hcap2 m hsmall
    have a1 : innerB p2 q2 ≤ p1 * innerB p2 q2 := Nat.le_mul_of_pos_left _ hp1
    unfold midB
    omega
  · have hm2 : 2 ≤ m := by omega
    have hcapm : 2 * m ≤ (p1 * p1 - p1) * (q1 * q1) := by omega
    have hok := mOK_rep m p1 q1 (by omega) hcapm
    obtain ⟨hc, _⟩ := mOK_spec hok
    rw [Nc_step _ m true hm2]
    have hch : threeTable n p q p1 q1 p2 q2 m true = Choice.multi (List.replicate p1 q1) := by
      unfold threeTable
      rw [ite_eq_right (by simp : ¬ (m = n ∧ true = false)), ite_eq_left (⟨by omega, hm, rfl⟩ : q1 < m ∧ m ≤ q ∧ true = true)]
    rw [hch]
    simp only [stepCost]
    rw [ite_eq_left hok, mcost_arith _ m _ true hc]
    have hV := jcost_total m (List.replicate p1 q1) hc
    have hR := sum_le_sum (fun Ls : List (List Nat) => Nc (threeTable n p q p1 q1 p2 q2) Ls.length true)
      (fun Ls => 2 * Ls.length + innerB p2 q2) (vlists m (List.replicate p1 q1))
      (fun Ls hLs => by
        have hle := vlists_rep_le m p1 q1 Ls hLs
        show Nc (threeTable n p q p1 q1 p2 q2) Ls.length true ≤ 2 * Ls.length + innerB p2 q2
        rw [three_sub n p q p1 q1 p2 q2 (by omega) Ls.length true hle]
        exact two_part n p q1 p2 q2 (by omega) hq2 hcap2 Ls.length hle)
    rw [sum_two_B] at hR
    have s1 : ((vlists m (List.replicate p1 q1)).map List.length).sum ≤ p1 * q1 := by
      have := live_sum_le m (List.replicate p1 q1) (fun m => m) (fun _ _ h => h)
      simp only [List.map_id'] at this
      rw [List.sum_replicate_nat] at this
      exact this
    have hr : (vlists m (List.replicate p1 q1)).length ≤ p1 := by
      unfold vlists
      have := List.length_filter_le (fun Ls : List (List Nat) => !Ls.isEmpty)
        ((List.range (List.replicate p1 q1).length).map (part m (List.replicate p1 q1)))
      simpa using this
    have hrB := Nat.mul_le_mul_right (innerB p2 q2) hr
    have hcc := List.countP_le_length (p := fun Ls : List (List Nat) => decide (2 ≤ Ls.length))
      (l := vlists m (List.replicate p1 q1))
    have e2 : (if true = true then min ((vlists m (List.replicate p1 q1)).length - 1) 2 else 0)
        = min ((vlists m (List.replicate p1 q1)).length - 1) 2 := rfl
    rw [e2]
    have hmin : min ((vlists m (List.replicate p1 q1)).length - 1) 2 ≤ 2 := Nat.min_le_right _ _
    unfold midB
    split <;> omega

/-- **Three-level nested count.** -/
theorem nested_three_level (n p q p1 q1 p2 q2 : Nat) (hn : 2 ≤ n) (hq : q < n) (hq1 : q1 < q) (hq2 : q2 < q1)
    (hcap : 2 * n ≤ (p * p - p) * (q * q)) (hcap1 : 2 * q ≤ (p1 * p1 - p1) * (q1 * q1))
    (hcap2 : 2 * q1 ≤ (p2 * p2 - p2) * (q2 * q2)) :
    Nc (threeTable n p q p1 q1 p2 q2) n false ≤ 2 * n + p * q + p * midB p1 q1 p2 q2 + 6 * p := by
  have hok := mOK_rep n p q hq hcap
  obtain ⟨hc, _⟩ := mOK_spec hok
  rw [Nc_step _ n false hn]
  have hch : threeTable n p q p1 q1 p2 q2 n false = Choice.multi (List.replicate p q) := by
    unfold threeTable
    rw [ite_eq_left ⟨rfl, rfl⟩]
  rw [hch]
  simp only [stepCost]
  rw [ite_eq_left hok, mcost_arith _ n _ false hc]
  have hV := jcost_total n (List.replicate p q) hc
  have hR := sum_le_sum (fun Ls : List (List Nat) => Nc (threeTable n p q p1 q1 p2 q2) Ls.length true)
    (fun Ls => 2 * Ls.length + midB p1 q1 p2 q2) (vlists n (List.replicate p q))
    (fun Ls hLs => three_part n p q p1 q1 p2 q2 hq hq1 hq2 hcap1 hcap2 Ls.length (vlists_rep_le n p q Ls hLs))
  rw [sum_two_B] at hR
  have s1 : ((vlists n (List.replicate p q)).map List.length).sum ≤ p * q := by
    have := live_sum_le n (List.replicate p q) (fun m => m) (fun _ _ h => h)
    simp only [List.map_id'] at this
    rw [List.sum_replicate_nat] at this
    exact this
  have hr : (vlists n (List.replicate p q)).length ≤ p := by
    unfold vlists
    have := List.length_filter_le (fun Ls : List (List Nat) => !Ls.isEmpty)
      ((List.range (List.replicate p q).length).map (part n (List.replicate p q)))
    simpa using this
  have hrB := Nat.mul_le_mul_right (midB p1 q1 p2 q2) hr
  have hcc := List.countP_le_length (p := fun Ls : List (List Nat) => decide (2 ≤ Ls.length))
    (l := vlists n (List.replicate p q))
  simp only [Bool.false_eq_true, ite_false] at *
  split <;> omega

end T2Build
