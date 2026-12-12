import Bound.Grid
import Bound.Closed
import Bound.Growth
import Circuits.Main2
namespace Thr2Bound
open Thr2

/-- padding: removing inputs (setting them to 0) saves two gates each -/
theorem feasible_pad (m n s : Nat) (hn : 2 ≤ n) (hnm : n ≤ m) (h : Feasible m (s + 2 * (m - n))) :
    Feasible n s := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm
  clear hnm
  rw [Nat.add_sub_cancel_left] at h
  induction d with
  | zero => simpa using h
  | succ d ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc] at h
    exact ih (feasible_down (n + d) (s + 2 * d) (by omega) h)

/-- grid bound for every n <= a*a -/
theorem upper_pad_square (n a : Nat) (ha : 9 ≤ a) (hn : 2 ≤ n) (hna : n ≤ a * a) :
    Feasible n (2 * n + 4 * a - 11) := by
  apply feasible_pad (a * a) n _ hn hna
  have h := grid_upper a a ha ha
  rw [Nat.mul_assoc] at h
  exact feasible_mono _ _ _ (by omega) h

private theorem square_cover (n t : Nat) (hn : t * t < n) :
    ∃ a, t < a ∧ (a - 1) * (a - 1) < n ∧ n ≤ a * a := by
  have search (b : Nat) (hb : n ≤ b * b) :
      ∃ a, t < a ∧ (a - 1) * (a - 1) < n ∧ n ≤ a * a := by
    induction b with
    | zero => simp at hb; omega
    | succ b ih =>
      by_cases h : n ≤ b * b
      · exact ih h
      · have ht : t < b + 1 := by
          apply Nat.lt_of_not_ge
          intro he
          exact Nat.not_le_of_lt hn (Nat.le_trans hb (Nat.mul_le_mul he he))
        exact ⟨b + 1, ht, Nat.lt_of_not_ge h, hb⟩
  exact search n (Nat.le_mul_of_pos_right n (by omega))

/-- every n >= 65 sits under a square: a = ceil(sqrt n) >= 9 -/
theorem upper_all (n : Nat) (hn : 65 ≤ n) :
    ∃ a, 9 ≤ a ∧ (a - 1) * (a - 1) < n ∧ n ≤ a * a ∧ Feasible n (2 * n + 4 * a - 11) := by
  obtain ⟨a, ha, hlo, hhi⟩ := square_cover n 8 (by omega)
  exact ⟨a, ha, hlo, hhi, upper_pad_square n a ha (by omega) hhi⟩

/-- the grid with arbitrary sub-circuits, padded down to n <= a*b inputs (s fixed by the equation) -/
theorem feasible_grid_pad (n a b sa sb s : Nat) (ha : 2 ≤ a) (hb : 2 ≤ b) (hn : 2 ≤ n) (hnab : n ≤ a * b)
    (hA : Feasible a sa) (hB : Feasible b sb) (hs : s + a + b = 2 * n + sa + sb + 1) : Feasible n s := by
  apply feasible_pad (a * b) n s hn hnab
  have hrow : a ≤ a * b := Nat.le_mul_of_pos_right _ (by omega)
  have hcol : b ≤ a * b := Nat.le_mul_of_pos_left _ (by omega)
  have h := feasible_grid a b sa sb ha hb hA hB
  rw [Nat.mul_assoc] at h
  exact feasible_mono _ _ _ (by omega) h

/-- two-level bound for every n > 4096: 2n + 2 ceil(sqrt n) + 8 ceil(sqrt(ceil(sqrt n))) - 21 -/
theorem upper_two_level (n : Nat) (hn : 4097 ≤ n) :
    ∃ a c s, (a - 1) * (a - 1) < n ∧ n ≤ a * a ∧ (c - 1) * (c - 1) < a ∧ a ≤ c * c ∧
      s + 21 = 2 * n + 2 * a + 8 * c ∧ Feasible n s := by
  obtain ⟨a, ha, hlo, hhi⟩ := square_cover n 64 (by omega)
  obtain ⟨c, hc, hclo, hchi, hA⟩ := upper_all a ha
  refine ⟨a, c, 2 * n + 2 * a + 8 * c - 21, hlo, hhi, hclo, hchi, by omega, ?_⟩
  exact feasible_grid_pad n a a _ _ _ (by omega) (by omega) (by omega) hhi hA hA (by omega)

/-- summary: the least size k exists and is squeezed between Theorem A and the two-level bound -/
theorem opt_two_sided (n : Nat) (hn : 4097 ≤ n) :
    ∃ k a c, Feasible n k ∧ (∀ j, Feasible n j → k ≤ j) ∧
      (4 * n ≤ 2 * k + 11 ∧ 8 * n + 9 ≤ (2 * k + 11 - 4 * n) * (2 * k + 11 - 4 * n)) ∧
      (a - 1) * (a - 1) < n ∧ n ≤ a * a ∧ (c - 1) * (c - 1) < a ∧ a ≤ c * c ∧
      k + 21 ≤ 2 * n + 2 * a + 8 * c := by
  obtain ⟨a, c, s, hlo, hhi, hclo, hchi, he, hs⟩ := upper_two_level n hn
  obtain ⟨k, hk, hmin⟩ := opt_exists n (by omega)
  have least (j : Nat) (hj : Feasible n j) : k ≤ j :=
    Nat.le_of_not_gt (fun h => hmin j h hj)
  refine ⟨k, a, c, hk, least, thr2_feasible_sq n (by omega) k hk, hlo, hhi, hclo, hchi, ?_⟩
  rw [← he]
  exact Nat.add_le_add_right (least s hs) 21

#print axioms feasible_pad
#print axioms upper_pad_square
#print axioms upper_all
#print axioms feasible_grid_pad
#print axioms upper_two_level
#print axioms opt_two_sided
end Thr2Bound
