import Bound.T2Nested4
import Bound.T2Sharp
/-! Nested threshold-2 gate lists, part 5: a closed-form bound for a two-level table.
    Top level: p parts of q vertices. Every part with more than q' used vertices is itself a multipartite block
    with p' parts of q' vertices (with OR output); everything smaller is built as in the paper (base loop below
    9 wires, near-square grid above).
    `nested_two_level`: if `2n ≤ (p² - p) q²`, `2q ≤ (p'² - p') q'²` and `q < n`, the count is at most
        2n + pq + p (p'q' + 2p' isqrt(q'-1) + 8p' isqrt(isqrt(q'-1)) + 8p' + 2) + 6p.
    The real-number consequence is in `extras/NestedSeparation.lean`. Core Lean only. -/
namespace T2Build
open Thr2 Thr2Bound

def twoTable (n p q p' q' : Nat) : Nat → Bool → Choice := fun m f =>
  if m = n ∧ f = false then .multi (List.replicate p q)
  else if q' < m ∧ m ≤ q ∧ f = true then .multi (List.replicate p' q')
  else if m ≤ 8 then .chain else .grid (dimB m)

theorem getD_rep_le (q : Nat) : ∀ p k, (List.replicate p q).getD k 0 ≤ q
  | 0, _ => by simp
  | p + 1, 0 => by simp [List.replicate_succ]
  | p + 1, k + 1 => by
    rw [List.replicate_succ, List.getD_cons_succ]
    exact getD_rep_le q p k

theorem vlists_rep_le (m p q : Nat) : ∀ Ls ∈ vlists m (List.replicate p q), Ls.length ≤ q := by
  intro Ls hLs
  obtain ⟨h1, _⟩ := List.mem_filter.mp hLs
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp h1
  exact Nat.le_trans (part_length_le m _ k) (getD_rep_le q p k)

theorem mOK_rep (m p q : Nat) (hq : q < m) (hcap : 2 * m ≤ (p * p - p) * (q * q)) :
    mOK m (List.replicate p q) = true := by
  unfold mOK
  rw [Bool.and_eq_true]
  refine ⟨decide_eq_true (by have := cap_rep p q; omega), List.all_eq_true.mpr (fun Ls hLs => ?_)⟩
  exact decide_eq_true (Nat.lt_of_le_of_lt (vlists_rep_le m p q Ls hLs) hq)

/-- sizes up to q' are built as in the paper -/
theorem two_sub (n p q p' q' : Nat) (hq' : q' < n) : ∀ (m : Nat) (f : Bool), m ≤ q' →
    Nc (twoTable n p q p' q') m f = scost m m f := by
  intro m
  induction m using Nat.strongRecOn with
  | _ m ih =>
    intro f hm
    by_cases h1 : m ≤ 1
    · rw [Nc_le_one _ m f h1, scost_le_one m f h1]
    · rw [Nc_step _ m f (by omega)]
      have hch : twoTable n p q p' q' m f = if m ≤ 8 then Choice.chain else Choice.grid (dimB m) := by
        unfold twoTable
        rw [ite_eq_right (by omega : ¬ (m = n ∧ f = false)), ite_eq_right (by omega : ¬ (q' < m ∧ m ≤ q ∧ f = true))]
      rw [hch]
      by_cases h8 : m ≤ 8
      · rw [ite_eq_left h8, scost_small m f (by omega) h8]; rfl
      · rw [ite_eq_right h8]
        obtain ⟨_, ha, hb2, hb, _, _⟩ := dims_spec m (by omega)
        have hg : gOK m (dimB m) = true := by simp [gOK]; omega
        simp only [stepCost]
        rw [ite_eq_left hg, scost_grid m f (by omega)]
        have e : (m + dimB m - 1) / dimB m = dimA m := rfl
        rw [e, ih (dimA m) ha f (by omega), ih (dimB m) hb false (by omega)]

/-- the charge per top-level part beyond twice its size -/
def innerB (p' q' : Nat) : Nat :=
  p' * q' + 2 * (p' * isqrt (q' - 1)) + 8 * (p' * isqrt (isqrt (q' - 1))) + 8 * p' + 2

/-- a part with m ≤ q used vertices costs at most 2m + innerB -/
theorem two_part (n p q p' q' : Nat) (hq : q < n) (hqq : q' < q) (hcap' : 2 * q ≤ (p' * p' - p') * (q' * q'))
    (m : Nat) (hm : m ≤ q) : Nc (twoTable n p q p' q') m true ≤ 2 * m + innerB p' q' := by
  have hp' : 1 ≤ p' := by
    apply Classical.byContradiction
    intro hc
    have : p' = 0 := by omega
    subst this
    simp at hcap'
    omega
  by_cases hsmall : m ≤ q'
  · rw [two_sub n p q p' q' (by omega) m true hsmall]
    have h := R_le2 m
    have e : scost m m true = Rc m := rfl
    rw [e]
    have m1 : isqrt (m - 1) ≤ isqrt (q' - 1) := isqrt_mono (by omega)
    have m2 : isqrt (isqrt (m - 1)) ≤ isqrt (isqrt (q' - 1)) := isqrt_mono m1
    have a1 : isqrt (q' - 1) ≤ p' * isqrt (q' - 1) := Nat.le_mul_of_pos_left _ hp'
    have a2 : isqrt (isqrt (q' - 1)) ≤ p' * isqrt (isqrt (q' - 1)) := Nat.le_mul_of_pos_left _ hp'
    unfold innerB
    omega
  · have hq'1 : 1 ≤ q' := by
      apply Classical.byContradiction
      intro hc
      have : q' = 0 := by omega
      subst this
      simp at hcap'
      omega
    have hm2 : 2 ≤ m := by omega
    have hcapm : 2 * m ≤ (p' * p' - p') * (q' * q') := by omega
    have hok := mOK_rep m p' q' (by omega) hcapm
    rw [Nc_step _ m true hm2]
    have hch : twoTable n p q p' q' m true = Choice.multi (List.replicate p' q') := by
      unfold twoTable
      rw [ite_eq_right (by simp : ¬ (m = n ∧ true = false)), ite_eq_left (⟨by omega, hm, rfl⟩ : q' < m ∧ m ≤ q ∧ true = true)]
    rw [hch]
    simp only [stepCost]
    obtain ⟨hc, hG⟩ := G_le_uniform m p' q' hcapm
    rw [ite_eq_left hok, mcost_arith _ m _ true hc]
    have e : (vlists m (List.replicate p' q')).map (fun Ls => Nc (twoTable n p q p' q') Ls.length true)
        = (vlists m (List.replicate p' q')).map (fun Ls => Rc Ls.length) :=
      List.map_congr_left (fun Ls hLs => two_sub n p q p' q' (by omega) Ls.length true
        (vlists_rep_le m p' q' Ls hLs))
    rw [e]
    unfold G at hG
    unfold innerB
    simp only [ite_true] at *
    have hmin : min ((vlists m (List.replicate p' q')).length - 1) 2 ≤ 2 := Nat.min_le_right _ _
    omega

theorem sum_two_B (V : List (List (List Nat))) (B : Nat) :
    (V.map (fun Ls => 2 * Ls.length + B)).sum = 2 * (V.map List.length).sum + V.length * B := by
  induction V with
  | nil => simp
  | cons Ls V ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rw [ih, Nat.add_mul, Nat.one_mul]; omega

/-- **Two-level nested count.** -/
theorem nested_two_level (n p q p' q' : Nat) (hn : 2 ≤ n) (hq : q < n) (hqq : q' < q)
    (hcap : 2 * n ≤ (p * p - p) * (q * q)) (hcap' : 2 * q ≤ (p' * p' - p') * (q' * q')) :
    Nc (twoTable n p q p' q') n false ≤ 2 * n + p * q + p * innerB p' q' + 6 * p := by
  have hok := mOK_rep n p q hq hcap
  obtain ⟨hc, _⟩ := mOK_spec hok
  rw [Nc_step _ n false hn]
  have hch : twoTable n p q p' q' n false = Choice.multi (List.replicate p q) := by
    unfold twoTable
    rw [ite_eq_left ⟨rfl, rfl⟩]
  rw [hch]
  simp only [stepCost]
  rw [ite_eq_left hok, mcost_arith _ n _ false hc]
  have hV := jcost_total n (List.replicate p q) hc
  have hR := sum_le_sum (fun Ls : List (List Nat) => Nc (twoTable n p q p' q') Ls.length true)
    (fun Ls => 2 * Ls.length + innerB p' q') (vlists n (List.replicate p q))
    (fun Ls hLs => two_part n p q p' q' hq hqq hcap' Ls.length (vlists_rep_le n p q Ls hLs))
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
  have hrB := Nat.mul_le_mul_right (innerB p' q') hr
  have hcc := List.countP_le_length (p := fun Ls : List (List Nat) => decide (2 ≤ Ls.length))
    (l := vlists n (List.replicate p q))
  simp only [Bool.false_eq_true, ite_false] at *
  split <;> omega

theorem t2_nested_two_level (n p q p' q' : Nat) (hn : 3 ≤ n) (hq : q < n) (hqq : q' < q)
    (hcap : 2 * n ≤ (p * p - p) * (q * q)) (hcap' : 2 * q ≤ (p' * p' - p') * (q' * q')) :
    Feasible n (2 * n + p * q + p * innerB p' q' + 6 * p) := by
  obtain ⟨C, h1, h2, h3, h4⟩ := t2_nested_exact (twoTable n p q p' q') n (by omega)
  have := nested_two_level n p q p' q' (by omega) hq hqq hcap hcap'
  exact ⟨C, h1, h2, h3, by omega⟩

end T2Build
