import Bound.T2NestedOr
import Bound.T2Nested5
import Bound.Closed
/-! Two general facts about the gate count `NcO` of `Bound/T2NestedOr.lean` (core Lean only).
    `t2_nestedO_exact_flag`: for every choice table, every `n ≥ 2` and BOTH values of the OR flag there is a
    constant-free monotone circuit computing threshold-2 on `n` inputs with exactly `NcO ch n f` gates (with
    `f = true` the block also carries the OR of its inputs, the threshold-2 wire is still there).  So every
    lower bound for threshold-2 circuits applies to `NcO ch n true` as well (`t2_nestedO_flag`).
    `NcO_le_Nc`: for every table the count with the one-gate OR step is at most the count `Nc` of
    `Bound/T2Nested3.lean`, at every size and flag.
    Used by `extras/NestedOrSecondOrder.lean`. -/
namespace T2Build
open Thr2 Thr2Bound

theorem t2_nestedO_exact_flag (ch : Nat → Bool → Choice) (n : Nat) (f : Bool) (hn : 2 ≤ n) :
    ∃ C : Circ, C.Computes (thr2P n) ∧ C.ZF ∧ C.InLt n ∧ C.size = NcO ch n f := by
  have hne : List.range n ≠ [] := by
    intro h
    have := congrArg List.length h
    simp at this
    omega
  obtain ⟨e, lw, s, vw, _⟩ := NBO_spec n ch n f (List.range n) [] hne (by intro b hb; simpa using hb)
  rw [List.length_range] at s e
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (s.trans (by simpa using hn))
  obtain ⟨c1, c2, c3, c4⟩ := toCirc_spec (out := w) (e.sc trivial) (lw w hw)
  refine ⟨_, ?_, c2, c3, ?_⟩
  · have hP : (fun x => wv n x (NBO n ch n f (List.range n) []).2 w = true) = thr2P n := by
      funext x
      apply propext
      have := vw x
      rw [hw] at this
      have this' : wv n x (NBO n ch n f (List.range n) []).2 w
          = decide (2 ≤ List.countP (wv n x []) (List.range n)) := this
      rw [this', wv_nil, decide_eq_true_eq, cnt2]
    rw [hP] at c1
    exact c1
  · rw [c4, e.len]; simp [NcO]

theorem t2_nestedO_flag (ch : Nat → Bool → Choice) (n : Nat) (f : Bool) (hn : 3 ≤ n) :
    Feasible n (NcO ch n f) := by
  obtain ⟨C, h1, h2, h3, h4⟩ := t2_nestedO_exact_flag ch n f (by omega)
  exact ⟨C, h1, h2, h3, by omega⟩

/-- every circuit lower bound, in the squared form of `thr2_feasible_sq`, for the count with either flag -/
theorem NcO_lower_sq (ch : Nat → Bool → Choice) (n : Nat) (f : Bool) (hn : 3 ≤ n) :
    4 * n ≤ 2 * NcO ch n f + 11 ∧
      8 * n + 9 ≤ (2 * NcO ch n f + 11 - 4 * n) * (2 * NcO ch n f + 11 - 4 * n) :=
  thr2_feasible_sq n hn _ (t2_nestedO_flag ch n f hn)

theorem mcost_mono (cst cst' : Nat → Nat) (m : Nat) (Q : List Nat) (f : Bool) (h : ∀ j, cst j ≤ cst' j) :
    mcost cst m Q f ≤ mcost cst' m Q f := by
  unfold mcost
  have := sum_le_sum (fun Ls : List (List Nat) => cst Ls.length) (fun Ls => cst' Ls.length) (vlists m Q)
    (fun Ls _ => h _)
  omega

theorem mcostO_le (cst cst' : Nat → Nat) (m : Nat) (Q : List Nat) (f : Bool) (h : ∀ j, cst j ≤ cst' j) :
    mcostO cst m Q f ≤ mcost cst' m Q f := by
  unfold mcostO
  by_cases hc : (f && decide (3 ≤ (vlists m Q).length)) = true
  · rw [ite_eq_left hc]
    have h' : f = true ∧ 3 ≤ (vlists m Q).length := by simpa using hc
    obtain ⟨hf, h3⟩ := h'
    subst hf
    have h0 := mcost_mono cst cst' m Q false h
    have e : mcost cst' m Q false + 1 ≤ mcost cst' m Q true := by
      unfold mcost
      have e1 : (if false = true then min ((vlists m Q).length - 1) 2 else 0) = 0 := rfl
      have e2 : (if true = true then min ((vlists m Q).length - 1) 2 else 0)
          = min ((vlists m Q).length - 1) 2 := rfl
      rw [e1, e2]
      omega
    omega
  · rw [ite_eq_right hc]
    exact mcost_mono cst cst' m Q f h

theorem stepCostO_le (cst cst' : Nat → Bool → Nat) (c : Choice) (m : Nat) (f : Bool)
    (h : ∀ j g, cst j g ≤ cst' j g) : stepCostO cst c m f ≤ stepCost cst' c m f := by
  cases c with
  | chain => exact Nat.le_refl _
  | peel =>
    simp only [stepCostO, stepCost]
    have := h (m - 1) true
    omega
  | grid k =>
    simp only [stepCostO, stepCost]
    by_cases hg : gOK m k = true
    · rw [ite_eq_left hg, ite_eq_left hg]
      have h1 := h ((m + k - 1) / k) f
      have h2 := h k false
      omega
    · rw [ite_eq_right hg, ite_eq_right hg]
      exact Nat.le_refl _
  | multi Q =>
    simp only [stepCostO, stepCost]
    by_cases hg : mOK m Q = true
    · rw [ite_eq_left hg, ite_eq_left hg]
      exact mcostO_le (fun j => cst j true) (fun j => cst' j true) m Q f (fun j => h j true)
    · rw [ite_eq_right hg, ite_eq_right hg]
      exact Nat.le_refl _

/-- **The one-gate OR step never costs gates**: `NcO ch m f ≤ Nc ch m f` for every table, size and flag. -/
theorem NcO_le_Nc (ch : Nat → Bool → Choice) : ∀ (m : Nat) (f : Bool), NcO ch m f ≤ Nc ch m f := by
  intro m
  induction m using Nat.strongRecOn with
  | _ m ih =>
    intro f
    by_cases h1 : m ≤ 1
    · rw [NcO_le_one _ m f h1]
      exact Nat.zero_le _
    · rw [NcO_step _ m f (by omega), Nc_step _ m f (by omega)]
      have e := stepCostO_congr (NcO ch) (fun j g => if j < m then NcO ch j g else Nc ch j g) (ch m f) m f
        (fun j g hj => by simp [hj]) (by omega)
      rw [e]
      apply stepCostO_le
      intro j g
      by_cases hj : j < m
      · simp only [ite_eq_left hj]
        exact ih j hj g
      · simp only [ite_eq_right hj]
        exact Nat.le_refl _

end T2Build
