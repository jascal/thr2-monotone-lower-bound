import Bound.T2Build7
/-! Part 9: closed-form consequences of the exact count.
    `G n Q ≤ 2n + sum Q + 4 * sum isqrt (Q_k - 1) + 6 * |Q|`, the uniform case (p parts of size q), and the
    explicit sequence n = 2 j^6 with 2n + sqrt(2n) + 10 j^2 + 14 j + 6 gates. -/
namespace T2Build
open Thr2 Thr2Bound

theorem dims_le (m : Nat) (h : 9 ≤ m) : dimA m ≤ dimB m := by
  obtain ⟨_, _, _, _, _, hba⟩ := dims_spec m h
  have h2 := (isqrt_spec (m - 1)).2
  have hb : m ≤ dimB m * dimB m := by unfold dimB; omega
  have : dimA m - 1 < dimB m := Nat.lt_of_mul_lt_mul_left (a := dimB m) (by omega)
  omega

theorem dims_small (m : Nat) (h : 9 ≤ m) : 2 * dimA m + 2 * dimB m ≤ m + 4 := by
  by_cases h17 : 17 ≤ m
  · have hab := dims_le m h
    obtain ⟨h1, h2⟩ := isqrt_spec (m - 1)
    have hb : dimB m = isqrt (m - 1) + 1 := rfl
    generalize isqrt (m - 1) = s at *
    have hs : 4 ≤ s := by
      apply Classical.byContradiction
      intro hc
      have h3 : s + 1 ≤ 4 := by omega
      have := Nat.mul_le_mul h3 h3
      omega
    have := Nat.mul_le_mul_right s hs
    omega
  · have : m = 9 ∨ m = 10 ∨ m = 11 ∨ m = 12 ∨ m = 13 ∨ m = 14 ∨ m = 15 ∨ m = 16 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem P_le (m : Nat) : 2 ≤ m → Pc m ≤ 3 * m - 5 := by
  induction m using Nat.strongRecOn with
  | _ m ih =>
    intro h2
    by_cases h8 : m ≤ 8
    · rw [P_base m h2 h8]; omega
    · obtain ⟨ha2, ham, hb2, hbm, _, _⟩ := dims_spec m (by omega)
      have e := P_grid m (by omega)
      have a := ih _ ham ha2
      have b := ih _ hbm hb2
      have s := dims_small m (by omega)
      omega

theorem R_le (m : Nat) : Rc m ≤ 2 * m + 4 * isqrt (m - 1) := by
  by_cases h8 : m ≤ 8
  · have : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · obtain ⟨ha2, ham, hb2, hbm, _, _⟩ := dims_spec m (by omega)
    have e := P_grid m (by omega)
    have a := P_le _ ha2
    have b := P_le _ hb2
    have hab := dims_le m (by omega)
    have hb : dimB m = isqrt (m - 1) + 1 := rfl
    rw [R_eq m (by omega)]
    omega

theorem isqrt_mono {a b : Nat} (h : a ≤ b) : isqrt a ≤ isqrt b := by
  apply Classical.byContradiction
  intro hc
  have h1 : isqrt b + 1 ≤ isqrt a := by omega
  have := Nat.mul_le_mul h1 h1
  have := (isqrt_spec a).1
  have := (isqrt_spec b).2
  omega

/-! ### sums over lists -/
theorem sum_le_sum {α : Type} (f g : α → Nat) : ∀ l : List α, (∀ a ∈ l, f a ≤ g a) →
    (l.map f).sum ≤ (l.map g).sum
  | [], _ => Nat.le_refl _
  | a :: l, h => by
    have := sum_le_sum f g l (fun b hb => h b (List.mem_cons_of_mem _ hb))
    have := h a List.mem_cons_self
    simp only [List.map_cons, List.sum_cons]; omega

theorem sum_filter_le {α : Type} (f : α → Nat) (q : α → Bool) : ∀ l : List α,
    ((l.filter q).map f).sum ≤ (l.map f).sum
  | [] => Nat.le_refl _
  | a :: l => by
    have := sum_filter_le f q l
    cases hq : q a with
    | true => rw [List.filter_cons_of_pos hq]; simp only [List.map_cons, List.sum_cons]; omega
    | false => rw [List.filter_cons_of_neg (by simp [hq])]; simp only [List.map_cons, List.sum_cons]; omega

theorem sum_range_getD (F : Nat → Nat) : ∀ Q : List Nat,
    ((List.range Q.length).map (fun k => F (Q.getD k 0))).sum = (Q.map F).sum
  | [] => rfl
  | a :: Q => by
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map, List.map_cons,
      List.sum_cons, ← sum_range_getD F Q]
    simp [Function.comp_def]

theorem part_length_le (n : Nat) (Q : List Nat) (k : Nat) : (part n Q k).length ≤ Q.getD k 0 := by
  unfold part
  have := List.length_filter_le (fun L : List Nat => !L.isEmpty)
    ((List.range (Q.getD k 0)).map fun i => (List.range n).filter (fun x => incE (ends Q) x k i))
  simpa using this

/-- a monotone per-part charge summed over live parts is at most its sum over the nominal sizes -/
theorem live_sum_le (n : Nat) (Q : List Nat) (F : Nat → Nat) (hF : ∀ a b, a ≤ b → F a ≤ F b) :
    ((vlists n Q).map (fun Ls => F Ls.length)).sum ≤ (Q.map F).sum := by
  unfold vlists
  refine Nat.le_trans (sum_filter_le _ _ _) ?_
  rw [List.map_map, ← sum_range_getD F Q]
  exact sum_le_sum _ _ _ (fun k _ => hF _ _ (part_length_le n Q k))

theorem sum_two_four (V : List (List (List Nat))) :
    (V.map (fun Ls => 2 * Ls.length + 4 * isqrt (Ls.length - 1))).sum
      = 2 * (V.map List.length).sum + 4 * (V.map (fun Ls => isqrt (Ls.length - 1))).sum := by
  induction V with
  | nil => rfl
  | cons Ls V ih => simp only [List.map_cons, List.sum_cons, ih]; omega

/-- **Closed form.** For n ≥ 3 and part sizes Q with at least n cross-part pairs,
    threshold-2 has a monotone circuit with at most 2n + ΣQ + 4 Σ isqrt(Q_k - 1) + 6 |Q| gates. -/
theorem t2_upper_closed (n : Nat) (Q : List Nat) (hn : 3 ≤ n) (hcap : n ≤ cap Q) :
    Feasible n (2 * n + Q.sum + 4 * (Q.map (fun q => isqrt (q - 1))).sum + 6 * Q.length) := by
  obtain ⟨C, h1, h2, h3, h4⟩ := t2_upper_exact n Q hn hcap
  refine ⟨C, h1, h2, h3, ?_⟩
  rw [h4]
  unfold G
  have hV := jcost_total n Q hcap
  have hR := sum_le_sum (fun Ls : List (List Nat) => Rc Ls.length)
    (fun Ls => 2 * Ls.length + 4 * isqrt (Ls.length - 1)) (vlists n Q) (fun Ls _ => R_le _)
  rw [sum_two_four] at hR
  have s1 : ((vlists n Q).map List.length).sum ≤ Q.sum := by
    have := live_sum_le n Q (fun m => m) (fun _ _ h => h)
    simpa using this
  have s2 := live_sum_le n Q (fun m => isqrt (m - 1)) (fun a b h => isqrt_mono (by omega))
  have hr : (vlists n Q).length ≤ Q.length := by
    unfold vlists
    have := List.length_filter_le (fun Ls : List (List Nat) => !Ls.isEmpty) ((List.range Q.length).map (part n Q))
    simpa using this
  have hc := List.countP_le_length (p := fun Ls : List (List Nat) => decide (2 ≤ Ls.length)) (l := vlists n Q)
  split <;> omega

/-! ### p parts of q vertices -/
theorem cnt_gt (R : Nat) : ∀ p, (List.range p).countP (fun j => decide (R < j)) = p - (R + 1)
  | 0 => by simp
  | p + 1 => by
    rw [List.range_succ, List.countP_append, cnt_gt R p]
    by_cases h : R < p
    · simp [h]; omega
    · simp [h]; omega

theorem pairs_rows (p : Nat) : ∀ R, R ≤ p →
    2 * (List.range (p * R)).countP (fun c => decide (c / p < c % p)) + R * R + R = 2 * (R * p)
  | 0, _ => by simp
  | R + 1, h => by
    have ih := pairs_rows p R (by omega)
    have hp : 0 < p := by omega
    have e : (List.range (p * (R + 1))).countP (fun c => decide (c / p < c % p))
        = (List.range (p * R)).countP (fun c => decide (c / p < c % p)) + (p - (R + 1)) := by
      rw [Nat.mul_succ, List.range_add, List.countP_append, List.countP_map, ← cnt_gt R p]
      congr 1
      apply countP_congr'
      intro j hj
      have hj' : j < p := List.mem_range.mp hj
      simp only [Function.comp_def]
      rw [Nat.mul_add_div hp, Nat.div_eq_of_lt hj', Nat.mul_add_mod, Nat.mod_eq_of_lt hj']
      simp
    rw [e]
    grind

theorem pairs_length (p : Nat) : 2 * (pairs p).length + p = p * p := by
  have h := pairs_rows p p (Nat.le_refl p)
  unfold pairs
  rw [← List.countP_eq_length_filter]
  omega

theorem getD_rep (q : Nat) : ∀ p k, k < p → (List.replicate p q).getD k 0 = q
  | 0, _, h => by omega
  | p + 1, 0, _ => by simp [List.replicate_succ]
  | p + 1, k + 1, h => by
    rw [List.replicate_succ, List.getD_cons_succ]
    exact getD_rep q p k (by omega)

theorem cap_rep (p q : Nat) : 2 * cap (List.replicate p q) = (p * p - p) * (q * q) := by
  unfold cap capL
  rw [List.length_replicate]
  have e : (pairs p).map (fun c => (List.replicate p q).getD (c / p) 0 * (List.replicate p q).getD (c % p) 0)
      = (pairs p).map (fun _ => q * q) := by
    apply List.map_congr_left
    intro c hc
    obtain ⟨h1, h2⟩ := List.mem_filter.mp hc
    have h3 : c / p < c % p := by simpa using h2
    have hp : 0 < p := by
      apply Nat.pos_of_ne_zero
      intro e; rw [e] at h1; simp at h1
    have h4 : c % p < p := Nat.mod_lt _ hp
    rw [getD_rep q p _ (by omega), getD_rep q p _ h4]
  have hl := pairs_length p
  rw [e, List.map_const', List.sum_replicate_nat, ← Nat.mul_assoc]
  congr 1
  omega

/-- **Uniform parts.** If p parts of q vertices span at least n cross pairs (2n ≤ p(p-1)q²), threshold-2
    on n ≥ 3 inputs has a monotone circuit with at most 2n + pq + 4p·isqrt(q-1) + 6p gates. -/
theorem t2_upper_uniform (n p q : Nat) (hn : 3 ≤ n) (hcap : 2 * n ≤ (p * p - p) * (q * q)) :
    Feasible n (2 * n + p * q + 4 * (p * isqrt (q - 1)) + 6 * p) := by
  have h := t2_upper_closed n (List.replicate p q) hn (by have := cap_rep p q; omega)
  rw [List.sum_replicate_nat, List.map_replicate, List.sum_replicate_nat, List.length_replicate] at h
  exact h

/-- **Explicit sequence.** n = 2 j⁶ (so sqrt(2n) = 2 j³): at most 2n + sqrt(2n) + 10 j² + 14 j + 6 gates. -/
theorem t2_upper_sixth (j : Nat) (hj : 2 ≤ j) :
    Feasible (2 * j ^ 6) (4 * j ^ 6 + 2 * j ^ 3 + 10 * j ^ 2 + 14 * j + 6) := by
  have hn : 3 ≤ 2 * j ^ 6 := by
    have : 2 ^ 6 ≤ j ^ 6 := Nat.pow_le_pow_left hj 6
    omega
  have hcap : 2 * (2 * j ^ 6) ≤ ((j + 1) * (j + 1) - (j + 1)) * ((2 * j ^ 2) * (2 * j ^ 2)) := by
    have e : (j + 1) * (j + 1) - (j + 1) = j * j + j := by grind
    rw [e]; grind
  obtain ⟨C, h1, h2, h3, h4⟩ := t2_upper_uniform (2 * j ^ 6) (j + 1) (2 * j ^ 2) hn hcap
  refine ⟨C, h1, h2, h3, Nat.le_trans h4 ?_⟩
  have hs : isqrt (2 * j ^ 2 - 1) ≤ 2 * j := by
    apply Classical.byContradiction
    intro hc
    have h5 : 2 * j + 1 ≤ isqrt (2 * j ^ 2 - 1) := by omega
    have h6 := Nat.mul_le_mul h5 h5
    have h7 := (isqrt_spec (2 * j ^ 2 - 1)).1
    have h8 : (2 * j + 1) * (2 * j + 1) = 4 * j ^ 2 + 4 * j + 1 := by grind
    omega
  have h9 : (j + 1) * isqrt (2 * j ^ 2 - 1) ≤ (j + 1) * (2 * j) := Nat.mul_le_mul_left _ hs
  have e : 2 * (2 * j ^ 6) + (j + 1) * (2 * j ^ 2) + 4 * ((j + 1) * (2 * j)) + 6 * (j + 1)
      = 4 * j ^ 6 + 2 * j ^ 3 + 10 * j ^ 2 + 14 * j + 6 := by grind
  omega

#print axioms t2_upper_closed
#print axioms t2_upper_uniform
#print axioms t2_upper_sixth
end T2Build
