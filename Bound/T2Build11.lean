import Bound.T2Build7
/-! Part 11: the used part sizes m[k] in closed form (LEAN_READY.md, "Equivalently ..."), so that the count
    `G n Q` is pure arithmetic: `G n Q = Garith n Q`. -/
namespace T2Build
open Thr2 Thr2Bound

/-- number of inputs (among the first n) placed in block c: min(C_c, max(0, n - H_c)) -/
def hOf (Q : List Nat) (p : Nat) : List Nat → Nat → Nat → Nat
  | [], _, _ => 0
  | d :: B, n, c =>
    if d = c then min (Q.getD (d / p) 0 * Q.getD (d % p) 0) n
    else hOf Q p B (n - Q.getD (d / p) 0 * Q.getD (d % p) 0) c

theorem hOf_le (Q : List Nat) (p : Nat) : ∀ (B : List Nat) (n c : Nat),
    hOf Q p B n c ≤ Q.getD (c / p) 0 * Q.getD (c % p) 0
  | [], _, _ => Nat.zero_le _
  | d :: B, n, c => by
    unfold hOf
    by_cases e : d = c
    · subst e; rw [ite_eq_left rfl]; exact Nat.min_le_left _ _
    · rw [ite_eq_right e]; exact hOf_le Q p B _ c

theorem loc_char (Q : List Nat) (p : Nat) : ∀ (B : List Nat), B.Nodup → ∀ (n c i j : Nat),
    (∃ t, t < n ∧ locate Q p B t = some (c, i, j)) ↔
      (c ∈ B ∧ j < Q.getD (c % p) 0 ∧ i * Q.getD (c % p) 0 + j < hOf Q p B n c)
  | [], _, n, c, i, j => by simp [locate]
  | d :: B, hnd, n, c, i, j => by
    obtain ⟨hd, hB⟩ := List.nodup_cons.mp hnd
    have ih := loc_char Q p B hB
    constructor
    · rintro ⟨t, ht, hl⟩
      unfold locate at hl
      by_cases hx : t < Q.getD (d / p) 0 * Q.getD (d % p) 0
      · rw [ite_eq_left hx] at hl
        have e := Option.some.inj hl
        have e0 : d = c := (Prod.mk.inj e).1
        have e1 : t / Q.getD (d % p) 0 = i := (Prod.mk.inj (Prod.mk.inj e).2).1
        have e2 : t % Q.getD (d % p) 0 = j := (Prod.mk.inj (Prod.mk.inj e).2).2
        subst e0
        have hpos : 0 < Q.getD (d % p) 0 := by
          apply Nat.pos_of_ne_zero
          intro e; rw [e] at hx; simp at hx
        have hdm := Nat.div_add_mod t (Q.getD (d % p) 0)
        rw [e1, e2] at hdm
        refine ⟨List.mem_cons_self, by rw [← e2]; exact Nat.mod_lt _ hpos, ?_⟩
        unfold hOf
        rw [ite_eq_left rfl, Nat.mul_comm i, hdm]
        exact Nat.lt_min.mpr ⟨hx, ht⟩
      · rw [ite_eq_right hx] at hl
        obtain ⟨hc, hj, hlt⟩ := (ih (n - Q.getD (d / p) 0 * Q.getD (d % p) 0) c i j).mp
          ⟨t - Q.getD (d / p) 0 * Q.getD (d % p) 0, by omega, hl⟩
        have hne : ¬ d = c := fun e => hd (e ▸ hc)
        refine ⟨List.mem_cons_of_mem _ hc, hj, ?_⟩
        unfold hOf
        rw [ite_eq_right hne]; exact hlt
    · rintro ⟨hc, hj, hlt⟩
      unfold hOf at hlt
      by_cases e : d = c
      · subst e
        rw [ite_eq_left rfl] at hlt
        obtain ⟨h1, h2⟩ := Nat.lt_min.mp hlt
        refine ⟨i * Q.getD (d % p) 0 + j, h2, ?_⟩
        unfold locate
        rw [ite_eq_left h1]
        have a1 : (i * Q.getD (d % p) 0 + j) / Q.getD (d % p) 0 = i := by
          rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hj]; rfl
        have a2 : (i * Q.getD (d % p) 0 + j) % Q.getD (d % p) 0 = j := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
        rw [a1, a2]
      · rw [ite_eq_right e] at hlt
        have hc' : c ∈ B := by
          rcases List.mem_cons.mp hc with h | h
          · exact absurd h.symm e
          · exact h
        obtain ⟨t, ht, hl⟩ := (ih _ c i j).mpr ⟨hc', hj, hlt⟩
        refine ⟨t + Q.getD (d / p) 0 * Q.getD (d % p) 0, by omega, ?_⟩
        unfold locate
        rw [ite_eq_right (by omega), Nat.add_sub_cancel]; exact hl

/-- vertices of part k used by block c: ceil(h / Q_l) if k is its first part, min(h, Q_l) if its second -/
def contrib (Q : List Nat) (n c k : Nat) : Nat :=
  max (if c / Q.length = k then
        (if Q.getD (c % Q.length) 0 = 0 then 0
         else (hOf Q Q.length (pairs Q.length) n c + Q.getD (c % Q.length) 0 - 1) / Q.getD (c % Q.length) 0)
       else 0)
      (if c % Q.length = k then min (hOf Q Q.length (pairs Q.length) n c) (Q.getD (c % Q.length) 0) else 0)

def maxL : List Nat → Nat
  | [] => 0
  | a :: l => max a (maxL l)

theorem lt_maxL (i : Nat) : ∀ l : List Nat, i < maxL l ↔ ∃ a ∈ l, i < a
  | [] => by simp [maxL]
  | a :: l => by
    have ih := lt_maxL i l
    simp only [maxL, List.mem_cons, exists_eq_or_imp]
    rw [← ih]; omega

theorem maxL_le (b : Nat) : ∀ l : List Nat, (∀ a ∈ l, a ≤ b) → maxL l ≤ b
  | [], _ => Nat.zero_le _
  | a :: l, h => by
    have := maxL_le b l (fun c hc => h c (List.mem_cons_of_mem _ hc))
    have := h a List.mem_cons_self
    simp only [maxL]; omega

/-- m[k] in closed form -/
def usedK (n : Nat) (Q : List Nat) (k : Nat) : Nat := maxL ((pairs Q.length).map (fun c => contrib Q n c k))

theorem ends_loc (Q : List Nat) (t : Nat) (ht : t < cap Q) :
    ∃ c a b, locate Q Q.length (pairs Q.length) t = some (c, a, b) ∧ ends Q t = (c / Q.length, a, c % Q.length, b) := by
  obtain ⟨c, a, b, hl, _, _⟩ := locate_some Q Q.length (pairs Q.length) t ht
  exact ⟨c, a, b, hl, by simp [ends, hl]⟩

theorem used_iff (n : Nat) (Q : List Nat) (hcap : n ≤ cap Q) (k i : Nat) :
    (∃ t, t < n ∧ incE (ends Q) t k i = true) ↔ i < usedK n Q k := by
  unfold usedK
  rw [lt_maxL]
  constructor
  · rintro ⟨t, ht, hi⟩
    obtain ⟨c, a, b, hl, he⟩ := ends_loc Q t (by omega)
    obtain ⟨hc, hb, hlt⟩ := (loc_char Q Q.length _ (pairs_nodup _) n c a b).mp ⟨t, ht, hl⟩
    refine ⟨contrib Q n c k, List.mem_map.mpr ⟨c, hc, rfl⟩, ?_⟩
    rw [incE_iff, he] at hi
    unfold contrib
    rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp only at h1 h2
      subst h2
      have hne : ¬ Q.getD (c % Q.length) 0 = 0 := by omega
      rw [ite_eq_left h1, ite_eq_right hne]
      have key : a + 1 ≤ (hOf Q Q.length (pairs Q.length) n c + Q.getD (c % Q.length) 0 - 1) / Q.getD (c % Q.length) 0 := by
        rw [Nat.le_div_iff_mul_le (by omega), Nat.succ_mul]; omega
      omega
    · simp only at h1 h2
      subst h2
      rw [ite_eq_left h1]
      have : b ≤ a * Q.getD (c % Q.length) 0 + b := Nat.le_add_left _ _
      omega
  · rintro ⟨u, hu, hi⟩
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hu
    unfold contrib at hi
    by_cases h1 : c / Q.length = k
    · by_cases h0 : Q.getD (c % Q.length) 0 = 0
      · rw [ite_eq_left h1, ite_eq_left h0] at hi
        have hm : c % Q.length ≠ k := by
          have := (List.mem_filter.mp hc).2
          have : c / Q.length < c % Q.length := by simpa using this
          omega
        rw [ite_eq_right hm] at hi
        omega
      · rw [ite_eq_left h1, ite_eq_right h0] at hi
        have hm : c % Q.length ≠ k := by
          have := (List.mem_filter.mp hc).2
          have : c / Q.length < c % Q.length := by simpa using this
          omega
        rw [ite_eq_right hm] at hi
        have h2 : i + 1 ≤ (hOf Q Q.length (pairs Q.length) n c + Q.getD (c % Q.length) 0 - 1) / Q.getD (c % Q.length) 0 := by
          omega
        rw [Nat.le_div_iff_mul_le (by omega), Nat.succ_mul] at h2
        obtain ⟨t, ht, hl⟩ := (loc_char Q Q.length _ (pairs_nodup _) n c i 0).mpr ⟨hc, by omega, by omega⟩
        refine ⟨t, ht, ?_⟩
        rw [incE_iff]
        have he : ends Q t = (c / Q.length, i, c % Q.length, 0) := by simp [ends, hl]
        rw [he]; exact Or.inl ⟨h1, rfl⟩
    · rw [ite_eq_right h1] at hi
      by_cases h2 : c % Q.length = k
      · rw [ite_eq_left h2] at hi
        obtain ⟨t, ht, hl⟩ := (loc_char Q Q.length _ (pairs_nodup _) n c 0 i).mpr ⟨hc, by omega, by omega⟩
        refine ⟨t, ht, ?_⟩
        rw [incE_iff]
        have he : ends Q t = (c / Q.length, 0, c % Q.length, i) := by simp [ends, hl]
        rw [he]; exact Or.inr ⟨h2, rfl⟩
      · rw [ite_eq_right h2] at hi
        omega

theorem usedK_le (n : Nat) (Q : List Nat) (k : Nat) : usedK n Q k ≤ Q.getD k 0 := by
  unfold usedK
  apply maxL_le
  intro u hu
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hu
  have hh := hOf_le Q Q.length (pairs Q.length) n c
  unfold contrib
  have x1 : (if c / Q.length = k then
        (if Q.getD (c % Q.length) 0 = 0 then 0
         else (hOf Q Q.length (pairs Q.length) n c + Q.getD (c % Q.length) 0 - 1) / Q.getD (c % Q.length) 0)
       else 0) ≤ Q.getD k 0 := by
    by_cases h1 : c / Q.length = k
    · rw [ite_eq_left h1]
      by_cases h0 : Q.getD (c % Q.length) 0 = 0
      · rw [ite_eq_left h0]; omega
      · rw [ite_eq_right h0, ← h1]
        have : (hOf Q Q.length (pairs Q.length) n c + Q.getD (c % Q.length) 0 - 1) / Q.getD (c % Q.length) 0
            < Q.getD (c / Q.length) 0 + 1 := by
          rw [Nat.div_lt_iff_lt_mul (by omega), Nat.succ_mul]; omega
        omega
    · rw [ite_eq_right h1]; omega
  have x2 : (if c % Q.length = k then min (hOf Q Q.length (pairs Q.length) n c) (Q.getD (c % Q.length) 0) else 0)
      ≤ Q.getD k 0 := by
    by_cases h2 : c % Q.length = k
    · rw [ite_eq_left h2, ← h2]; exact Nat.min_le_right _ _
    · rw [ite_eq_right h2]; omega
  omega

theorem cnt_lt (u : Nat) : ∀ N, (List.range N).countP (fun i => decide (i < u)) = min u N
  | 0 => by simp
  | N + 1 => by
    rw [List.range_succ, List.countP_append, cnt_lt u N]
    by_cases h : N < u
    · simp [h]; omega
    · simp [h]; omega

/-- the number of used vertices of part k is the closed form -/
theorem part_length (n : Nat) (Q : List Nat) (hcap : n ≤ cap Q) (k : Nat) :
    (part n Q k).length = usedK n Q k := by
  unfold part
  rw [← List.countP_eq_length_filter, List.countP_map]
  have e : (List.range (Q.getD k 0)).countP ((fun L : List Nat => !L.isEmpty) ∘ fun i =>
      (List.range n).filter (fun x => incE (ends Q) x k i))
      = (List.range (Q.getD k 0)).countP (fun i => decide (i < usedK n Q k)) := by
    apply countP_congr'
    intro i _
    rw [Bool.eq_iff_iff]
    simp only [Function.comp_def, decide_eq_true_eq]
    rw [← used_iff n Q hcap k i]
    constructor
    · intro h
      have hne : (List.range n).filter (fun x => incE (ends Q) x k i) ≠ [] := by
        intro e; rw [e] at h; simp at h
      obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil _ hne
      obtain ⟨h1, h2⟩ := List.mem_filter.mp ht
      exact ⟨t, List.mem_range.mp h1, h2⟩
    · rintro ⟨t, ht, hi⟩
      have hm : t ∈ (List.range n).filter (fun x => incE (ends Q) x k i) :=
        List.mem_filter.mpr ⟨List.mem_range.mpr ht, hi⟩
      cases hL : (List.range n).filter (fun x => incE (ends Q) x k i) with
      | nil => rw [hL] at hm; simp at hm
      | cons _ _ => rfl
  rw [e, cnt_lt]
  have := usedK_le n Q k
  omega

def usedList (n : Nat) (Q : List Nat) : List Nat := (List.range Q.length).map (usedK n Q)

theorem vlists_lengths (n : Nat) (Q : List Nat) (hcap : n ≤ cap Q) :
    (vlists n Q).map List.length = (usedList n Q).filter (fun m => decide (0 < m)) := by
  unfold vlists usedList
  rw [List.filter_map, List.filter_map, List.map_map]
  have e : (List.range Q.length).filter ((fun Ls : List (List Nat) => !Ls.isEmpty) ∘ part n Q)
      = (List.range Q.length).filter ((fun m => decide (0 < m)) ∘ usedK n Q) := by
    apply List.filter_congr
    intro k _
    simp only [Function.comp_def]
    rw [← part_length n Q hcap k]
    cases part n Q k <;> simp
  rw [e]
  apply List.map_congr_left
  intro k _
  exact part_length n Q hcap k

/-- the gate count as pure arithmetic on n and Q -/
def Garith (n : Nat) (Q : List Nat) : Nat :=
  2 * n - ((usedList n Q).filter (fun m => decide (0 < m))).sum
    + (((usedList n Q).filter (fun m => decide (0 < m))).map Rc).sum
    + (5 * ((usedList n Q).filter (fun m => decide (0 < m))).length - 13)
    + (((usedList n Q).filter (fun m => decide (0 < m))).countP (fun m => decide (2 ≤ m))
        + (if 3 ≤ ((usedList n Q).filter (fun m => decide (0 < m))).length then 1 else 0) - 1)

theorem G_eq_arith (n : Nat) (Q : List Nat) (hcap : n ≤ cap Q) : G n Q = Garith n Q := by
  have e := vlists_lengths n Q hcap
  have e1 : (vlists n Q).map (fun Ls => Rc Ls.length) = ((vlists n Q).map List.length).map Rc := by
    simp [List.map_map, Function.comp_def]
  have e2 : (vlists n Q).length = ((vlists n Q).map List.length).length := by simp
  have e3 : (vlists n Q).countP (fun Ls => decide (2 ≤ Ls.length))
      = ((vlists n Q).map List.length).countP (fun m => decide (2 ≤ m)) := by
    simp [List.countP_map, Function.comp_def]
  unfold G Garith
  rw [e1, e3, e2, e]

theorem t2_upper_arith (n : Nat) (Q : List Nat) (hn : 3 ≤ n) (hcap : n ≤ cap Q) :
    ∃ C : Circ, C.Computes (thr2P n) ∧ C.ZF ∧ C.InLt n ∧ C.size = Garith n Q := by
  rw [← G_eq_arith n Q hcap]
  exact t2_upper_exact n Q hn hcap

#print axioms part_length
#print axioms G_eq_arith
#print axioms t2_upper_arith
end T2Build
