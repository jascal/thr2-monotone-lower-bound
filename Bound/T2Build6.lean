import Bound.T2Build5
/-! Part 6: the edge-cover argument. Inputs are distinct edges of a complete multipartite graph; threshold-2
    holds iff some part has two lit vertices or at least three parts are lit. Final theorems. -/
namespace T2Build
open Thr2 Thr2Bound

theorem cnt3_elim (g : Nat → Bool) : ∀ N, 3 ≤ (List.range N).countP g →
    ∃ a b c, a < N ∧ b < N ∧ c < N ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ g a = true ∧ g b = true ∧ g c = true
  | 0, h => by simp at h
  | N + 1, h => by
    rw [List.range_succ, List.countP_append] at h
    have e : List.countP g [N] = if g N then 1 else 0 := by simp [List.countP_cons]
    rw [e] at h
    by_cases hg : g N = true
    · rw [ite_eq_left hg] at h
      obtain ⟨a, b, ha, hb, hab, ga, gb⟩ := (cnt2 g N).mp (by omega)
      exact ⟨a, b, N, by omega, by omega, by omega, hab, by omega, by omega, ga, gb, hg⟩
    · rw [ite_eq_right hg] at h
      obtain ⟨a, b, c, ha, hb, hc, r⟩ := cnt3_elim g N (by omega)
      exact ⟨a, b, c, by omega, by omega, by omega, r⟩

theorem cnt3_intro (g : Nat → Bool) : ∀ N a b c, a < N → b < N → c < N → a ≠ b → a ≠ c → b ≠ c →
    g a = true → g b = true → g c = true → 3 ≤ (List.range N).countP g
  | 0, _, _, _, h, _, _, _, _, _, _, _, _ => by omega
  | N + 1, a, b, c, ha, hb, hc, hab, hac, hbc, ga, gb, gc => by
    rw [List.range_succ, List.countP_append]
    have e : List.countP g [N] = if g N then 1 else 0 := by simp [List.countP_cons]
    rw [e]
    by_cases h1 : a = N
    · subst h1
      have := (cnt2 g a).mpr ⟨b, c, by omega, by omega, hbc, gb, gc⟩
      rw [ite_eq_left ga]; omega
    · by_cases h2 : b = N
      · subst h2
        have := (cnt2 g b).mpr ⟨a, c, by omega, by omega, hac, ga, gc⟩
        rw [ite_eq_left gb]; omega
      · by_cases h3 : c = N
        · subst h3
          have := (cnt2 g c).mpr ⟨a, b, by omega, by omega, hab, ga, gb⟩
          rw [ite_eq_left gc]; omega
        · have := cnt3_intro g N a b c (by omega) (by omega) (by omega) hab hac hbc ga gb gc
          omega

theorem incE_iff (E : Nat → Nat × Nat × Nat × Nat) (t k i : Nat) :
    incE E t k i = true ↔ ((E t).1 = k ∧ (E t).2.1 = i) ∨ ((E t).2.2.1 = k ∧ (E t).2.2.2 = i) := by
  simp [incE]

theorem lit_iff (n : Nat) (E : Nat → Nat × Nat × Nat × Nat) (x : Nat → Bool) (k i : Nat) :
    ((List.range n).filter (fun t => incE E t k i)).any x = true ↔
      ∃ t, t < n ∧ incE E t k i = true ∧ x t = true := by
  simp [List.any_eq_true]

/-- vertex count of part k that is lit -/
def ckE (n : Nat) (q : Nat → Nat) (E : Nat → Nat × Nat × Nat × Nat) (x : Nat → Bool) (k : Nat) : Nat :=
  (List.range (q k)).countP (fun i => ((List.range n).filter (fun t => incE E t k i)).any x)

theorem ck_one (n : Nat) (q : Nat → Nat) (E : Nat → Nat × Nat × Nat × Nat) (x : Nat → Bool) (k : Nat) :
    1 ≤ ckE n q E x k ↔ ∃ i t, i < q k ∧ t < n ∧ incE E t k i = true ∧ x t = true := by
  unfold ckE
  rw [cnt1]
  constructor
  · rintro ⟨i, hi, h⟩
    obtain ⟨t, ht, h1, h2⟩ := (lit_iff n E x k i).mp h
    exact ⟨i, t, hi, ht, h1, h2⟩
  · rintro ⟨i, t, hi, ht, h1, h2⟩
    exact ⟨i, hi, (lit_iff n E x k i).mpr ⟨t, ht, h1, h2⟩⟩

/-- The edge-cover claim, for any placement E of the inputs on distinct edges of the complete
    multipartite graph with p parts of sizes q. -/
theorem sem_abs (n p : Nat) (q : Nat → Nat) (E : Nat → Nat × Nat × Nat × Nat) (x : Nat → Bool)
    (hE : ∀ t, t < n → (E t).1 < (E t).2.2.1 ∧ (E t).2.2.1 < p ∧ (E t).2.1 < q (E t).1 ∧
      (E t).2.2.2 < q (E t).2.2.1)
    (hinj : ∀ t t', t < n → t' < n → (E t).1 = (E t').1 → (E t).2.1 = (E t').2.1 →
      (E t).2.2.1 = (E t').2.2.1 → (E t).2.2.2 = (E t').2.2.2 → t = t') :
    ((∃ k, k < p ∧ 2 ≤ ckE n q E x k) ∨ 3 ≤ (List.range p).countP (fun k => decide (1 ≤ ckE n q E x k)))
      ↔ thr2P n x := by
  constructor
  · rintro (⟨k, hk, h⟩ | h)
    · unfold ckE at h
      obtain ⟨i, i', hi, hi', hne, h1, h2⟩ := (cnt2 _ _).mp h
      obtain ⟨t, ht, a1, x1⟩ := (lit_iff n E x k i).mp h1
      obtain ⟨t', ht', a2, x2⟩ := (lit_iff n E x k i').mp h2
      refine ⟨t, t', ht, ht', ?_, x1, x2⟩
      intro e
      subst e
      have := (hE t ht).1
      rcases (incE_iff E t k i).mp a1 with b1 | b1 <;> rcases (incE_iff E t k i').mp a2 with b2 | b2 <;> omega
    · apply Classical.byContradiction
      intro hno
      have hu : ∀ t t', t < n → t' < n → x t = true → x t' = true → t = t' := by
        intro t t' ht ht' h1 h2
        apply Classical.byContradiction
        intro hne
        exact hno ⟨t, t', ht, ht', hne, h1, h2⟩
      obtain ⟨a, b, c, _, _, _, hab, hac, hbc, ga, gb, gc⟩ := cnt3_elim _ _ h
      obtain ⟨ia, ta, _, hta, a1, xa⟩ := (ck_one n q E x a).mp (by simpa using ga)
      obtain ⟨ib, tb, _, htb, a2, xb⟩ := (ck_one n q E x b).mp (by simpa using gb)
      obtain ⟨ic, tc, _, htc, a3, xc⟩ := (ck_one n q E x c).mp (by simpa using gc)
      have e1 := hu ta tb hta htb xa xb
      have e2 := hu ta tc hta htc xa xc
      subst e1
      subst e2
      rcases (incE_iff E ta a ia).mp a1 with b1 | b1 <;> rcases (incE_iff E ta b ib).mp a2 with b2 | b2 <;>
        rcases (incE_iff E ta c ic).mp a3 with b3 | b3 <;> omega
  · rintro ⟨t, t', ht, ht', hne, x1, x2⟩
    obtain ⟨o1, o2, o3, o4⟩ := hE t ht
    obtain ⟨o1', o2', o3', o4'⟩ := hE t' ht'
    have Lk : 1 ≤ ckE n q E x (E t).1 :=
      (ck_one n q E x _).mpr ⟨_, t, o3, ht, (incE_iff E t _ _).mpr (Or.inl ⟨rfl, rfl⟩), x1⟩
    have Ll : 1 ≤ ckE n q E x (E t).2.2.1 :=
      (ck_one n q E x _).mpr ⟨_, t, o4, ht, (incE_iff E t _ _).mpr (Or.inr ⟨rfl, rfl⟩), x1⟩
    have Lk' : 1 ≤ ckE n q E x (E t').1 :=
      (ck_one n q E x _).mpr ⟨_, t', o3', ht', (incE_iff E t' _ _).mpr (Or.inl ⟨rfl, rfl⟩), x2⟩
    have Ll' : 1 ≤ ckE n q E x (E t').2.2.1 :=
      (ck_one n q E x _).mpr ⟨_, t', o4', ht', (incE_iff E t' _ _).mpr (Or.inr ⟨rfl, rfl⟩), x2⟩
    by_cases hk : (E t).1 = (E t').1
    · by_cases hl : (E t).2.2.1 = (E t').2.2.1
      · left
        by_cases hi : (E t).2.1 = (E t').2.1
        · have hj : (E t).2.2.2 ≠ (E t').2.2.2 := fun hj => hne (hinj t t' ht ht' hk hi hl hj)
          refine ⟨(E t).2.2.1, o2, ?_⟩
          unfold ckE
          refine (cnt2 _ _).mpr ⟨(E t).2.2.2, (E t').2.2.2, o4, by rw [hl]; exact o4', hj, ?_, ?_⟩
          · exact (lit_iff n E x _ _).mpr ⟨t, ht, (incE_iff E t _ _).mpr (Or.inr ⟨rfl, rfl⟩), x1⟩
          · exact (lit_iff n E x _ _).mpr ⟨t', ht', (incE_iff E t' _ _).mpr (Or.inr ⟨hl.symm, rfl⟩), x2⟩
        · refine ⟨(E t).1, by omega, ?_⟩
          unfold ckE
          refine (cnt2 _ _).mpr ⟨(E t).2.1, (E t').2.1, o3, by rw [hk]; exact o3', hi, ?_, ?_⟩
          · exact (lit_iff n E x _ _).mpr ⟨t, ht, (incE_iff E t _ _).mpr (Or.inl ⟨rfl, rfl⟩), x1⟩
          · exact (lit_iff n E x _ _).mpr ⟨t', ht', (incE_iff E t' _ _).mpr (Or.inl ⟨hk.symm, rfl⟩), x2⟩
      · right
        exact cnt3_intro _ p (E t).1 (E t).2.2.1 (E t').2.2.1 (by omega) o2 o2' (by omega) (by omega) hl
          (by simpa using Lk) (by simpa using Ll) (by simpa using Ll')
    · right
      by_cases hkl : (E t').1 = (E t).2.2.1
      · exact cnt3_intro _ p (E t).1 (E t).2.2.1 (E t').2.2.1 (by omega) o2 o2' (by omega) (by omega) (by omega)
          (by simpa using Lk) (by simpa using Ll) (by simpa using Ll')
      · exact cnt3_intro _ p (E t).1 (E t).2.2.1 (E t').1 (by omega) o2 (by omega) (by omega) hk
          (fun e => hkl e.symm) (by simpa using Lk) (by simpa using Ll) (by simpa using Lk')

/-! ### `sem` in range form -/
theorem any_filter_imp {α : Type} {p q : α → Bool} (h : ∀ a, p a = true → q a = true) :
    ∀ l : List α, (l.filter q).any p = l.any p
  | [] => rfl
  | a :: l => by
    by_cases hq : q a = true
    · rw [List.filter_cons_of_pos hq, List.any_cons, List.any_cons, any_filter_imp h l]
    · have hp : p a = false := by
        cases hpa : p a with
        | false => rfl
        | true => exact absurd (h a hpa) hq
      rw [List.filter_cons_of_neg hq, List.any_cons, any_filter_imp h l, hp]; rfl

theorem countP_filter_imp {α : Type} {p q : α → Bool} (h : ∀ a, p a = true → q a = true) :
    ∀ l : List α, (l.filter q).countP p = l.countP p
  | [] => rfl
  | a :: l => by
    by_cases hq : q a = true
    · rw [List.filter_cons_of_pos hq, List.countP_cons, List.countP_cons, countP_filter_imp h l]
    · have hp : p a = false := by
        cases hpa : p a with
        | false => rfl
        | true => exact absurd (h a hpa) hq
      rw [List.filter_cons_of_neg hq, List.countP_cons, countP_filter_imp h l, hp]; rfl

theorem part_count (n : Nat) (Q : List Nat) (x : Nat → Bool) (k : Nat) :
    (part n Q k).countP (fun L => L.any x) = ckE n (fun k => Q.getD k 0) (ends Q) x k := by
  unfold part ckE
  rw [countP_filter_imp (fun L hL => by cases L <;> simp_all), List.countP_map]
  rfl

theorem sem_range (n : Nat) (Q : List Nat) (x : Nat → Bool) :
    sem n Q x = true ↔ ((∃ k, k < Q.length ∧ 2 ≤ ckE n (fun k => Q.getD k 0) (ends Q) x k) ∨
      3 ≤ (List.range Q.length).countP (fun k => decide (1 ≤ ckE n (fun k => Q.getD k 0) (ends Q) x k))) := by
  unfold sem vlists
  have nz : ∀ (Ls : List (List Nat)), 1 ≤ Ls.countP (fun L => L.any x) → (!Ls.isEmpty) = true := by
    intro Ls h; cases Ls <;> simp_all
  rw [List.any_map, List.countP_map,
    any_filter_imp (p := (fun c => decide (2 ≤ c)) ∘ fun Ls => List.countP (fun L => L.any x) Ls)
      (fun Ls h => nz Ls (by simp at h; omega)),
    countP_filter_imp (p := (fun c => decide (1 ≤ c)) ∘ fun Ls => List.countP (fun L => L.any x) Ls)
      (fun Ls h => nz Ls (by simpa using h)),
    List.any_map, List.countP_map]
  simp only [Bool.or_eq_true, List.any_eq_true, List.mem_range, Function.comp_def, part_count,
    decide_eq_true_eq]

/-! ### the placement `ends Q` is a list of distinct edges -/
theorem locate_mem (Q : List Nat) (p : Nat) : ∀ (B : List Nat) (x c i j : Nat),
    locate Q p B x = some (c, i, j) → c ∈ B
  | [], _, _, _, _, h => by simp [locate] at h
  | d :: B, x, c, i, j, h => by
    unfold locate at h
    split at h
    · cases h; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (locate_mem Q p B _ c i j h)

theorem locate_some (Q : List Nat) (p : Nat) : ∀ (B : List Nat) (x : Nat), x < capL Q p B →
    ∃ c i j, locate Q p B x = some (c, i, j) ∧ i < Q.getD (c / p) 0 ∧ j < Q.getD (c % p) 0
  | [], x, h => by simp [capL] at h
  | d :: B, x, h => by
    unfold locate
    by_cases hx : x < Q.getD (d / p) 0 * Q.getD (d % p) 0
    · rw [ite_eq_left hx]
      have hpos : 0 < Q.getD (d % p) 0 := by
        apply Nat.pos_of_ne_zero
        intro e; rw [e] at hx; simp at hx
      exact ⟨d, _, _, rfl, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hx), Nat.mod_lt _ hpos⟩
    · rw [ite_eq_right hx]
      have hc : capL Q p (d :: B) = Q.getD (d / p) 0 * Q.getD (d % p) 0 + capL Q p B := by simp [capL]
      exact locate_some Q p B _ (by omega)

theorem locate_inj (Q : List Nat) (p : Nat) : ∀ (B : List Nat), B.Nodup → ∀ (x x' : Nat) (r : Nat × Nat × Nat),
    locate Q p B x = some r → locate Q p B x' = some r → x = x'
  | [], _, _, _, _, h, _ => by simp [locate] at h
  | d :: B, hnd, x, x', (c, i, j), h, h' => by
    obtain ⟨hd, hB⟩ := List.nodup_cons.mp hnd
    unfold locate at h h'
    by_cases hx : x < Q.getD (d / p) 0 * Q.getD (d % p) 0
    · rw [ite_eq_left hx] at h
      by_cases hx' : x' < Q.getD (d / p) 0 * Q.getD (d % p) 0
      · rw [ite_eq_left hx'] at h'
        cases h
        have e := Option.some.inj h'
        have e1 : x' / Q.getD (d % p) 0 = x / Q.getD (d % p) 0 := (Prod.mk.inj (Prod.mk.inj e).2).1
        have e2 : x' % Q.getD (d % p) 0 = x % Q.getD (d % p) 0 := (Prod.mk.inj (Prod.mk.inj e).2).2
        rw [← Nat.div_add_mod x (Q.getD (d % p) 0), ← Nat.div_add_mod x' (Q.getD (d % p) 0), e1, e2]
      · rw [ite_eq_right hx'] at h'
        cases h
        exact absurd (locate_mem Q p B _ _ _ _ h') hd
    · rw [ite_eq_right hx] at h
      by_cases hx' : x' < Q.getD (d / p) 0 * Q.getD (d % p) 0
      · rw [ite_eq_left hx'] at h'
        cases h'
        exact absurd (locate_mem Q p B _ _ _ _ h) hd
      · rw [ite_eq_right hx'] at h'
        have := locate_inj Q p B hB _ _ _ h h'
        omega

theorem pairs_nodup (p : Nat) : (pairs p).Nodup :=
  List.Nodup.sublist List.filter_sublist List.nodup_range

theorem ends_spec (n : Nat) (Q : List Nat) (hcap : n ≤ cap Q) :
    (∀ t, t < n → (ends Q t).1 < (ends Q t).2.2.1 ∧ (ends Q t).2.2.1 < Q.length ∧
      (ends Q t).2.1 < Q.getD (ends Q t).1 0 ∧ (ends Q t).2.2.2 < Q.getD (ends Q t).2.2.1 0) ∧
    (∀ t t', t < n → t' < n → (ends Q t).1 = (ends Q t').1 → (ends Q t).2.1 = (ends Q t').2.1 →
      (ends Q t).2.2.1 = (ends Q t').2.2.1 → (ends Q t).2.2.2 = (ends Q t').2.2.2 → t = t') := by
  have key : ∀ t, t < n → ∃ c i j, locate Q Q.length (pairs Q.length) t = some (c, i, j) ∧
      ends Q t = (c / Q.length, i, c % Q.length, j) ∧ c / Q.length < c % Q.length ∧ c % Q.length < Q.length ∧
      i < Q.getD (c / Q.length) 0 ∧ j < Q.getD (c % Q.length) 0 := by
    intro t ht
    obtain ⟨c, i, j, hl, hi, hj⟩ := locate_some Q Q.length (pairs Q.length) t (by unfold cap at hcap; omega)
    have hm := locate_mem Q Q.length _ _ _ _ _ hl
    obtain ⟨h1, h2⟩ := List.mem_filter.mp hm
    have h3 : c / Q.length < c % Q.length := by simpa using h2
    have hp : 0 < Q.length := by
      apply Nat.pos_of_ne_zero
      intro e; rw [e] at h1; simp at h1
    exact ⟨c, i, j, hl, by simp [ends, hl], h3, Nat.mod_lt _ hp, hi, hj⟩
  constructor
  · intro t ht
    obtain ⟨c, i, j, _, he, h1, h2, h3, h4⟩ := key t ht
    rw [he]; exact ⟨h1, h2, h3, h4⟩
  · intro t t' ht ht' e1 e2 e3 e4
    obtain ⟨c, i, j, hl, he, _⟩ := key t ht
    obtain ⟨c', i', j', hl', he', _⟩ := key t' ht'
    rw [he, he'] at e1 e2 e3 e4
    simp only at e1 e2 e3 e4
    have ec : c = c' := by
      rw [← Nat.div_add_mod c Q.length, ← Nat.div_add_mod c' Q.length, e1, e3]
    subst ec; subst e2; subst e4
    exact locate_inj Q Q.length _ (pairs_nodup _) t t' _ hl hl'

theorem sem_thr2 (n : Nat) (Q : List Nat) (hcap : n ≤ cap Q) (x : Nat → Bool) : sem n Q x = true ↔ thr2P n x := by
  obtain ⟨hE, hinj⟩ := ends_spec n Q hcap
  rw [sem_range]
  exact sem_abs n Q.length (fun k => Q.getD k 0) (ends Q) x hE hinj

/-- **Upper bound, exact form.** For n ≥ 2 inputs and any list Q of part sizes whose complete multipartite
    graph has at least n edges, the emitted gate list is a monotone circuit (no constants, inputs < n) of
    exactly `Gs n Q` gates computing threshold-2. -/
theorem t2_build_exact (n : Nat) (Q : List Nat) (hn : 2 ≤ n) (hcap : n ≤ cap Q) :
    ∃ C : Circ, C.Computes (thr2P n) ∧ C.ZF ∧ C.InLt n ∧ C.size = Gs n Q :=
  ⟨_, build_spec n Q hn (sem_thr2 n Q hcap)⟩

theorem t2_build_feasible (n : Nat) (Q : List Nat) (hn : 3 ≤ n) (hcap : n ≤ cap Q) : Feasible n (Gs n Q) := by
  obtain ⟨C, h1, h2, h3, h4⟩ := t2_build_exact n Q (by omega) hcap
  exact ⟨C, h1, h2, h3, by omega⟩

#print axioms t2_build_exact
#print axioms t2_build_feasible
#print axioms S_spec
#print axioms t3_spec
#print axioms sem_abs
#print axioms toCirc_spec
end T2Build
