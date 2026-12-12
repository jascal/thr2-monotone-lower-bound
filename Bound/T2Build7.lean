import Bound.T2Build6
/-! Part 7: the gate-count formula of LEAN_READY.md.
    `G n Q = 2n - V + sum R(m_k) + T(r) + h - 1` with m_k the number of used vertices of live part k,
    the recurrences for P and R, and `Gs n Q = G n Q`. -/
namespace T2Build
open Thr2 Thr2Bound

/-- threshold-only cost P(m) and dual cost R(m) -/
def Pc (m : Nat) : Nat := scost m m false
def Rc (m : Nat) : Nat := scost m m true

theorem scost_fuel : ∀ (fuel fuel' m : Nat) (f : Bool), m ≤ fuel → m ≤ fuel' → scost fuel m f = scost fuel' m f
  | 0, fuel', m, f, h, _ => by
    have : m = 0 := by omega
    subst this
    cases fuel' <;> simp [scost]
  | fuel + 1, 0, m, f, _, h => by
    have : m = 0 := by omega
    subst this
    simp [scost]
  | fuel + 1, fuel' + 1, m, f, h, h' => by
    unfold scost
    by_cases h1 : m ≤ 1
    · rw [ite_eq_left h1, ite_eq_left h1]
    · rw [ite_eq_right h1, ite_eq_right h1]
      by_cases h8 : m ≤ 8
      · rw [ite_eq_left h8, ite_eq_left h8]
      · rw [ite_eq_right h8, ite_eq_right h8]
        obtain ⟨_, ha, _, hb, _, _⟩ := dims_spec m (by omega)
        rw [scost_fuel fuel fuel' (dimA m) f (by omega) (by omega),
          scost_fuel fuel fuel' (dimB m) false (by omega) (by omega)]

theorem scost_true : ∀ (fuel m : Nat), 2 ≤ m → scost fuel m true = scost fuel m false + 1
  | 0, m, h => by
    have : ¬ m ≤ 1 := by omega
    simp [scost, this]
  | fuel + 1, m, h => by
    have h1 : ¬ m ≤ 1 := by omega
    unfold scost
    rw [ite_eq_right h1, ite_eq_right h1]
    by_cases h8 : m ≤ 8
    · rw [ite_eq_left h8, ite_eq_left h8]; simp
    · rw [ite_eq_right h8, ite_eq_right h8]
      obtain ⟨ha, _⟩ := dims_spec m (by omega)
      rw [scost_true fuel (dimA m) ha]; omega

theorem R_one : Rc 1 = 0 := rfl
theorem R_eq (m : Nat) (h : 2 ≤ m) : Rc m = Pc m + 1 := scost_true m m h
theorem P_base (m : Nat) (h2 : 2 ≤ m) (h8 : m ≤ 8) : Pc m = 3 * m - 5 := by
  unfold Pc
  cases m with
  | zero => omega
  | succ k =>
    have h1 : ¬ k + 1 ≤ 1 := by omega
    rw [scost, ite_eq_right h1, ite_eq_left h8]; simp
theorem P_grid (m : Nat) (h : 9 ≤ m) :
    Pc m + dimA m + dimB m = 2 * m + Pc (dimA m) + Pc (dimB m) + 1 := by
  obtain ⟨_, ha, _, hb, _, _⟩ := dims_spec m h
  unfold Pc
  cases m with
  | zero => omega
  | succ k =>
    have h1 : ¬ k + 1 ≤ 1 := by omega
    have h8 : ¬ k + 1 ≤ 8 := by omega
    rw [scost, ite_eq_right h1, ite_eq_right h8,
      scost_fuel k (dimA (k + 1)) (dimA (k + 1)) false (by omega) (Nat.le_refl _),
      scost_fuel k (dimB (k + 1)) (dimB (k + 1)) false (by omega) (Nat.le_refl _)]
    omega

/-- the gate-count formula of LEAN_READY.md (T(r) = max(0, 5r - 13) is `5 * r - 13` in Nat) -/
def G (n : Nat) (Q : List Nat) : Nat :=
  2 * n - ((vlists n Q).map List.length).sum + ((vlists n Q).map (fun Ls => Rc Ls.length)).sum
    + (5 * (vlists n Q).length - 13)
    + ((vlists n Q).countP (fun Ls => decide (2 ≤ Ls.length)) + (if 3 ≤ (vlists n Q).length then 1 else 0) - 1)

/-! ### incidences sum to 2n -/
theorem sum_zero (f : Nat → Nat) : ∀ N, (∀ i, i < N → f i = 0) → ((List.range N).map f).sum = 0
  | 0, _ => rfl
  | N + 1, h => by
    rw [List.range_succ, List.map_append, List.sum_append, sum_zero f N (fun i hi => h i (by omega))]
    simp [h N (by omega)]

theorem sum_single (f : Nat → Nat) : ∀ N a, a < N → (∀ i, i < N → i ≠ a → f i = 0) →
    ((List.range N).map f).sum = f a
  | 0, _, h, _ => by omega
  | N + 1, a, ha, h => by
    rw [List.range_succ, List.map_append, List.sum_append]
    by_cases e : a = N
    · subst e
      rw [sum_zero f a (fun i hi => h i (by omega) (by omega))]; simp
    · rw [sum_single f N a (by omega) (fun i hi hne => h i (by omega) hne)]
      simp [h N (by omega) (fun e' => e e'.symm)]

theorem sum_two (f : Nat → Nat) : ∀ N a b, a < N → b < N → a ≠ b →
    (∀ i, i < N → i ≠ a → i ≠ b → f i = 0) → ((List.range N).map f).sum = f a + f b
  | 0, _, _, h, _, _, _ => by omega
  | N + 1, a, b, ha, hb, hab, h => by
    rw [List.range_succ, List.map_append, List.sum_append]
    by_cases e : a = N
    · subst e
      rw [sum_single f a b (by omega) (fun i hi hne => h i (by omega) (by omega) hne)]; simp; omega
    · by_cases e' : b = N
      · subst e'
        rw [sum_single f b a (by omega) (fun i hi hne => h i (by omega) hne (by omega))]; simp
      · rw [sum_two f N a b (by omega) (by omega) hab (fun i hi h1 h2 => h i (by omega) h1 h2)]
        simp [h N (by omega) (fun x => e x.symm) (fun x => e' x.symm)]

theorem sum_add (f g : Nat → Nat) : ∀ N, ((List.range N).map (fun i => f i + g i)).sum
    = ((List.range N).map f).sum + ((List.range N).map g).sum
  | 0 => rfl
  | N + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, List.map_append, List.sum_append, List.map_append,
      List.sum_append, sum_add f g N]
    simp; omega

/-- total incidence count of the first n inputs -/
def TI (Q : List Nat) (n : Nat) : Nat :=
  ((List.range Q.length).map (fun k => ((List.range (Q.getD k 0)).map
    (fun i => (List.range n).countP (fun t => incE (ends Q) t k i))).sum)).sum

theorem TI_eq (Q : List Nat) : ∀ n, n ≤ cap Q → TI Q n = 2 * n
  | 0, _ => by
    exact sum_zero _ _ (fun k _ => sum_zero _ _ (fun i _ => rfl))
  | n + 1, h => by
    have ih := TI_eq Q n (by omega)
    obtain ⟨o1, o2, o3, o4⟩ := (ends_spec (n + 1) Q h).1 n (by omega)
    have step : TI Q (n + 1) = TI Q n + ((List.range Q.length).map (fun k => ((List.range (Q.getD k 0)).map
        (fun i => if incE (ends Q) n k i then 1 else 0)).sum)).sum := by
      unfold TI
      rw [← sum_add]
      congr 1
      apply List.map_congr_left
      intro k _
      rw [← sum_add]
      congr 1
      apply List.map_congr_left
      intro i _
      rw [List.range_succ, List.countP_append]
      simp [List.countP_cons]
    rw [step, ih, sum_two _ Q.length (ends Q n).1 (ends Q n).2.2.1 (by omega) o2 (by omega)]
    · rw [sum_single _ _ (ends Q n).2.1 o3, sum_single _ _ (ends Q n).2.2.2 o4]
      · have a1 : incE (ends Q) n (ends Q n).1 (ends Q n).2.1 = true := (incE_iff _ _ _ _).mpr (Or.inl ⟨rfl, rfl⟩)
        have a2 : incE (ends Q) n (ends Q n).2.2.1 (ends Q n).2.2.2 = true :=
          (incE_iff _ _ _ _).mpr (Or.inr ⟨rfl, rfl⟩)
        rw [a1, a2]; simp; omega
      · intro i _ hne
        have : ¬ incE (ends Q) n (ends Q n).2.2.1 i = true := by
          rw [incE_iff]; omega
        simp [this]
      · intro i _ hne
        have : ¬ incE (ends Q) n (ends Q n).1 i = true := by
          rw [incE_iff]; omega
        simp [this]
    · intro k _ h1 h2
      apply sum_zero
      intro i _
      have : ¬ incE (ends Q) n k i = true := by
        rw [incE_iff]; omega
      simp [this]

theorem sum_filter_zero {α : Type} (f : α → Nat) (q : α → Bool) (h : ∀ a, q a = false → f a = 0) :
    ∀ l : List α, ((l.filter q).map f).sum = (l.map f).sum
  | [] => rfl
  | a :: l => by
    cases hq : q a with
    | true => rw [List.filter_cons_of_pos hq, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
        sum_filter_zero f q h l]
    | false => rw [List.filter_cons_of_neg (by simp [hq]), List.map_cons, List.sum_cons, h a hq,
        sum_filter_zero f q h l]; simp

theorem jcost_add (Ls : List (List Nat)) (h : ∀ L ∈ Ls, L ≠ []) :
    jcost Ls + Ls.length = (Ls.map List.length).sum := by
  induction Ls with
  | nil => rfl
  | cons L Ls ih =>
    have := ih (fun M hM => h M (List.mem_cons_of_mem _ hM))
    have hL : 0 < L.length := List.length_pos_iff.mpr (h L List.mem_cons_self)
    simp only [jcost, List.map_cons, List.sum_cons, List.length_cons] at this ⊢
    omega

theorem part_sum (n : Nat) (Q : List Nat) (k : Nat) :
    ((part n Q k).map List.length).sum
      = ((List.range (Q.getD k 0)).map (fun i => (List.range n).countP (fun t => incE (ends Q) t k i))).sum := by
  unfold part
  rw [sum_filter_zero _ _ (fun L hL => by cases L <;> simp_all), List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  simp [List.countP_eq_length_filter]

theorem jcost_total (n : Nat) (Q : List Nat) (hcap : n ≤ cap Q) :
    ((vlists n Q).map jcost).sum + ((vlists n Q).map List.length).sum = 2 * n := by
  have h1 : ∀ (V : List (List (List Nat))), (∀ Ls ∈ V, ∀ L ∈ Ls, L ≠ []) →
      (V.map jcost).sum + (V.map List.length).sum = (V.map (fun Ls => (Ls.map List.length).sum)).sum := by
    intro V
    induction V with
    | nil => intro _; rfl
    | cons Ls V ih =>
      intro h
      have a := ih (fun Ms hMs => h Ms (List.mem_cons_of_mem _ hMs))
      have b := jcost_add Ls (h Ls List.mem_cons_self)
      simp only [List.map_cons, List.sum_cons] at a ⊢
      omega
  rw [h1 _ (fun Ls hLs L hL => ((vlists_ok n Q Ls hLs).2 L hL).1)]
  unfold vlists
  rw [sum_filter_zero _ _ (fun Ls hLs => by cases Ls <;> simp_all), List.map_map]
  have e := TI_eq Q n hcap
  unfold TI at e
  rw [← e]
  congr 1
  apply List.map_congr_left
  intro k _
  exact part_sum n Q k

theorem Gs_eq_G (n : Nat) (Q : List Nat) (hcap : n ≤ cap Q) : Gs n Q = G n Q := by
  have h := jcost_total n Q hcap
  unfold Gs G
  have e : ((vlists n Q).map jcost).sum = 2 * n - ((vlists n Q).map List.length).sum := by omega
  rw [e]; rfl

/-- **Upper bound for threshold-2, exact count.** For every n ≥ 3 and every list Q of part sizes with
    at least n cross-part pairs, there is a monotone circuit with exactly `G n Q` gates. -/
theorem t2_upper_exact (n : Nat) (Q : List Nat) (hn : 3 ≤ n) (hcap : n ≤ cap Q) :
    ∃ C : Circ, C.Computes (thr2P n) ∧ C.ZF ∧ C.InLt n ∧ C.size = G n Q := by
  rw [← Gs_eq_G n Q hcap]
  exact t2_build_exact n Q (by omega) hcap

theorem t2_upper (n : Nat) (Q : List Nat) (hn : 3 ≤ n) (hcap : n ≤ cap Q) : Feasible n (G n Q) := by
  obtain ⟨C, h1, h2, h3, h4⟩ := t2_upper_exact n Q hn hcap
  exact ⟨C, h1, h2, h3, by omega⟩

#print axioms t2_upper_exact
#print axioms t2_upper
#print axioms Gs_eq_G
#print axioms P_grid
#print axioms P_base
#print axioms R_eq
end T2Build
