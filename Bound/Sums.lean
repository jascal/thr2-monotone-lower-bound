import Bound.Struct
/-! Finite sums over lists (core Lean has no Finset): algebra of `lsum`, indicator sums, exchange of two sums, and the passage
    between "sum of indicators" and "length of a duplicate-free list of witnesses". -/
namespace Thr2Bound

open Classical in
/-- indicator of a proposition -/
noncomputable def ind (p : Prop) : Nat := if p then 1 else 0

theorem ind_pos {p : Prop} (h : p) : ind p = 1 := by simp [ind, h]
theorem ind_neg {p : Prop} (h : ¬ p) : ind p = 0 := by simp [ind, h]
theorem ind_le_one (p : Prop) : ind p ≤ 1 := by
  by_cases h : p
  · rw [ind_pos h]; exact Nat.le_refl 1
  · rw [ind_neg h]; exact Nat.zero_le 1
theorem ind_mono {p q : Prop} (h : p → q) : ind p ≤ ind q := by
  by_cases hp : p
  · rw [ind_pos hp, ind_pos (h hp)]; exact Nat.le_refl 1
  · rw [ind_neg hp]; exact Nat.zero_le _
theorem ind_eq_one {p : Prop} (h : 1 ≤ ind p) : p := by
  refine Classical.byContradiction fun hp => ?_
  rw [ind_neg hp] at h; omega

theorem lsum_congr (l : List Nat) (f g : Nat → Nat) (h : ∀ a ∈ l, f a = g a) : lsum l f = lsum l g := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    simp only [lsum]
    rw [h b List.mem_cons_self, ih (fun a ha => h a (List.mem_cons_of_mem _ ha))]

theorem lsum_mono (l : List Nat) (f g : Nat → Nat) (h : ∀ a ∈ l, f a ≤ g a) : lsum l f ≤ lsum l g := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons b l ih =>
    simp only [lsum]
    have h1 := h b List.mem_cons_self
    have h2 := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    omega

theorem lsum_add (l : List Nat) (f g : Nat → Nat) : lsum l (fun a => f a + g a) = lsum l f + lsum l g := by
  induction l with
  | nil => rfl
  | cons b l ih => simp only [lsum]; rw [ih]; omega

theorem lsum_mul (l : List Nat) (c : Nat) (f : Nat → Nat) : lsum l (fun a => c * f a) = c * lsum l f := by
  induction l with
  | nil => simp [lsum]
  | cons b l ih => simp only [lsum]; rw [ih, Nat.mul_add]

theorem lsum_zero (l : List Nat) : lsum l (fun _ => 0) = 0 := by
  induction l with
  | nil => rfl
  | cons b l ih => simp only [lsum]; rw [ih]

theorem lsum_one (l : List Nat) : lsum l (fun _ => 1) = l.length := by
  induction l with
  | nil => rfl
  | cons b l ih => simp only [lsum, List.length_cons]; rw [ih]; omega

theorem lsum_swap (l l' : List Nat) (F : Nat → Nat → Nat) :
    lsum l (fun a => lsum l' (fun b => F a b)) = lsum l' (fun b => lsum l (fun a => F a b)) := by
  induction l with
  | nil => simp only [lsum]; rw [lsum_zero]
  | cons c l ih =>
    simp only [lsum]
    rw [ih, ← lsum_add]

/-- in a duplicate-free list the indicator of one element sums to at most 1 -/
theorem lsum_ind_eq_le (l : List Nat) (hnd : l.Nodup) (b : Nat) : lsum l (fun a => ind (a = b)) ≤ 1 := by
  induction l with
  | nil => simp [lsum]
  | cons c l ih =>
    simp only [lsum]
    have hc := List.nodup_cons.mp hnd
    by_cases h : c = b
    · have : lsum l (fun a => ind (a = b)) = 0 := by
        rw [← lsum_zero l]
        apply lsum_congr
        intro a ha
        exact ind_neg (fun e => hc.1 (by rw [h, ← e]; exact ha))
      rw [this, ind_pos h]; omega
    · rw [ind_neg h]; have := ih hc.2; omega

theorem lsum_ind_eq_mem (l : List Nat) (hnd : l.Nodup) (b : Nat) (hb : b ∈ l) : lsum l (fun a => ind (a = b)) = 1 := by
  have h1 := lsum_ind_eq_le l hnd b
  have h2 : ind (b = b) ≤ lsum l (fun a => ind (a = b)) := lsum_le_mem l (fun a => ind (a = b)) b hb
  have h3 : ind (b = b) = 1 := ind_pos rfl
  rw [h3] at h2
  omega

/-- pick one term: sum of [a = b] * f a over a duplicate-free list containing b is f b -/
theorem lsum_pick (l : List Nat) (hnd : l.Nodup) (b : Nat) (hb : b ∈ l) (f : Nat → Nat) :
    lsum l (fun a => ind (a = b) * f a) = f b := by
  have : lsum l (fun a => ind (a = b) * f a) = lsum l (fun a => f b * ind (a = b)) := by
    apply lsum_congr
    intro a _
    by_cases h : a = b
    · rw [h, Nat.mul_comm]
    · rw [ind_neg h]; simp
  rw [this, lsum_mul, lsum_ind_eq_mem l hnd b hb, Nat.mul_one]

/-- the witnesses of an indicator sum as a duplicate-free list -/
theorem exists_filter (l : List Nat) (hnd : l.Nodup) (P : Nat → Prop) :
    ∃ L : List Nat, L.Nodup ∧ (∀ a ∈ L, a ∈ l ∧ P a) ∧ L.length = lsum l (fun a => ind (P a)) := by
  induction l with
  | nil => exact ⟨[], List.nodup_nil, (fun a h => by cases h), rfl⟩
  | cons c l ih =>
    have hc := List.nodup_cons.mp hnd
    obtain ⟨L, hL, hmem, hlen⟩ := ih hc.2
    by_cases h : P c
    · refine ⟨c :: L, List.nodup_cons.mpr ⟨fun hcL => hc.1 (hmem c hcL).1, hL⟩, ?_, ?_⟩
      · intro a ha
        rcases List.mem_cons.mp ha with e | e
        · rw [e]; exact ⟨List.mem_cons_self, h⟩
        · exact ⟨List.mem_cons_of_mem _ (hmem a e).1, (hmem a e).2⟩
      · simp only [lsum, List.length_cons]; rw [ind_pos h, hlen]; omega
    · refine ⟨L, hL, fun a ha => ⟨List.mem_cons_of_mem _ (hmem a ha).1, (hmem a ha).2⟩, ?_⟩
      simp only [lsum]; rw [ind_neg h, hlen]; omega

/-- an indicator sum is bounded by B if every duplicate-free list of witnesses has length at most B -/
theorem lsum_ind_le (l : List Nat) (hnd : l.Nodup) (P : Nat → Prop) (B : Nat)
    (h : ∀ L : List Nat, L.Nodup → (∀ a ∈ L, a ∈ l ∧ P a) → L.length ≤ B) : lsum l (fun a => ind (P a)) ≤ B := by
  obtain ⟨L, hL, hmem, hlen⟩ := exists_filter l hnd P
  rw [← hlen]; exact h L hL hmem

theorem lsum_ind_le_one (l : List Nat) (hnd : l.Nodup) (P : Nat → Prop)
    (h : ∀ a ∈ l, ∀ b ∈ l, P a → P b → a = b) : lsum l (fun a => ind (P a)) ≤ 1 := by
  apply lsum_ind_le l hnd P 1
  intro L hL hmem
  match L, hL, hmem with
  | [], _, _ => simp
  | [_], _, _ => simp
  | a :: b :: L', hL, hmem =>
    have ha := hmem a List.mem_cons_self
    have hb := hmem b (List.mem_cons_of_mem _ List.mem_cons_self)
    have e := h a ha.1 b hb.1 ha.2 hb.2
    have := (List.nodup_cons.mp hL).1
    rw [e] at this
    exact absurd List.mem_cons_self this

theorem lsum_ind_le_two (l : List Nat) (hnd : l.Nodup) (P : Nat → Prop)
    (h : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → P a → P b → P c → False) : lsum l (fun a => ind (P a)) ≤ 2 := by
  apply lsum_ind_le l hnd P 2
  intro L hL hmem
  match L, hL, hmem with
  | [], _, _ => simp
  | [_], _, _ => simp
  | [_, _], _, _ => simp
  | a :: b :: c :: L', hL, hmem =>
    have ha := hmem a List.mem_cons_self
    have hb := hmem b (List.mem_cons_of_mem _ List.mem_cons_self)
    have hc := hmem c (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    have n1 := List.nodup_cons.mp hL
    have n2 := List.nodup_cons.mp n1.2
    exact absurd (h a b c
      (fun e => n1.1 (by rw [e]; exact List.mem_cons_self))
      (fun e => n1.1 (by rw [e]; exact List.mem_cons_of_mem _ List.mem_cons_self))
      (fun e => n2.1 (by rw [e]; exact List.mem_cons_self)) ha.2 hb.2 hc.2) (fun h => h)

/-- two different members contribute separately to a double sum -/
theorem lsum2_two (l : List Nat) (G : Nat → Nat → Nat) (a b : Nat) (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b) :
    G a b + G b a ≤ lsum l (fun s => lsum l (fun s' => G s s')) := by
  have h1 : lsum l (fun s' => G a s') + lsum l (fun s' => G b s') ≤ lsum l (fun s => lsum l (fun s' => G s s')) :=
    lsum_two l (fun s => lsum l (fun s' => G s s')) a b ha hb hab
  have h2 : G a b ≤ lsum l (fun s' => G a s') := lsum_le_mem l (fun s' => G a s') b hb
  have h3 : G b a ≤ lsum l (fun s' => G b s') := lsum_le_mem l (fun s' => G b s') a ha
  omega

end Thr2Bound
