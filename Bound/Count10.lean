import Bound.Ident
import Bound.Forced
/-! Lemma 10 of the report (private part), by one global count of operand slots in the forced state instead of the per-tree
    induction of Lemma 9:  the number of root-AND atoms at s whose AND gate is 1 on their own input ("private AND gates") is at
    most 1 + sum over gates b that are 1 in the forced state of s of (fan-out(b) - 1).
    Also: a gate that is 1 in the forced state of s is at or above s, so loudness is acyclic. -/
namespace Thr2Bound
open Thr2

/-- excess fan-out of a gate -/
def ex (C : Circ) (g : Nat) : Nat := fan C (.gate g) - 1

/-- the excess fan-out of the loud set of s: sum of (fan-out - 1) over the gates that are 1 in the forced state of s -/
noncomputable def loudExcess (C : Circ) (s : Nat) : Nat := lsum C.ids (fun b => ind (fval C s b = true) * ex C b)

/-- h is the private AND gate of input x at s -/
def Priv (C : Circ) (s x h : Nat) : Prop := ∃ v k, RootAnd C s x v h k ∧ val C (e1 x) h = true

theorem length_le_lsum_inj (l : List Nat) (G : Nat → Nat → Prop) :
    ∀ L : List Nat, L.Nodup → (∀ x ∈ L, ∃ g ∈ l, G x g) → (∀ x ∈ L, ∀ x' ∈ L, ∀ g, G x g → G x' g → x = x') →
      L.length ≤ lsum l (fun g => ind (∃ x ∈ L, G x g)) := by
  intro L
  induction L with
  | nil => intro _ _ _; exact Nat.zero_le _
  | cons a L ih =>
    intro hnd hex hinj
    have hc := List.nodup_cons.mp hnd
    have h1 := ih hc.2 (fun x hx => hex x (List.mem_cons_of_mem _ hx))
      (fun x hx x' hx' g => hinj x (List.mem_cons_of_mem _ hx) x' (List.mem_cons_of_mem _ hx') g)
    obtain ⟨g0, hg0, hG0⟩ := hex a List.mem_cons_self
    have h2 : 1 ≤ lsum l (fun g => ind (G a g)) := by
      have := lsum_le_mem l (fun g => ind (G a g)) g0 hg0
      simp only [ind_pos hG0] at this
      exact this
    have h3 : lsum l (fun g => ind (∃ x ∈ L, G x g) + ind (G a g)) ≤ lsum l (fun g => ind (∃ x ∈ a :: L, G x g)) := by
      apply lsum_mono
      intro g _
      by_cases hA : G a g
      · have hno : ¬ ∃ x ∈ L, G x g := by
          rintro ⟨x, hx, hGx⟩
          have := hinj x (List.mem_cons_of_mem _ hx) a List.mem_cons_self g hGx hA
          rw [this] at hx; exact hc.1 hx
        rw [ind_neg hno, ind_pos hA, ind_pos ⟨a, List.mem_cons_self, hA⟩]; exact Nat.le_refl _
      · rw [ind_neg hA]
        exact ind_mono (fun ⟨x, hx, hGx⟩ => ⟨x, List.mem_cons_of_mem _ hx, hGx⟩)
    rw [lsum_add] at h3
    simp only [List.length_cons]
    omega

theorem Fw_forced (fv : Nat → Bool) (o : W) :
    Fw (fun m => ind (fv m = true)) (fun _ => 0) o = ind (evalW e0 fv o = true) := by
  cases o with
  | zero => simp [Fw, evalW, ind]
  | inp j => simp [Fw, evalW, e0, ind]
  | gate m => rfl

theorem ind_bool_and (a b : Bool) (p : Prop) (hp : p → a = true ∨ b = true) :
    ind p + ind ((a && b) = true) ≤ ind (a = true) + ind (b = true) := by
  by_cases h : p
  · rcases hp h with e | e <;> cases a <;> cases b <;> simp_all [ind]
  · cases a <;> cases b <;> simp_all [ind]

theorem ind_bool_or (a b : Bool) : ind ((a || b) = true) ≤ ind (a = true) + ind (b = true) := by
  cases a <;> cases b <;> simp [ind]

/-- Lemma 10, private part: any duplicate-free list of inputs with a private AND gate at s has length at most
    1 + (excess fan-out of the loud set of s). -/
theorem private_count {n : Nat} {C : Circ} (X : Ctx n C) {s : Nat} (hTs : ¬ Soft C s) (L : List Nat) (hL : L.Nodup)
    (hP : ∀ x ∈ L, x < n ∧ ∃ h, Priv C s x h) : L.length ≤ 1 + loudExcess C s := by
  cases L with
  | nil => exact Nat.zero_le _
  | cons x0 L0 =>
  have hWF := X.wf
  obtain ⟨hnd, rk, hrk, hout⟩ := X.wf
  obtain ⟨o, ho, hoi⟩ := X.out_gate
  -- the output is 0 in the forced state
  obtain ⟨hx0, h0, v0, k0, R0, _⟩ := hP x0 List.mem_cons_self
  obtain ⟨ks0, hfs0⟩ := R0.fs
  have hs : s ∈ C.ids := feeds_mem hfs0
  have hs1 : val C (e1 x0) s = true := or_fed_true hWF (e1 x0) hfs0 R0.hor (atom_true X hx0 R0.atom)
  have hfo : fval C s o = false := by
    cases h : fval C s o with
    | false => rfl
    | true =>
      have := forced_le hWF (e1 x0) s hs1 o hoi h
      rw [X.out_single ho x0] at this; cases this
  have hspec := fval_spec hWF s
  -- local inequality at every gate
  have loc : ∀ g ∈ C.ids, ind (∃ x ∈ x0 :: L0, Priv C s x g) + ind (fval C s g = true) ≤
      (Fw (fun m => ind (fval C s m = true)) (fun _ => 0) (C.defn g).l +
       Fw (fun m => ind (fval C s m = true)) (fun _ => 0) (C.defn g).r) + ind (g = s) := by
    intro g hg
    rw [Fw_forced, Fw_forced]
    by_cases hgs : g = s
    · have hno : ¬ ∃ x ∈ x0 :: L0, Priv C s x g := by
        rintro ⟨x, _, v, k, R, _⟩
        have := R.hand; rw [hgs, R.hor] at this; cases this
      rw [ind_neg hno, ind_pos hgs]
      have := ind_le_one (fval C s g = true); omega
    · rw [ind_neg hgs, hspec.2 g hg hgs]
      rcases op_cases (C.defn g) with hand | hor
      · have e : evalG e0 (fval C s) (C.defn g)
            = (evalW e0 (fval C s) (C.defn g).l && evalW e0 (fval C s) (C.defn g).r) := by
          unfold evalG; rw [hand]
        rw [e]
        apply ind_bool_and
        rintro ⟨x, hx, v, k, R, hp⟩
        obtain ⟨m, hm, _, hfm⟩ := private_other_side_forced X (hP x hx).1 R hTs hp
        cases k with
        | false =>
          right
          have : (C.defn g).r = .gate m := hm
          rw [this]; exact hfm
        | true =>
          left
          have : (C.defn g).l = .gate m := hm
          rw [this]; exact hfm
      · have e : evalG e0 (fval C s) (C.defn g)
            = (evalW e0 (fval C s) (C.defn g).l || evalW e0 (fval C s) (C.defn g).r) := by
          unfold evalG; rw [hor]
        rw [e]
        have hno : ¬ ∃ x ∈ x0 :: L0, Priv C s x g := by
          rintro ⟨x, _, v, k, R, _⟩
          have := R.hand; rw [hor] at this; cases this
        rw [ind_neg hno]
        have := ind_bool_or (evalW e0 (fval C s) (C.defn g).l) (evalW e0 (fval C s) (C.defn g).r)
        omega
  have sum1 := lsum_mono C.ids _ _ loc
  rw [lsum_add, lsum_add, lsum_ind_eq_mem C.ids hnd s hs,
    slot_double_count C 0 hnd (fun g hg m hr => (hrk g hg m hr).1) _ _ (fun _ _ _ _ => Or.inr rfl)] at sum1
  have hr0 : lsum (List.range 0) (fun j => (fun _ => 0) j * fan C (.inp j)) = 0 := rfl
  rw [hr0] at sum1
  -- sum of c * fan <= sum of c + loud excess
  have sum2 : lsum C.ids (fun m => ind (fval C s m = true) * fan C (.gate m))
      ≤ lsum C.ids (fun m => ind (fval C s m = true)) + loudExcess C s := by
    unfold loudExcess
    rw [← lsum_add]
    apply lsum_mono
    intro m hm
    by_cases hf : fval C s m = true
    · have hmo : C.out ≠ .gate m := by
        rw [ho]; intro e; cases e; rw [hfo] at hf; cases hf
      have := X.fan_pos hm hmo
      rw [ind_pos hf]; unfold ex; omega
    · rw [ind_neg hf]; simp
  -- the private gates are distinct
  have sum3 := length_le_lsum_inj C.ids (fun x g => Priv C s x g) (x0 :: L0) hL
    (fun x hx => by
      obtain ⟨_, h, v, k, R, hp⟩ := hP x hx
      exact ⟨h, feeds_mem R.fh, v, k, R, hp⟩)
    (fun x hx x' hx' g hG hG' => by
      refine Classical.byContradiction fun hne => ?_
      obtain ⟨v, k, R, _⟩ := hG
      obtain ⟨v', k', R', hp'⟩ := hG'
      exact private_distinct X (hP x hx).1 (hP x' hx').1 hne R R' hp')
  omega

/-- a gate that is 1 in the forced state of s is at or above s -/
theorem loud_above {C : Circ} (hWF : C.WF) (s : Nat) : ∀ g ∈ C.ids, fval C s g = true → Reaches C s g := by
  have hspec := fval_spec hWF s
  obtain ⟨hnd, rk, hrk, hout⟩ := hWF
  have key : ∀ N, ∀ g ∈ C.ids, rk g < N → fval C s g = true → Reaches C s g := by
    intro N
    induction N with
    | zero => intro g _ h; exact absurd h (Nat.not_lt_zero _)
    | succ N ih =>
      intro g hg hN hf
      by_cases hgs : g = s
      · rw [hgs]; exact Reaches.refl s
      · rw [hspec.2 g hg hgs] at hf
        have hop : ∀ o : W, (C.defn g).reads o → evalW e0 (fval C s) o = true → Reaches C s g := by
          intro o ho hv
          cases o with
          | zero => simp [evalW] at hv
          | inp j => simp [evalW, e0] at hv
          | gate m =>
            obtain ⟨hm, hlt⟩ := hrk g hg m ho
            exact Reaches.step hg ho (ih m hm (by omega) hv)
        unfold evalG at hf
        rcases op_cases (C.defn g) with hand | hor
        · rw [hand] at hf
          simp only [Bool.and_eq_true] at hf
          exact hop _ (Or.inl rfl) hf.1
        · rw [hor] at hf
          simp only [Bool.or_eq_true] at hf
          rcases hf with h | h
          · exact hop _ (Or.inl rfl) h
          · exact hop _ (Or.inr rfl) h
  intro g hg
  exact key (rk g + 1) g hg (Nat.lt_succ_self _)

/-- loudness is acyclic: two different gates are not each 1 in the forced state of the other -/
theorem loud_acyclic {C : Circ} (hWF : C.WF) {s s' : Nat} (hs : s ∈ C.ids) (hs' : s' ∈ C.ids) (hne : s ≠ s')
    (h1 : fval C s s' = true) (h2 : fval C s' s = true) : False :=
  hne (reaches_antisymm hWF (loud_above hWF s s' hs' h1) (loud_above hWF s' s hs h2))

end Thr2Bound
