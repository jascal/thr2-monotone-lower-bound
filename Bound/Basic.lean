import Bound.Prop1
import Circuits.Tight3
/-! Basic toolkit for the threshold-2 bound: operand slots, a propagation lemma that tolerates "free" gates (gates whose
    defining equation is not assumed, used for the forced state), existence / uniqueness / monotonicity of valuations,
    the chosen valuation `val C a`, and the values of the output of a circuit computing threshold-2. -/
namespace Thr2Bound
open Thr2

/-- all inputs 0 -/
def e0 : Nat → Bool := fun _ => false
/-- exactly input x is 1 -/
def e1 (x : Nat) : Nat → Bool := fun j => decide (j = x)
/-- exactly inputs x and y are 1 -/
def e2 (x y : Nat) : Nat → Bool := fun j => decide (j = x ∨ j = y)

/-- operand of gate g on side k (false = left, true = right) -/
def arg (C : Circ) (g : Nat) (k : Bool) : W := if k then (C.defn g).r else (C.defn g).l

theorem reads_of_arg {C : Circ} {g : Nat} {k : Bool} {w : W} (h : arg C g k = w) : (C.defn g).reads w := by
  cases k with
  | false => exact Or.inl h
  | true => exact Or.inr h

theorem arg_of_reads {C : Circ} {g : Nat} {w : W} (h : (C.defn g).reads w) : ∃ k, arg C g k = w := by
  rcases h with h | h
  · exact ⟨false, h⟩
  · exact ⟨true, h⟩

theorem evalG_and {a v : Nat → Bool} {C : Circ} {g : Nat} (h : (C.defn g).op = .and) (k : Bool) :
    evalG a v (C.defn g) = (evalW a v (arg C g k) && evalW a v (arg C g (!k))) := by
  unfold evalG; rw [h]
  cases k with
  | false => simp [arg]
  | true => simp [arg, Bool.and_comm]

theorem evalG_or {a v : Nat → Bool} {C : Circ} {g : Nat} (h : (C.defn g).op = .or) (k : Bool) :
    evalG a v (C.defn g) = (evalW a v (arg C g k) || evalW a v (arg C g (!k))) := by
  unfold evalG; rw [h]
  cases k with
  | false => simp [arg]
  | true => simp [arg, Bool.or_comm]

theorem op_cases (g : Gate) : g.op = .and ∨ g.op = .or := by
  cases h : g.op with
  | and => exact Or.inl rfl
  | or => exact Or.inr rfl

/-- Lemma 1 (propagation) with free gates: `Free` gates need not satisfy their equation, but must be terminals. -/
theorem propagate_free (C : Circ) (hWF : C.WF) (a a' v v' : Nat → Bool) (Free : Nat → Prop)
    (hv : ∀ id ∈ C.ids, ¬ Free id → v id = evalG a v (C.defn id))
    (hv' : ∀ id ∈ C.ids, ¬ Free id → v' id = evalG a' v' (C.defn id))
    (Dx : Nat → Prop) (Core Inner Term : Nat → Prop) (Exit : W → Prop)
    (HF : ∀ id, Free id → Term id)
    (H0 : ∀ j, ¬ Dx j → a j = a' j)
    (H1 : ∀ id ∈ C.ids, ∀ o : W, (C.defn id).reads o →
        ((∃ j, o = .inp j ∧ Dx j) ∨ (∃ m, o = .gate m ∧ Core m)) → Exit o ∨ Core id)
    (H2 : ∀ id ∈ C.ids, ∀ o : W, Exit o → (C.defn id).reads o → Inner id ∨ Term id)
    (H3 : ∀ id ∈ C.ids, ∀ m, Inner m → (C.defn id).reads (.gate m) → Inner id ∨ Term id) :
    ∀ g ∈ C.ids, ¬ Core g → ¬ Inner g → (∀ t, Term t → Reaches C t g → v t = v' t) → v g = v' g := by
  obtain ⟨hnd, rk, hrk, hout⟩ := hWF
  have key : ∀ N, ∀ g ∈ C.ids, rk g < N → ¬ Core g → ¬ Inner g →
      (∀ t, Term t → Reaches C t g → v t = v' t) → v g = v' g := by
    intro N
    induction N with
    | zero => intro g _ h; exact absurd h (Nat.not_lt_zero _)
    | succ N ih =>
      intro g hg hN hC hI hT
      by_cases hTg : Term g
      · exact hT g hTg (Reaches.refl g)
      · have hop : ∀ o : W, (C.defn g).reads o → evalW a v o = evalW a' v' o := by
          intro o ho
          cases o with
          | zero => rfl
          | inp j =>
            by_cases hD : Dx j
            · rcases H1 g hg (.inp j) ho (Or.inl ⟨j, rfl, hD⟩) with hE | hE
              · rcases H2 g hg _ hE ho with h | h
                · exact absurd h hI
                · exact absurd h hTg
              · exact absurd hE hC
            · exact H0 j hD
          | gate m =>
            by_cases hCm : Core m
            · rcases H1 g hg (.gate m) ho (Or.inr ⟨m, rfl, hCm⟩) with hE | hE
              · rcases H2 g hg _ hE ho with h | h
                · exact absurd h hI
                · exact absurd h hTg
              · exact absurd hE hC
            · by_cases hIm : Inner m
              · rcases H3 g hg m hIm ho with h | h
                · exact absurd h hI
                · exact absurd h hTg
              · by_cases hEm : Exit (.gate m)
                · rcases H2 g hg _ hEm ho with h | h
                  · exact absurd h hI
                  · exact absurd h hTg
                · obtain ⟨hmem, hlt⟩ := hrk g hg m ho
                  have := ih m hmem (by omega) hCm hIm (fun t ht hr => hT t ht (Reaches.step hg ho hr))
                  simpa [evalW] using this
        have hnF : ¬ Free g := fun hf => hTg (HF g hf)
        have e1 := hv g hg hnF
        have e2 := hv' g hg hnF
        have hl := hop (C.defn g).l (Or.inl rfl)
        have hr := hop (C.defn g).r (Or.inr rfl)
        have : evalG a v (C.defn g) = evalG a' v' (C.defn g) := by
          unfold evalG; rw [hl, hr]
        rw [e1, e2, this]
  intro g hg
  exact key (rk g + 1) g hg (Nat.lt_succ_self _)

/-- two valuations of the same input that agree on the free gates agree everywhere -/
theorem val_unique_free (C : Circ) (hWF : C.WF) (a v v' : Nat → Bool) (Free : Nat → Prop)
    (hv : ∀ id ∈ C.ids, ¬ Free id → v id = evalG a v (C.defn id))
    (hv' : ∀ id ∈ C.ids, ¬ Free id → v' id = evalG a v' (C.defn id))
    (hF : ∀ id, Free id → v id = v' id) : ∀ g ∈ C.ids, v g = v' g := by
  intro g hg
  exact propagate_free C hWF a a v v' Free hv hv' (fun _ => False) (fun _ => False) (fun _ => False) Free (fun _ => False)
    (fun _ h => h) (fun _ _ => rfl)
    (fun _ _ _ _ h => by rcases h with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> exact absurd h id)
    (fun _ _ _ h _ => absurd h id) (fun _ _ _ h _ => absurd h id) g hg id id (fun t ht _ => hF t ht)

theorem sat_unique (C : Circ) (hWF : C.WF) (a v v' : Nat → Bool) (hv : C.Sat a v) (hv' : C.Sat a v') :
    ∀ g ∈ C.ids, v g = v' g :=
  val_unique_free C hWF a v v' (fun _ => False) (fun id hid _ => hv id hid) (fun id hid _ => hv' id hid)
    (fun _ h => absurd h id)

theorem evalW_mono (a a' v v' : Nat → Bool) (o : W) (ha : ∀ j, a j = true → a' j = true)
    (hg : ∀ m, o = .gate m → v m = true → v' m = true) : evalW a v o = true → evalW a' v' o = true := by
  cases o with
  | zero => intro h; exact h
  | inp j => exact ha j
  | gate m => exact hg m rfl

theorem evalG_mono (a a' v v' : Nat → Bool) (g : Gate)
    (h : ∀ o, g.reads o → evalW a v o = true → evalW a' v' o = true) : evalG a v g = true → evalG a' v' g = true := by
  have hl := h g.l (Or.inl rfl)
  have hr := h g.r (Or.inr rfl)
  unfold evalG
  cases g.op with
  | and =>
    simp only [Bool.and_eq_true]
    intro ⟨h1, h2⟩; exact ⟨hl h1, hr h2⟩
  | or =>
    simp only [Bool.or_eq_true]
    intro h1
    rcases h1 with h1 | h1
    · exact Or.inl (hl h1)
    · exact Or.inr (hr h1)

/-- monotonicity of valuations (with free gates) -/
theorem mono_free (C : Circ) (hWF : C.WF) (a a' v v' : Nat → Bool) (Free : Nat → Prop)
    (hv : ∀ id ∈ C.ids, ¬ Free id → v id = evalG a v (C.defn id))
    (hv' : ∀ id ∈ C.ids, ¬ Free id → v' id = evalG a' v' (C.defn id))
    (ha : ∀ j, a j = true → a' j = true)
    (hF : ∀ id ∈ C.ids, Free id → v id = true → v' id = true) :
    ∀ g ∈ C.ids, v g = true → v' g = true := by
  obtain ⟨hnd, rk, hrk, hout⟩ := hWF
  have key : ∀ N, ∀ g ∈ C.ids, rk g < N → v g = true → v' g = true := by
    intro N
    induction N with
    | zero => intro g _ h; exact absurd h (Nat.not_lt_zero _)
    | succ N ih =>
      intro g hg hN
      by_cases hFg : Free g
      · exact hF g hg hFg
      · rw [hv g hg hFg, hv' g hg hFg]
        apply evalG_mono
        intro o ho
        apply evalW_mono a a' v v' o ha
        intro m hm
        subst hm
        obtain ⟨hmem, hlt⟩ := hrk g hg m ho
        exact ih m hmem (by omega)
  intro g hg
  exact key (rk g + 1) g hg (Nat.lt_succ_self _)

theorem exists_rank_bound (l : List Nat) (rk : Nat → Nat) : ∃ N, ∀ a ∈ l, rk a < N := by
  induction l with
  | nil => exact ⟨0, fun a h => by cases h⟩
  | cons b l ih =>
    obtain ⟨N, hN⟩ := ih
    refine ⟨N + rk b + 1, fun a ha => ?_⟩
    rcases List.mem_cons.mp ha with h | h
    · subst h; omega
    · have := hN a h; omega

open Classical in
/-- one step of the bottom-up construction of a valuation -/
noncomputable def updv (Free : Nat → Prop) (f v nv : Nat → Bool) (rk : Nat → Nat) (N : Nat) : Nat → Bool :=
  fun id => if Free id then f id else if rk id = N then nv id else v id

/-- existence of a valuation with prescribed values on a set of free gates -/
theorem exists_val_free (C : Circ) (hWF : C.WF) (a : Nat → Bool) (Free : Nat → Prop) (f : Nat → Bool) :
    ∃ v, (∀ id, Free id → v id = f id) ∧ ∀ id ∈ C.ids, ¬ Free id → v id = evalG a v (C.defn id) := by
  obtain ⟨hnd, rk, hrk, hout⟩ := hWF
  have key : ∀ N, ∃ v : Nat → Bool, (∀ id, Free id → v id = f id) ∧
      ∀ id ∈ C.ids, ¬ Free id → rk id < N → v id = evalG a v (C.defn id) := by
    intro N
    induction N with
    | zero => exact ⟨f, fun _ _ => rfl, fun _ _ _ h => absurd h (Nat.not_lt_zero _)⟩
    | succ N ih =>
      obtain ⟨v, hvF, hv⟩ := ih
      refine ⟨updv Free f v (fun id => evalG a v (C.defn id)) rk N, ?_, ?_⟩
      · intro id hid; simp [updv, hid]
      · intro id hid hnF hlt
        have hcong : evalG a v (C.defn id) =
            evalG a (updv Free f v (fun id => evalG a v (C.defn id)) rk N) (C.defn id) := by
          apply evalG_congr
          intro m hm
          obtain ⟨hmem, hmlt⟩ := hrk id hid m hm
          by_cases hFm : Free m
          · simp [updv, hFm, hvF m hFm]
          · have : rk m ≠ N := by omega
            simp [updv, hFm, this]
        rw [← hcong]
        by_cases hN : rk id = N
        · simp [updv, hnF, hN]
        · have h1 := hv id hid hnF (by omega)
          simp [updv, hnF, hN, h1]
  obtain ⟨N, hN⟩ := exists_rank_bound C.ids rk
  obtain ⟨v, hvF, hv⟩ := key N
  exact ⟨v, hvF, fun id hid hnF => hv id hid hnF (hN id hid)⟩

theorem exists_sat (C : Circ) (hWF : C.WF) (a : Nat → Bool) : ∃ v, C.Sat a v := by
  obtain ⟨v, _, hv⟩ := exists_val_free C hWF a (fun _ => False) (fun _ => false)
  exact ⟨v, fun g hg => hv g hg (fun h => h)⟩

/-- the chosen valuation of circuit C on input a -/
noncomputable def val (C : Circ) (a : Nat → Bool) : Nat → Bool :=
  open Classical in if h : ∃ v, C.Sat a v then Classical.choose h else fun _ => false

theorem val_sat (C : Circ) (hWF : C.WF) (a : Nat → Bool) : C.Sat a (val C a) := by
  have h := exists_sat C hWF a
  unfold val
  split
  · rename_i h'; exact Classical.choose_spec h'
  · rename_i h'; exact absurd h h'

/-- all gates are 0 on the all-zero input -/
theorem val_zero (C : Circ) (hWF : C.WF) : ∀ g ∈ C.ids, val C e0 g = false := by
  have hz : C.Sat e0 (fun _ => false) := by
    intro id _
    have hw : ∀ o : W, evalW e0 (fun _ => false) o = false := by
      intro o; cases o <;> rfl
    unfold evalG
    cases (C.defn id).op <;> simp [hw]
  intro g hg
  exact sat_unique C hWF e0 _ _ (val_sat C hWF e0) hz g hg

theorem val_mono (C : Circ) (hWF : C.WF) (a a' : Nat → Bool) (ha : ∀ j, a j = true → a' j = true) :
    ∀ g ∈ C.ids, val C a g = true → val C a' g = true :=
  mono_free C hWF a a' _ _ (fun _ => False) (fun id hid _ => val_sat C hWF a id hid)
    (fun id hid _ => val_sat C hWF a' id hid) ha (fun _ _ h => absurd h id)

theorem e1_le_e2 (x y : Nat) : ∀ j, e1 x j = true → e2 x y j = true := by
  intro j; simp only [e1, e2, decide_eq_true_eq]; intro h; exact Or.inl h

theorem e1_le_e2' (x y : Nat) : ∀ j, e1 y j = true → e2 x y j = true := by
  intro j; simp only [e1, e2, decide_eq_true_eq]; intro h; exact Or.inr h

theorem e0_le (a : Nat → Bool) : ∀ j, e0 j = true → a j = true := by
  intro j h; simp [e0] at h

theorem e1_e2_off (x y : Nat) : ∀ j, ¬ j = y → e1 x j = e2 x y j := by
  intro j h; simp [e1, e2, h]

theorem e0_e1_off (x : Nat) : ∀ j, ¬ j = x → e0 j = e1 x j := by
  intro j h; simp [e0, e1, h]

/-- wires: value of a wire under the chosen valuation -/
noncomputable def wval (C : Circ) (a : Nat → Bool) (o : W) : Bool := evalW a (val C a) o

theorem wval_mono (C : Circ) (hWF : C.WF) (a a' : Nat → Bool) (ha : ∀ j, a j = true → a' j = true)
    (g : Nat) (hg : g ∈ C.ids) (o : W) (ho : (C.defn g).reads o) : wval C a o = true → wval C a' o = true := by
  apply evalW_mono a a' _ _ o ha
  intro m hm; subst hm
  obtain ⟨_, rk, hrk, _⟩ := hWF
  exact val_mono C ⟨‹_›, rk, hrk, ‹_›⟩ a a' ha m (hrk g hg m ho).1

end Thr2Bound
