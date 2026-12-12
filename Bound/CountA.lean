import Bound.Classes
import Bound.Cube
/-! The quantities of the count and the first group of hypotheses of `count_final`:
    n <= T1 + T2 + T3 + T4 + H + 1,  T3 <= m0,  T4 <= 4,  k + m0 <= Eg,  Eg + H + 2n <= size + 2. -/
namespace Thr2Bound
open Thr2

/-- b is the gate-atom of some input below n -/
def GA (C : Circ) (n : Nat) (b : Nat) : Prop := ∃ y, y < n ∧ GateAtom C b y

/-- number of gates in B* -/
noncomputable def numStar (C : Circ) (n : Nat) : Nat := lsum C.ids (fun s => ind (Star C n s))
/-- number of single gates -/
noncomputable def numSingle (C : Circ) (n : Nat) : Nat := lsum C.ids (fun s => ind (Single C n s))
/-- Eg: total excess fan-out of the gates that are not gate-atoms -/
noncomputable def excessG (C : Circ) (n : Nat) : Nat := lsum C.ids (fun b => ex C b * ind (¬ GA C n b))
/-- H: total excess of the atoms over fan-out 2 -/
noncomputable def heavy (C : Circ) (n : Nat) : Nat := lsum (List.range n) (fun x => fan C (aw C x) - 2)
noncomputable def cnt1 (C : Circ) (n : Nat) : Nat := lsum (List.range n) (fun x => ind (P1 C n x))
noncomputable def cnt2 (C : Circ) (n : Nat) : Nat := lsum (List.range n) (fun x => ind (P2 C n x))
noncomputable def cnt3 (C : Circ) (n : Nat) : Nat := lsum (List.range n) (fun x => ind (P3 C n x))
noncomputable def cnt4 (C : Circ) (n : Nat) : Nat := lsum (List.range n) (fun x => ind (P4 C x))

theorem lsum_ind_guard (l : List Nat) (hnd : l.Nodup) (p : Prop) (Qp : Nat → Prop)
    (h : p → ∀ a ∈ l, ∀ b ∈ l, Qp a → Qp b → a = b) : lsum l (fun a => ind (p ∧ Qp a)) ≤ ind p := by
  by_cases hp : p
  · rw [ind_pos hp]
    apply lsum_ind_le_one l hnd
    intro a ha b hb ⟨_, qa⟩ ⟨_, qb⟩
    exact h hp a ha b hb qa qb
  · have : lsum l (fun a => ind (p ∧ Qp a)) = 0 := by
      rw [← lsum_zero l]; apply lsum_congr; intro a _; exact ind_neg (fun h => hp h.1)
    rw [this]; exact Nat.zero_le _

/-- hypothesis hn of the count: every input is lost, heavy, or in one of the four classes -/
theorem count_hn {n : Nat} {C : Circ} (X : Ctx n C) (hNT : NoTwin C n) :
    n ≤ cnt1 C n + cnt2 C n + cnt3 C n + cnt4 C n + heavy C n + 1 := by
  have pt : ∀ x ∈ List.range n, 1 ≤ ind (P1 C n x) + ind (P2 C n x) + ind (P3 C n x) + ind (P4 C x)
      + (fan C (aw C x) - 2) + ind (Lost C x) := by
    intro x hx
    rcases classify X hNT (List.mem_range.mp hx) with h | h | h | h | h | h
    · rw [ind_pos h]; omega
    · have := h.2; omega
    · rw [ind_pos h]; omega
    · rw [ind_pos h]; omega
    · rw [ind_pos h]; omega
    · rw [ind_pos h]; omega
  have h1 := lsum_mono (List.range n) (fun _ => 1) _ pt
  rw [lsum_one, List.length_range, lsum_add, lsum_add, lsum_add, lsum_add, lsum_add] at h1
  have h2 := lost_count X
  unfold cnt1 cnt2 cnt3 cnt4 heavy
  omega

/-- an OR gate (not soft) fed by an atom is not the output, not a gate-atom, and has excess fan-out at least 1 -/
theorem fed_or_facts {n : Nat} {C : Circ} (X : Ctx n C) {x s : Nat} {v : W} {k : Bool} (hx : x < n) (hA : Atom C x v)
    (hf : Feeds C v s k) (hor : (C.defn s).op = .or) (hT : ¬ Soft C s) : ¬ GA C n s ∧ 1 ≤ ex C s := by
  refine ⟨fun ⟨y, hy, hG⟩ => atom_not_feed_gate_atom X hx hy hA hG hf, ?_⟩
  have hne : C.out ≠ .gate s := fun ho => atom_not_feed_out X hx hA ho hor hf
  have := X.branch_of_not_soft (feeds_mem hf) hne hor hT
  unfold ex; omega

theorem star_facts {n : Nat} {C : Circ} (X : Ctx n C) {s : Nat} (hS : Star C n s) : s ∈ C.ids ∧ ¬ GA C n s ∧ 1 ≤ ex C s := by
  obtain ⟨hor, hT, x, _, v, _, k, _, hx, _, _, hA, _, hf, _⟩ := hS
  exact ⟨feeds_mem hf, fed_or_facts X hx hA hf hor hT⟩

theorem single_facts {n : Nat} {C : Circ} (X : Ctx n C) {s : Nat} (hS : Single C n s) : ¬ GA C n s ∧ 1 ≤ ex C s := by
  obtain ⟨hor, hT, ⟨x, v, k, hx, hA, hf⟩, _⟩ := hS
  exact fed_or_facts X hx hA hf hor hT

/-- hypothesis hk of the count: k + m0 <= Eg -/
theorem count_hk {n : Nat} {C : Circ} (X : Ctx n C) : numStar C n + numSingle C n ≤ excessG C n := by
  unfold numStar numSingle excessG
  rw [← lsum_add]
  apply lsum_mono
  intro b _
  by_cases h1 : Star C n b
  · have h2 : ¬ Single C n b := fun h => h.2.2.2 h1
    obtain ⟨_, f1, f2⟩ := star_facts X h1
    rw [ind_pos h1, ind_neg h2, ind_pos f1]; omega
  · by_cases h2 : Single C n b
    · obtain ⟨f1, f2⟩ := single_facts X h2
      rw [ind_neg h1, ind_pos h2, ind_pos f1]; omega
    · rw [ind_neg h1, ind_neg h2]; exact Nat.zero_le _

/-- hypothesis hT3 of the count: T3 <= m0 -/
theorem count_hT3 {n : Nat} {C : Circ} (X : Ctx n C) : cnt3 C n ≤ numSingle C n := by
  obtain ⟨hnd, _⟩ := X.wf
  have h1 : cnt3 C n ≤ lsum (List.range n) (fun x => lsum C.ids (fun s => ind (Single C n s ∧ (Normal C x ∧ OrT C (aw C x) s)))) := by
    unfold cnt3
    apply lsum_mono
    intro x _
    by_cases h : P3 C n x
    · obtain ⟨hN, s, hO, hS⟩ := h
      obtain ⟨k, hf⟩ := hO.1
      have h5 : ind (Single C n s ∧ (Normal C x ∧ OrT C (aw C x) s))
          ≤ lsum C.ids (fun s => ind (Single C n s ∧ (Normal C x ∧ OrT C (aw C x) s))) :=
        lsum_le_mem C.ids (fun s => ind (Single C n s ∧ (Normal C x ∧ OrT C (aw C x) s))) s (feeds_mem hf)
      rw [ind_pos ⟨hS, hN, hO⟩] at h5
      rw [ind_pos ⟨hN, s, hO, hS⟩]; exact h5
    · rw [ind_neg h]; exact Nat.zero_le _
  rw [lsum_swap] at h1
  refine Nat.le_trans h1 ?_
  unfold numSingle
  apply lsum_mono
  intro s _
  apply lsum_ind_guard _ List.nodup_range
  intro hS a ha b hb ⟨hNa, ⟨ka, hfa⟩, hor, hT⟩ ⟨hNb, ⟨kb, hfb⟩, _, _⟩
  refine Classical.byContradiction fun hne => ?_
  exact hS.2.2.2 ⟨hor, hT, a, b, _, _, ka, kb, List.mem_range.mp ha, List.mem_range.mp hb, hne, hNa.1, hNb.1, hfa, hfb⟩

/-- literals of an AND-AND atom -/
def Has4 (C : Circ) (x g : Nat) (σ : Bool) : Prop := P4 C x ∧ Feeds C (aw C x) g σ ∧ (C.defn g).op = .and

theorem has4_T (C : Circ) : ∀ A g g' g'' σ σ' σ'', Has4 C A g σ → Has4 C A g' σ' → Has4 C A g'' σ'' →
    g = g' ∨ g = g'' ∨ g' = g'' := by
  intro A g g' g'' σ σ' σ'' ⟨hP, h1, a1⟩ ⟨_, h2, a2⟩ ⟨_, h3, a3⟩
  rcases fan2_incidences hP.1.2 h1 h2 h3 (not_soft_and a1) (not_soft_and a2) (not_soft_and a3) with e | e | e
  · exact Or.inl e.1
  · exact Or.inr (Or.inl e.1)
  · exact Or.inr (Or.inr e.1)

theorem has4_U (C : Circ) : ∀ A g σ σ', Has4 C A g σ → Has4 C A g σ' → σ = σ' := by
  intro A g σ σ' ⟨hP, h1, a1⟩ ⟨_, h2, _⟩
  refine Classical.byContradiction fun hne => ?_
  obtain ⟨hN, _, h, h', k, k', hhh, fh, fh', ah, ah'⟩ := hP
  have ns := not_soft_and a1
  by_cases e : h = g
  · rcases fan2_incidences hN.2 h1 h2 fh' ns ns (not_soft_and ah') with e' | e' | e'
    · exact hne e'.2
    · exact hhh (e.trans e'.1)
    · exact hhh (e.trans e'.1)
  · rcases fan2_incidences hN.2 h1 h2 fh ns ns (not_soft_and ah) with e' | e' | e'
    · exact hne e'.2
    · exact e e'.1.symm
    · exact e e'.1.symm

theorem has4_conf {n : Nat} {C : Circ} (X : Ctx n C) {a b : Nat} (ha : a < n) (hb : b < n) (hab : a ≠ b)
    (pa : P4 C a) (pb : P4 C b) : Conf (Has4 C) a b := by
  rcases and_atoms_conflict X ha hb hab pa.1.1 pb.1.1 pa.2.1 pb.2.1 with ⟨t, k, hand, f1, f2⟩ | ⟨t, hand, f1, f2⟩ | ⟨t, hand, f1, f2⟩
  · exact ⟨t, k, ⟨pa, f1, hand⟩, ⟨pb, f2, hand⟩⟩
  · have := has4_U C a t false true ⟨pa, f1, hand⟩ ⟨pa, f2, hand⟩; cases this
  · have := has4_U C b t false true ⟨pb, f1, hand⟩ ⟨pb, f2, hand⟩; cases this

/-- hypothesis hT4 of the count (Lemma 5): at most four AND-AND atoms -/
theorem count_hT4 {n : Nat} {C : Circ} (X : Ctx n C) : cnt4 C n ≤ 4 := by
  unfold cnt4
  apply lsum_ind_le _ List.nodup_range
  intro L hL hmem
  match L, hL, hmem with
  | [], _, _ => simp
  | [_], _, _ => simp
  | [_, _], _, _ => simp
  | [_, _, _], _, _ => simp
  | [_, _, _, _], _, _ => simp
  | a :: b :: c :: d :: e :: L', hL, hmem =>
    have ma := hmem a (by simp)
    have mb := hmem b (by simp)
    have mc := hmem c (by simp)
    have md := hmem d (by simp)
    have me := hmem e (by simp)
    have n1 := List.nodup_cons.mp hL
    have n2 := List.nodup_cons.mp n1.2
    have n3 := List.nodup_cons.mp n2.2
    have n4 := List.nodup_cons.mp n3.2
    have cf : ∀ {p q : Nat}, (p ∈ List.range n ∧ P4 C p) → (q ∈ List.range n ∧ P4 C q) → p ≠ q → Conf (Has4 C) p q :=
      fun hp hq hpq => has4_conf X (List.mem_range.mp hp.1) (List.mem_range.mp hq.1) hpq hp.2 hq.2
    have E : ∃ g σ g' σ', g ≠ g' ∧ Has4 C a g σ ∧ Has4 C a g' σ' := by
      obtain ⟨_, _, h, h', k, k', hhh, fh, fh', ah, ah'⟩ := ma.2
      exact ⟨h, k, h', k', hhh, ⟨ma.2, fh, ah⟩, ⟨ma.2, fh', ah'⟩⟩
    exact absurd (cube_le_four (has4_U C) (has4_T C) a b c d e E
      (cf ma mb (fun h => n1.1 (by rw [h]; simp)))
      (cf ma mc (fun h => n1.1 (by rw [h]; simp)))
      (cf ma md (fun h => n1.1 (by rw [h]; simp)))
      (cf ma me (fun h => n1.1 (by rw [h]; simp)))
      (cf mb mc (fun h => n2.1 (by rw [h]; simp)))
      (cf mb md (fun h => n2.1 (by rw [h]; simp)))
      (cf mb me (fun h => n2.1 (by rw [h]; simp)))
      (cf mc md (fun h => n3.1 (by rw [h]; simp)))
      (cf mc me (fun h => n3.1 (by rw [h]; simp)))
      (cf md me (fun h => n4.1 (by rw [h]; simp)))) (fun h => h)

end Thr2Bound
