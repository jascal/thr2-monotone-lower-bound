import Bound.CountA
/-! Hypothesis hT1 of the count: root-root atoms inject into the unordered pairs of B* that are not loud (Lemmas 4 and 7,
    acyclicity of loudness):  2 (T1 + Q) + k <= k^2,  Q = number of loud ordered pairs of different gates of B*. -/
namespace Thr2Bound
open Thr2

/-- Q: number of ordered pairs (s, b) of different gates of B* with b loud for s -/
noncomputable def numLoud (C : Circ) (n : Nat) : Nat :=
  lsum C.ids (fun s => lsum C.ids (fun b => ind (Star C n s ∧ Star C n b ∧ b ≠ s ∧ fval C s b = true)))

theorem normal_two_or_terms {C : Circ} {x s s' : Nat} (hN : Normal C x) (h1 : OrT C (aw C x) s) (h2 : OrT C (aw C x) s')
    (hne : s ≠ s') : ∀ t, Term C (aw C x) t → t = s ∨ t = s' := by
  intro t ⟨⟨k, hf⟩, hT⟩
  obtain ⟨⟨k1, f1⟩, _, n1⟩ := h1
  obtain ⟨⟨k2, f2⟩, _, n2⟩ := h2
  rcases fan2_incidences hN.2 f1 f2 hf n1 n2 hT with e | e | e
  · exact absurd e.1 hne
  · exact Or.inl e.1.symm
  · exact Or.inr e.1.symm

theorem p1_pair_unique {n : Nat} {C : Circ} (X : Ctx n C) {x x' s s' : Nat} (hx : x < n) (hx' : x' < n)
    (hN : Normal C x) (hN' : Normal C x') (h1 : OrT C (aw C x) s) (h2 : OrT C (aw C x) s')
    (h1' : OrT C (aw C x') s) (h2' : OrT C (aw C x') s') (hne : s ≠ s') : x = x' := by
  refine Classical.byContradiction fun hxx => ?_
  refine atom_blocks_not_subset X hx hx' hxx hN.1 hN'.1 ?_
  intro t k ⟨hns, k2, hf2, _⟩
  rcases normal_two_or_terms hN' h1' h2' hne t ⟨⟨k2, hf2⟩, hns⟩ with e | e
  · subst e; obtain ⟨⟨k1, f1⟩, hor, _⟩ := h1; exact ⟨hns, k1, f1, Or.inl hor⟩
  · subst e; obtain ⟨⟨k1, f1⟩, hor, _⟩ := h2; exact ⟨hns, k1, f1, Or.inl hor⟩

/-- Lemma 7 for a root-root atom: the second gate is not loud for the first -/
theorem p1_not_loud {n : Nat} {C : Circ} (X : Ctx n C) {x s s' : Nat} (hx : x < n)
    (hN : Normal C x) (h1 : OrT C (aw C x) s) (h2 : OrT C (aw C x) s') (hne : s ≠ s') (hS : Star C n s) :
    fval C s s' = false := by
  obtain ⟨x', w, k', hx', hxx, hA', hfw⟩ := star_other hS x
  obtain ⟨k2, f2⟩ := h2.1
  exact root_root_not_loud X hx hx' (Ne.symm hxx) hN.1 hA' hfw hS.1 (feeds_mem f2) (normal_two_or_terms hN h1 h2 hne)

theorem count_hT1 {n : Nat} {C : Circ} (X : Ctx n C) :
    2 * (cnt1 C n + numLoud C n) + numStar C n ≤ numStar C n * numStar C n := by
  obtain ⟨hnd, _⟩ := X.wf
  have hWF := X.wf
  -- pointwise inequality for ordered pairs
  have pw : ∀ s ∈ C.ids, ∀ s' ∈ C.ids,
      lsum (List.range n) (fun x => ind (Normal C x ∧ OrT C (aw C x) s ∧ OrT C (aw C x) s' ∧ Star C n s ∧ Star C n s' ∧ s' ≠ s))
        + ind (Star C n s ∧ Star C n s' ∧ s' ≠ s ∧ fval C s s' = true)
        + ind (Star C n s' ∧ Star C n s ∧ s ≠ s' ∧ fval C s' s = true)
      ≤ ind (Star C n s ∧ Star C n s' ∧ s' ≠ s) := by
    intro s hs s' hs'
    by_cases hG : Star C n s ∧ Star C n s' ∧ s' ≠ s
    · obtain ⟨S1, S2, hne⟩ := hG
      have hA : lsum (List.range n) (fun x => ind (Normal C x ∧ OrT C (aw C x) s ∧ OrT C (aw C x) s' ∧ Star C n s ∧ Star C n s' ∧ s' ≠ s)) ≤ 1 := by
        apply lsum_ind_le_one _ List.nodup_range
        intro a ha b hb ⟨na, oa, oa', _⟩ ⟨nb, ob, ob', _⟩
        exact p1_pair_unique X (List.mem_range.mp ha) (List.mem_range.mp hb) na nb oa oa' ob ob' (Ne.symm hne)
      rw [ind_pos (show Star C n s ∧ Star C n s' ∧ s' ≠ s from ⟨S1, S2, hne⟩)]
      by_cases hex : ∃ x ∈ List.range n, Normal C x ∧ OrT C (aw C x) s ∧ OrT C (aw C x) s' ∧ Star C n s ∧ Star C n s' ∧ s' ≠ s
      · obtain ⟨x, hx, nx, ox, ox', _⟩ := hex
        have l1 := p1_not_loud X (List.mem_range.mp hx) nx ox ox' (Ne.symm hne) S1
        have l2 := p1_not_loud X (List.mem_range.mp hx) nx ox' ox hne S2
        have z1 : ind (Star C n s ∧ Star C n s' ∧ s' ≠ s ∧ fval C s s' = true) = 0 :=
          ind_neg (fun h => by have := h.2.2.2; rw [l1] at this; cases this)
        have z2 : ind (Star C n s' ∧ Star C n s ∧ s ≠ s' ∧ fval C s' s = true) = 0 :=
          ind_neg (fun h => by have := h.2.2.2; rw [l2] at this; cases this)
        rw [z1, z2]
        omega
      · have hz : lsum (List.range n) (fun x => ind (Normal C x ∧ OrT C (aw C x) s ∧ OrT C (aw C x) s' ∧ Star C n s ∧ Star C n s' ∧ s' ≠ s)) = 0 := by
          rw [← lsum_zero (List.range n)]
          apply lsum_congr
          intro a ha
          exact ind_neg (fun h => hex ⟨a, ha, h⟩)
        rw [hz]
        by_cases l1 : fval C s s' = true
        · have l2 : ¬ fval C s' s = true := fun l2 => loud_acyclic hWF hs hs' (Ne.symm hne) l1 l2
          have z2 : ind (Star C n s' ∧ Star C n s ∧ s ≠ s' ∧ fval C s' s = true) = 0 := ind_neg (fun h => l2 h.2.2.2)
          rw [z2]
          have := ind_le_one (Star C n s ∧ Star C n s' ∧ s' ≠ s ∧ fval C s s' = true); omega
        · have z1 : ind (Star C n s ∧ Star C n s' ∧ s' ≠ s ∧ fval C s s' = true) = 0 := ind_neg (fun h => l1 h.2.2.2)
          rw [z1]
          have := ind_le_one (Star C n s' ∧ Star C n s ∧ s ≠ s' ∧ fval C s' s = true); omega
    · have z0 : ind (Star C n s ∧ Star C n s' ∧ s' ≠ s) = 0 := ind_neg hG
      have z1 : ind (Star C n s ∧ Star C n s' ∧ s' ≠ s ∧ fval C s s' = true) = 0 :=
        ind_neg (fun h => hG ⟨h.1, h.2.1, h.2.2.1⟩)
      have z2 : ind (Star C n s' ∧ Star C n s ∧ s ≠ s' ∧ fval C s' s = true) = 0 :=
        ind_neg (fun h => hG ⟨h.2.1, h.1, Ne.symm h.2.2.1⟩)
      rw [z0, z1, z2]
      have hz : lsum (List.range n) (fun x => ind (Normal C x ∧ OrT C (aw C x) s ∧ OrT C (aw C x) s' ∧ Star C n s ∧ Star C n s' ∧ s' ≠ s)) = 0 := by
        rw [← lsum_zero (List.range n)]
        apply lsum_congr
        intro a _
        exact ind_neg (fun h => hG h.2.2.2)
      rw [hz]; exact Nat.le_refl _
  -- sum over ordered pairs
  have s1 := lsum_mono C.ids _ _ (fun s hs => lsum_mono C.ids _ _ (pw s hs))
  have e1 : ∀ s ∈ C.ids, lsum C.ids (fun s' =>
        lsum (List.range n) (fun x => ind (Normal C x ∧ OrT C (aw C x) s ∧ OrT C (aw C x) s' ∧ Star C n s ∧ Star C n s' ∧ s' ≠ s))
        + ind (Star C n s ∧ Star C n s' ∧ s' ≠ s ∧ fval C s s' = true)
        + ind (Star C n s' ∧ Star C n s ∧ s ≠ s' ∧ fval C s' s = true))
      = lsum (List.range n) (fun x => lsum C.ids (fun s' => ind (Normal C x ∧ OrT C (aw C x) s ∧ OrT C (aw C x) s' ∧ Star C n s ∧ Star C n s' ∧ s' ≠ s)))
        + lsum C.ids (fun s' => ind (Star C n s ∧ Star C n s' ∧ s' ≠ s ∧ fval C s s' = true))
        + lsum C.ids (fun s' => ind (Star C n s' ∧ Star C n s ∧ s ≠ s' ∧ fval C s' s = true)) := by
    intro s _
    rw [lsum_add, lsum_add, lsum_swap]
  rw [lsum_congr C.ids _ _ e1, lsum_add, lsum_add, lsum_swap C.ids (List.range n)] at s1
  -- the two loud sums are Q
  have q2 : lsum C.ids (fun s => lsum C.ids (fun s' => ind (Star C n s' ∧ Star C n s ∧ s ≠ s' ∧ fval C s' s = true)))
      = numLoud C n := by
    rw [lsum_swap]; rfl
  have q1 : lsum C.ids (fun s => lsum C.ids (fun s' => ind (Star C n s ∧ Star C n s' ∧ s' ≠ s ∧ fval C s s' = true)))
      = numLoud C n := rfl
  rw [q1, q2] at s1
  -- every root-root atom is counted twice
  have t1 : 2 * cnt1 C n ≤ lsum (List.range n) (fun x => lsum C.ids (fun s => lsum C.ids (fun s' =>
      ind (Normal C x ∧ OrT C (aw C x) s ∧ OrT C (aw C x) s' ∧ Star C n s ∧ Star C n s' ∧ s' ≠ s)))) := by
    unfold cnt1
    rw [← lsum_mul]
    apply lsum_mono
    intro x _
    by_cases hp : P1 C n x
    · obtain ⟨hN, s, s', hne, o1, o2, S1, S2⟩ := hp
      obtain ⟨k1, f1⟩ := o1.1
      obtain ⟨k2, f2⟩ := o2.1
      have := lsum2_two C.ids (fun s s' => ind (Normal C x ∧ OrT C (aw C x) s ∧ OrT C (aw C x) s' ∧ Star C n s ∧ Star C n s' ∧ s' ≠ s))
        s s' (feeds_mem f1) (feeds_mem f2) hne
      rw [ind_pos ⟨hN, o1, o2, S1, S2, Ne.symm hne⟩, ind_pos ⟨hN, o2, o1, S2, S1, hne⟩] at this
      rw [ind_pos ⟨hN, s, s', hne, o1, o2, S1, S2⟩]
      exact this
    · rw [ind_neg hp]; exact Nat.zero_le _
  -- the number of ordered pairs
  have g1 : lsum C.ids (fun s => lsum C.ids (fun s' => ind (Star C n s ∧ Star C n s' ∧ s' ≠ s))) + numStar C n
      ≤ numStar C n * numStar C n := by
    have row : ∀ s ∈ C.ids, lsum C.ids (fun s' => ind (Star C n s ∧ Star C n s' ∧ s' ≠ s)) + ind (Star C n s)
        ≤ numStar C n * ind (Star C n s) := by
      intro s hs
      by_cases hS : Star C n s
      · rw [ind_pos hS, Nat.mul_one]
        have : lsum C.ids (fun s' => ind (Star C n s ∧ Star C n s' ∧ s' ≠ s) + ind (s' = s)) ≤ numStar C n := by
          unfold numStar
          apply lsum_mono
          intro s' _
          by_cases e : s' = s
          · rw [ind_neg (fun h => h.2.2 e), ind_pos e, e, ind_pos hS]; exact Nat.le_refl _
          · rw [ind_neg e]; exact ind_mono (fun h => h.2.1)
        rw [lsum_add, lsum_ind_eq_mem C.ids hnd s hs] at this
        exact this
      · rw [ind_neg hS]
        have hz : lsum C.ids (fun s' => ind (Star C n s ∧ Star C n s' ∧ s' ≠ s)) = 0 := by
          rw [← lsum_zero C.ids]; apply lsum_congr; intro a _; exact ind_neg (fun h => hS h.1)
        rw [hz]; exact Nat.le_refl _
    have := lsum_mono C.ids _ _ row
    rw [lsum_add, lsum_mul] at this
    exact this
  omega

end Thr2Bound
