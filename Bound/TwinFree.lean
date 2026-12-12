import Bound.Twin3
import Bound.Final
/-! `no_twin_of_minimal`: a minimum-size circuit satisfies `NoTwin` (the content of the minimality facts M3 and M4 that the
    count needs).  `thr2_size_lower`: Theorem A, unconditional. -/
namespace Thr2Bound
open Thr2

theorem lsum_two_witness (l : List Nat) (hnd : l.Nodup) (f : Nat → Nat) (h : 2 ≤ lsum l f) :
    (∃ a ∈ l, 2 ≤ f a) ∨ (∃ a ∈ l, ∃ b ∈ l, a ≠ b ∧ 1 ≤ f a ∧ 1 ≤ f b) := by
  induction l with
  | nil => simp [lsum] at h
  | cons c l ih =>
    simp only [lsum] at h
    have hnd' := List.nodup_cons.mp hnd
    by_cases h2 : 2 ≤ f c
    · exact Or.inl ⟨c, List.mem_cons_self, h2⟩
    · by_cases h1 : f c = 1
      · obtain ⟨b, hb, hpb⟩ := lsum_pos l f (by omega)
        refine Or.inr ⟨c, List.mem_cons_self, b, List.mem_cons_of_mem _ hb, ?_, by omega, hpb⟩
        intro e; rw [e] at hnd'; exact hnd'.1 hb
      · rcases ih hnd'.2 (by omega) with ⟨a, ha, h3⟩ | ⟨a, ha, b, hb, h3⟩
        · exact Or.inl ⟨a, List.mem_cons_of_mem _ ha, h3⟩
        · exact Or.inr ⟨a, List.mem_cons_of_mem _ ha, b, List.mem_cons_of_mem _ hb, h3⟩

/-- a wire of fan-out at least 2 has two different slots -/
theorem two_slots {C : Circ} (hnd : C.ids.Nodup) {w : W} (h : 2 ≤ fan C w) :
    ∃ g1 ∈ C.ids, ∃ g2 ∈ C.ids, ∃ q1 q2, arg C g1 q1 = w ∧ arg C g2 q2 = w ∧ (g2 ≠ g1 ∨ q2 ≠ q1) := by
  have one : ∀ g, 1 ≤ slotc (C.defn g) w → ∃ q, arg C g q = w := by
    intro g hp
    simp only [slotc] at hp
    by_cases hl : (C.defn g).l = w
    · exact ⟨false, hl⟩
    · by_cases hr : (C.defn g).r = w
      · exact ⟨true, hr⟩
      · simp [hl, hr] at hp
  rcases lsum_two_witness C.ids hnd (fun g => slotc (C.defn g) w) h with ⟨a, ha, h2⟩ | ⟨a, ha, b, hb, hne, h1, h2⟩
  · simp only [slotc] at h2
    have hl : (C.defn a).l = w := by
      refine Classical.byContradiction fun hl => ?_
      simp only [hl, ite_false] at h2
      by_cases hr : (C.defn a).r = w
      · simp [hr] at h2
      · simp [hr] at h2
    have hr : (C.defn a).r = w := by
      refine Classical.byContradiction fun hr => ?_
      simp [hl, hr] at h2
    exact ⟨a, ha, a, ha, false, true, hl, hr, Or.inr (by simp)⟩
  · obtain ⟨q1, e1⟩ := one a h1
    obtain ⟨q2, e2⟩ := one b h2
    exact ⟨a, ha, b, hb, q1, q2, e1, e2, Or.inl (Ne.symm hne)⟩

theorem no_twin_of_minimal {n : Nat} {C : Circ} (X : Ctx n C) (hZ : C.ZF) (hI : C.InLt n)
    (hmin : ¬ Feasible n (C.size - 1)) : NoTwin C n := by
  intro x hx v hA hf2 h hand hterm
  apply hmin
  have hWF := X.wf
  have hTh := not_soft_and hand
  have hh : h ∈ C.ids := by
    obtain ⟨t, k, hf, hT⟩ := exists_term hWF (show 1 ≤ fan C v by omega)
    have := hterm t ⟨⟨k, hf⟩, hT⟩
    rw [this] at hf; exact feeds_mem hf
  obtain ⟨g1, hg1, g2, hg2, q1, q2, a1, a2, hne⟩ := two_slots hWF.1 (show 2 ≤ fan C v by omega)
  have route : ∀ g ∈ C.ids, ∀ q, arg C g q = v → g = h ∨ (Soft C g ∧ ∃ k, Feeds C (.gate g) h k) := by
    intro g hg q ha
    by_cases hs : Soft C g
    · right
      obtain ⟨t, k, hf, hT⟩ := exists_term hWF (show 1 ≤ fan C (.gate g) by rw [hs.2.1]; exact Nat.le_refl 1)
      have := hterm t ⟨⟨k, Feeds.via hg ha hs hf⟩, hT⟩
      rw [this] at hf
      exact ⟨hs, k, hf⟩
    · exact Or.inl (hterm g ⟨⟨q, Feeds.direct hg ha⟩, hs⟩)
  have bcases : ∀ a b : Bool, a = b ∨ a = !b := by intro a b; cases a <;> cases b <;> simp
  -- one direct slot and one slot behind a soft gate
  have mixed : ∀ (qa : Bool) (gb : Nat) (qb : Bool), arg C h qa = v → gb ∈ C.ids → arg C gb qb = v → Soft C gb →
      ∀ k, Feeds C (.gate gb) h k → Feasible n (C.size - 1) := by
    intro qa gb qb aa hgb ab hsb k hfb
    rcases bcases k qa with e | e
    · subst e
      exact twin_same_side X hZ hI hA hgb hsb ab hfb hTh hh aa (Or.inl (fun e => hTh (e ▸ hsb))) (Or.inl ⟨rfl, rfl⟩)
    · subst e
      exact twin_direct X hZ hI hh hand aa (Feeds.via hgb ab hsb hfb)
  rcases route g1 hg1 q1 a1 with e1 | ⟨hs1, k1, hf1⟩
  · rcases route g2 hg2 q2 a2 with e2 | ⟨hs2, k2, hf2'⟩
    · subst e1; subst e2
      have hq : q2 = !q1 := by
        rcases hne with h0 | h0
        · exact absurd rfl h0
        · cases q1 <;> cases q2 <;> simp_all
      subst hq
      exact twin_direct X hZ hI hh hand a1 (Feeds.direct hh a2)
    · subst e1
      exact mixed q1 g2 q2 a1 hg2 a2 hs2 k2 hf2'
  · rcases route g2 hg2 q2 a2 with e2 | ⟨hs2, k2, hf2'⟩
    · subst e2
      exact mixed q2 g1 q1 a2 hg1 a1 hs1 k1 hf1
    · rcases bcases k2 k1 with e | e
      · subst e
        exact twin_same_side X hZ hI hA hg1 hs1 a1 hf1 hTh hg2 a2 hne (Or.inr ⟨hs2, hf2'⟩)
      · subst e
        have hgne : g1 ≠ g2 := by
          intro e; subst e
          have := (term_unique hf1 hf2' hs1.2.1 hTh hTh).2
          cases k1 <;> cases this
        exact twin_opposite X hZ hI (fun m hm => by rw [hm] at hA; exact atom_not_soft hA) hg1 hg2 hs1 hs2 hgne a1 a2
          hf1 hf2' hand

/-- Theorem A: every minimum-size monotone circuit for threshold-2 on n >= 3 inputs has size 2n + F - 2 with
    2n <= F^2 + 7F + 10, i.e. size >= 2n + sqrt(2n + 9/4) - 11/2. -/
theorem thr2_size_lower (n : Nat) (hn : 3 ≤ n) (C : Circ) (hC : C.Computes (thr2P n)) (hZ : C.ZF) (hI : C.InLt n)
    (hmin : ¬ Feasible n (C.size - 1)) : ∃ F, C.size + 2 = 2 * n + F ∧ 2 * n ≤ F * F + 7 * F + 10 :=
  thr2_size_lower_cond n hn C hC hZ hI hmin (no_twin_of_minimal (ctx_of_minimal n hn C hC hZ hI hmin) hZ hI hmin)

end Thr2Bound
