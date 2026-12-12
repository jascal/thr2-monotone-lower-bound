import Circuits.Helpers
namespace Thr2

theorem restrict_zero_reader (C : Circ) (m k : Nat) (h : (C.defn k).reads (.inp m)) :
    ((C.restrict m).defn k).l = .zero ∨ ((C.restrict m).defn k).r = .zero := by
  rcases h with h | h
  · left; simp [Circ.restrict, Gate.relabel, W.relabel, h]
  · right; simp [Circ.restrict, Gate.relabel, W.relabel, h]

theorem subst_zero_operand (g : Gate) (k : Nat) (w : W) (h : g.l = .zero ∨ g.r = .zero) :
    (g.subst k w).l = .zero ∨ (g.subst k w).r = .zero := by
  rcases h with h | h
  · left; simp [Gate.subst, W.subst, h]
  · right; simp [Gate.subst, W.subst, h]

/-- two successive zero-gate replacements -/
theorem two_steps (D : Circ) (P : (Nat → Bool) → Prop) (hD : D.Computes P) (N : Nat) (hI : D.InLt N)
    (k1 k2 : Nat) (hk1 : k1 ∈ D.ids) (hk2 : k2 ∈ D.ids) (h12 : k2 ≠ k1)
    (hz1 : (D.defn k1).l = .zero ∨ (D.defn k1).r = .zero)
    (hz2 : ((D.replace k1 (zw (D.defn k1))).defn k2).l = .zero ∨ ((D.replace k1 (zw (D.defn k1))).defn k2).r = .zero) :
    ∃ D2 : Circ, D2.Computes P ∧ D2.InLt N ∧ D2.size + 2 = D.size := by
  obtain ⟨hD1, hs1⟩ := replace_zero_step D P hD k1 hk1 hz1
  have hI1 := replace_InLt D N k1 _ hI hk1 (zw_reads _ hz1)
  have hk2' : k2 ∈ (D.replace k1 (zw (D.defn k1))).ids := by
    simp only [Circ.replace]; exact (List.mem_erase_of_ne h12).mpr hk2
  obtain ⟨hD2, hs2⟩ := replace_zero_step _ P hD1 k2 hk2' hz2
  exact ⟨_, hD2, replace_InLt _ N k2 _ hI1 hk2' (zw_reads _ hz2), by omega⟩

theorem finish_elim (n : Nat) (hn : 2 ≤ n) (D2 : Circ) (hc : D2.Computes (thr2P n)) (hI : D2.InLt n) :
    ∃ D : Circ, D.Computes (thr2P n) ∧ D.ZF ∧ D.InLt n ∧ D.size ≤ D2.size :=
  elim_zero (thr2P n) ⟨fun j => decide (j = 0 ∨ j = 1), thr2P_pair n 0 1 (by omega) (by omega) (by omega)⟩ n
    D2.size D2 rfl hc hI
end Thr2
