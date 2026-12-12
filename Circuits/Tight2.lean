import Circuits.Tight1
namespace Thr2

/-! An AND gate g reading input m, with a consumer h, and a third gate k reading m: deleting g, h, k when x_m := 0. -/

theorem restrict_op (C : Circ) (m g : Nat) : ((C.restrict m).defn g).op = (C.defn g).op := rfl

theorem restrict_reads_gate (C : Circ) (m h g : Nat) :
    ((C.restrict m).defn h).reads (.gate g) ↔ (C.defn h).reads (.gate g) :=
  relabel_reads_gate (C.defn h) m g

theorem and_reader_drop (n : Nat) (hn : 2 ≤ n) (C : Circ) (hC : C.Computes (thr2P (n + 1))) (hI : C.InLt (n + 1))
    (m : Nat) (hm : m < n + 1) (g h k : Nat) (hg : g ∈ C.ids) (hh : h ∈ C.ids) (hk : k ∈ C.ids)
    (hand : (C.defn g).op = .and) (rg : (C.defn g).reads (.inp m)) (hread : (C.defn h).reads (.gate g))
    (rk : (C.defn k).reads (.inp m)) (hkg : k ≠ g) (hkh : k ≠ h) :
    ∃ D : Circ, D.Computes (thr2P n) ∧ D.ZF ∧ D.InLt n ∧ D.size + 3 ≤ C.size := by
  have hD0 : (C.restrict m).Computes (thr2P n) := restrict_computes C n m hm hC
  have hI0 : (C.restrict m).InLt n := by simpa using restrict_InLt C (n + 1) m hI hm
  obtain ⟨⟨hnd, rkf, hrk, hout⟩, _⟩ := hC
  have hhg : h ≠ g := by
    intro e; subst e
    have := (hrk h hh h hread).2; exact absurd this (Nat.lt_irrefl _)
  have hzg := restrict_zero_reader C m g rg
  have hzw : zw ((C.restrict m).defn g) = .zero := by simp [zw, restrict_op, hand]
  obtain ⟨D3, c3, i3, s3⟩ := three_steps (C.restrict m) _ hD0 n hI0 g h k hg hh hk hhg hkg hkh
    hzg
    (by rw [step1_defn, hzw]; exact subst_reads_zero _ _ ((restrict_reads_gate C m h g).mpr hread))
    (by rw [step1_defn, step1_defn]
        exact subst_zero_operand _ _ _ (subst_zero_operand _ _ _ (restrict_zero_reader C m k rk)))
  obtain ⟨D, h1, h2, h3, h4⟩ := finish_elim n hn D3 c3 i3
  exact ⟨D, h1, h2, h3, by simp only [Circ.size, Circ.restrict] at s3 h4 ⊢; omega⟩

/-- Exclusion form: if opt(n) > k and C computes thr2 on n+1 inputs with <= k+3 gates, then an AND gate g reading input m
    that has a consumer h forces every other reader k of m to be g or h. -/
theorem and_reader_exclusion (n k : Nat) (hn : 2 ≤ n) (hnot : ¬ Feasible n k) (C : Circ) (hC : C.Computes (thr2P (n + 1)))
    (hI : C.InLt (n + 1)) (hs : C.size ≤ k + 3) (m : Nat) (hm : m < n + 1) (g h k' : Nat)
    (hg : g ∈ C.ids) (hh : h ∈ C.ids) (hk : k' ∈ C.ids) (hand : (C.defn g).op = .and) (rg : (C.defn g).reads (.inp m))
    (hread : (C.defn h).reads (.gate g)) (rk : (C.defn k').reads (.inp m)) (hkg : k' ≠ g) (hkh : k' ≠ h) : False := by
  obtain ⟨D, h1, h2, h3, h4⟩ := and_reader_drop n hn C hC hI m hm g h k' hg hh hk hand rg hread rk hkg hkh
  exact hnot ⟨D, h1, h2, h3, by omega⟩
end Thr2
