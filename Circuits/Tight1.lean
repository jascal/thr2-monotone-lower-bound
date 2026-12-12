import Circuits.Main2
namespace Thr2

/-! Structure of circuits that are only two gates above the optimum of the smaller problem:
    in a circuit C for thr2 on n+1 inputs with size <= k+3 where opt(n) > k (not Feasible n k),
    no input is read by three different gates (fan-out <= 2 into gates). -/

abbrev step1 (D : Circ) (k : Nat) : Circ := D.replace k (zw (D.defn k))

theorem subst_reads_zero (g : Gate) (k : Nat) (hr : g.reads (.gate k)) :
    (g.subst k .zero).l = .zero ∨ (g.subst k .zero).r = .zero := by
  rcases hr with h | h
  · left; simp [Gate.subst, W.subst, h]
  · right; simp [Gate.subst, W.subst, h]

theorem step1_mem (D : Circ) (k j : Nat) (hnd : D.ids.Nodup) : j ∈ (step1 D k).ids ↔ j ≠ k ∧ j ∈ D.ids := by
  simp only [Circ.replace]; exact mem_erase_iff' hnd

theorem step1_nodup (D : Circ) (k : Nat) (hnd : D.ids.Nodup) : (step1 D k).ids.Nodup := by
  simp only [Circ.replace]; exact hnd.erase k

theorem step1_defn (D : Circ) (k j : Nat) : (step1 D k).defn j = (D.defn j).subst k (zw (D.defn k)) := rfl

theorem step1_good (D : Circ) (P : (Nat → Bool) → Prop) (hD : D.Computes P) (N : Nat) (hI : D.InLt N) (k : Nat) (hk : k ∈ D.ids)
    (hz : (D.defn k).l = .zero ∨ (D.defn k).r = .zero) :
    (step1 D k).Computes P ∧ (step1 D k).InLt N ∧ (step1 D k).size + 1 = D.size :=
  ⟨(replace_zero_step D P hD k hk hz).1, replace_InLt D N k _ hI hk (zw_reads _ hz), (replace_zero_step D P hD k hk hz).2⟩

theorem three_steps (D : Circ) (P : (Nat → Bool) → Prop) (hD : D.Computes P) (N : Nat) (hI : D.InLt N)
    (k1 k2 k3 : Nat) (hk1 : k1 ∈ D.ids) (hk2 : k2 ∈ D.ids) (hk3 : k3 ∈ D.ids)
    (h21 : k2 ≠ k1) (h31 : k3 ≠ k1) (h32 : k3 ≠ k2)
    (hz1 : (D.defn k1).l = .zero ∨ (D.defn k1).r = .zero)
    (hz2 : ((step1 D k1).defn k2).l = .zero ∨ ((step1 D k1).defn k2).r = .zero)
    (hz3 : ((step1 (step1 D k1) k2).defn k3).l = .zero ∨ ((step1 (step1 D k1) k2).defn k3).r = .zero) :
    ∃ D3 : Circ, D3.Computes P ∧ D3.InLt N ∧ D3.size + 3 = D.size := by
  have hnd := hD.1.1
  obtain ⟨c1, i1, s1⟩ := step1_good D P hD N hI k1 hk1 hz1
  have hk2' : k2 ∈ (step1 D k1).ids := (step1_mem D k1 k2 hnd).mpr ⟨h21, hk2⟩
  obtain ⟨c2, i2, s2⟩ := step1_good (step1 D k1) P c1 N i1 k2 hk2' hz2
  have hk3' : k3 ∈ (step1 (step1 D k1) k2).ids :=
    (step1_mem (step1 D k1) k2 k3 (step1_nodup D k1 hnd)).mpr ⟨h32, (step1_mem D k1 k3 hnd).mpr ⟨h31, hk3⟩⟩
  obtain ⟨c3, i3, s3⟩ := step1_good (step1 (step1 D k1) k2) P c2 N i2 k3 hk3' hz3
  exact ⟨_, c3, i3, by omega⟩

/-- three distinct gates reading the same input m: restrict x_m := 0 and delete all three -/
theorem three_readers_drop (n : Nat) (hn : 2 ≤ n) (C : Circ) (hC : C.Computes (thr2P (n + 1))) (hI : C.InLt (n + 1))
    (m : Nat) (hm : m < n + 1) (k1 k2 k3 : Nat) (hk1 : k1 ∈ C.ids) (hk2 : k2 ∈ C.ids) (hk3 : k3 ∈ C.ids)
    (h21 : k2 ≠ k1) (h31 : k3 ≠ k1) (h32 : k3 ≠ k2)
    (r1 : (C.defn k1).reads (.inp m)) (r2 : (C.defn k2).reads (.inp m)) (r3 : (C.defn k3).reads (.inp m)) :
    ∃ D : Circ, D.Computes (thr2P n) ∧ D.ZF ∧ D.InLt n ∧ D.size + 3 ≤ C.size := by
  have hD0 : (C.restrict m).Computes (thr2P n) := restrict_computes C n m hm hC
  have hI0 : (C.restrict m).InLt n := by simpa using restrict_InLt C (n + 1) m hI hm
  have z : ∀ k, (C.defn k).reads (.inp m) → ((C.restrict m).defn k).l = .zero ∨ ((C.restrict m).defn k).r = .zero :=
    fun k h => restrict_zero_reader C m k h
  have hk1' : k1 ∈ (C.restrict m).ids := hk1
  have hk2' : k2 ∈ (C.restrict m).ids := hk2
  have hk3' : k3 ∈ (C.restrict m).ids := hk3
  obtain ⟨D3, c3, i3, s3⟩ := three_steps (C.restrict m) _ hD0 n hI0 k1 k2 k3 hk1' hk2' hk3' h21 h31 h32
    (z k1 r1)
    (by rw [step1_defn]; exact subst_zero_operand _ _ _ (z k2 r2))
    (by rw [step1_defn, step1_defn]; exact subst_zero_operand _ _ _ (subst_zero_operand _ _ _ (z k3 r3)))
  obtain ⟨D, h1, h2, h3, h4⟩ := finish_elim n hn D3 c3 i3
  exact ⟨D, h1, h2, h3, by simp only [Circ.size, Circ.restrict] at s3 h4 ⊢; omega⟩

/-- Fan-out <= 2: if opt(n) > k (no circuit of k gates for n inputs) and C computes thr2 on n+1 inputs with <= k+3 gates,
    then no input is read by three different gates. -/
theorem fanout_le_two (n k : Nat) (hn : 2 ≤ n) (hnot : ¬ Feasible n k) (C : Circ) (hC : C.Computes (thr2P (n + 1)))
    (hI : C.InLt (n + 1)) (hs : C.size ≤ k + 3) (m : Nat) (hm : m < n + 1) (k1 k2 k3 : Nat)
    (hk1 : k1 ∈ C.ids) (hk2 : k2 ∈ C.ids) (hk3 : k3 ∈ C.ids) (h21 : k2 ≠ k1) (h31 : k3 ≠ k1) (h32 : k3 ≠ k2)
    (r1 : (C.defn k1).reads (.inp m)) (r2 : (C.defn k2).reads (.inp m)) (r3 : (C.defn k3).reads (.inp m)) : False := by
  obtain ⟨D, h1, h2, h3, h4⟩ := three_readers_drop n hn C hC hI m hm k1 k2 k3 hk1 hk2 hk3 h21 h31 h32 r1 r2 r3
  exact hnot ⟨D, h1, h2, h3, by omega⟩
end Thr2
