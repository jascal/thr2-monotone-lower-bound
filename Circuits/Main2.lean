import Circuits.Main1
namespace Thr2

theorem plus_two_aux (n : Nat) (hn : 2 ≤ n) :
    ∀ s (C : Circ), C.size = s → C.Computes (thr2P (n + 1)) → C.ZF → C.InLt (n + 1) →
      ∃ D : Circ, D.Computes (thr2P n) ∧ D.ZF ∧ D.InLt n ∧ D.size + 2 ≤ C.size := by
  have hN : 3 ≤ n + 1 := by omega
  intro s
  induction s using Nat.strongRecOn with
  | _ s ih =>
  intro C hs hC hZ hI
  -- Step 0: a dead gate can be deleted
  by_cases hdead : ∃ k ∈ C.ids, C.out ≠ .gate k ∧ ∀ id ∈ C.ids, id ≠ k → ¬ (C.defn id).reads (.gate k)
  · obtain ⟨k, hk, hout, hd⟩ := hdead
    obtain ⟨hC0, hsz⟩ := delete_dead C _ hC k hk hout hd
    have hZ0 : (C.del k).ZF := ⟨fun id hid => hZ.1 id (List.mem_of_mem_erase hid), hZ.2⟩
    have hI0 : (C.del k).InLt (n + 1) := ⟨fun id hid m hm => hI.1 id (List.mem_of_mem_erase hid) m hm, hI.2⟩
    obtain ⟨D, h1, h2, h3, h4⟩ := ih (C.del k).size (by omega) (C.del k) rfl hC0 hZ0 hI0
    exact ⟨D, h1, h2, h3, by omega⟩
  have hlive : ∀ k ∈ C.ids, C.out = .gate k ∨ ∃ id ∈ C.ids, id ≠ k ∧ (C.defn id).reads (.gate k) := by
    intro k hk
    refine Classical.byContradiction fun hcon => ?_
    exact hdead ⟨k, hk, fun h => hcon (Or.inl h), fun id hid hik hr => hcon (Or.inr ⟨id, hid, hik, hr⟩)⟩
  -- Step 1: a gate with equal operands is a copy
  by_cases heq : ∃ k ∈ C.ids, (C.defn k).l = (C.defn k).r
  · obtain ⟨k, hk, he⟩ := heq
    obtain ⟨hC1, hsz⟩ := replace_equal_step C _ hC k hk he
    have hZ1 : (C.replace k (C.defn k).l).ZF := replace_ZF C k _ hZ (hZ.1 k hk).1
    have hI1 := replace_InLt C (n + 1) k _ hI hk (Or.inr (Or.inl rfl))
    obtain ⟨D, h1, h2, h3, h4⟩ := ih (C.replace k (C.defn k).l).size (by omega) _ rfl hC1 hZ1 hI1
    exact ⟨D, h1, h2, h3, by omega⟩
  have hne : ∀ k ∈ C.ids, (C.defn k).l ≠ (C.defn k).r := fun k hk h => heq ⟨k, hk, h⟩
  obtain ⟨hnd, rk, hrk, hout⟩ := hC.1
  have hnil : C.ids ≠ [] := by
    intro h
    cases ho : C.out with
    | inp m => exact out_not_inp C (n + 1) hN hC m ho
    | zero => exact hZ.2 ho
    | gate m => have := hout m ho; rw [h] at this; simp at this
  obtain ⟨id1, hid1, hmin⟩ := exists_min_rk C.ids hnil rk
  have hl : ∃ i, (C.defn id1).l = .inp i := by
    cases hgl : (C.defn id1).l with
    | inp i => exact ⟨i, rfl⟩
    | gate m =>
      have h1 := hrk id1 hid1 m (Or.inl hgl)
      have h2 := hmin m h1.1
      omega
    | zero => exact absurd hgl (hZ.1 id1 hid1).1
  have hr : ∃ j, (C.defn id1).r = .inp j := by
    cases hgr : (C.defn id1).r with
    | inp j => exact ⟨j, rfl⟩
    | gate m =>
      have h1 := hrk id1 hid1 m (Or.inr hgr)
      have h2 := hmin m h1.1
      omega
    | zero => exact absurd hgr (hZ.1 id1 hid1).2
  obtain ⟨i, hi⟩ := hl
  obtain ⟨j, hj⟩ := hr
  have hij : i ≠ j := fun h => hne id1 hid1 (by rw [hi, hj, h])
  have hiN : i < n + 1 := hI.1 id1 hid1 i (Or.inl hi)
  have hjN : j < n + 1 := hI.1 id1 hid1 j (Or.inr hj)
  have hrdi : (C.defn id1).reads (.inp i) := Or.inl hi
  have hrdj : (C.defn id1).reads (.inp j) := Or.inr hj
  -- shared tail: restrict m, then two zero steps, then eliminate the remaining zeros
  have tail : ∀ m, m < n + 1 → ∀ k1 ∈ C.ids, ∀ k2 ∈ C.ids, k2 ≠ k1 →
      (C.defn k1).reads (.inp m) →
      (((C.restrict m).replace k1 (zw ((C.restrict m).defn k1))).defn k2).l = .zero ∨
        (((C.restrict m).replace k1 (zw ((C.restrict m).defn k1))).defn k2).r = .zero →
      ∃ D : Circ, D.Computes (thr2P n) ∧ D.ZF ∧ D.InLt n ∧ D.size + 2 ≤ C.size := by
    intro m hm k1 hk1 k2 hk2 h12 hr1 hz2
    have hD0 : (C.restrict m).Computes (thr2P n) := restrict_computes C n m hm hC
    have hI0 : (C.restrict m).InLt n := by simpa using restrict_InLt C (n + 1) m hI hm
    have hk1' : k1 ∈ (C.restrict m).ids := hk1
    have hk2' : k2 ∈ (C.restrict m).ids := hk2
    obtain ⟨D2, hD2, hI2, hs2⟩ := two_steps (C.restrict m) _ hD0 n hI0 k1 k2 hk1' hk2' h12
      (restrict_zero_reader C m k1 hr1) hz2
    obtain ⟨D, h1, h2, h3, h4⟩ := finish_elim n hn D2 hD2 hI2
    exact ⟨D, h1, h2, h3, by simp only [Circ.size, Circ.restrict] at hs2 h4 ⊢; omega⟩
  -- Case A: some input among i, j has two different reader gates
  by_cases hmulti : ∃ m, (m = i ∨ m = j) ∧ ∃ k1 ∈ C.ids, ∃ k2 ∈ C.ids, k1 ≠ k2 ∧
      (C.defn k1).reads (.inp m) ∧ (C.defn k2).reads (.inp m)
  · obtain ⟨m, hm, k1, hk1, k2, hk2, h12, hr1, hr2⟩ := hmulti
    have hmN : m < n + 1 := by rcases hm with e | e <;> subst e <;> assumption
    apply tail m hmN k1 hk1 k2 hk2 (Ne.symm h12) hr1
    have hz := restrict_zero_reader C m k2 hr2
    have := subst_zero_operand ((C.restrict m).defn k2) k1 (zw ((C.restrict m).defn k1)) hz
    exact this
  -- Case B: only id1 reads inp i and inp j
  have hone : ∀ m, (m = i ∨ m = j) → ∀ k ∈ C.ids, (C.defn k).reads (.inp m) → k = id1 := by
    intro m hm k hk hrd
    refine Classical.byContradiction fun hk1 => ?_
    apply hmulti
    refine ⟨m, hm, k, hk, id1, hid1, hk1, hrd, ?_⟩
    rcases hm with e | e <;> subst e
    · exact hrdi
    · exact hrdj
  cases hop : (C.defn id1).op with
  | and =>
    -- B-and: restrict i; the AND gate dies and so does its consumer
    rcases hlive id1 hid1 with hoo | ⟨c, hc, hcne, hcr⟩
    · exfalso
      obtain ⟨a, haN, hai, haj⟩ := one_avoid (n + 1) i j hN
      let x : Nat → Bool := fun t => decide (t = j ∨ t = a)
      obtain ⟨⟨v, hv⟩, hu⟩ := hC.2 x
      have hv1 : v id1 = false := by
        rw [hv id1 hid1]
        simp [evalG, hop, hi, hj, evalW, x, hij, Ne.symm hai]
      have := (hu v hv).mpr (thr2P_pair (n + 1) j a hjN haN (Ne.symm haj))
      rw [hoo] at this
      simp [evalW, hv1] at this
    · apply tail i hiN id1 hid1 c hc hcne hrdi
      have hcr' : ((C.restrict i).defn c).reads (.gate id1) := by
        rcases hcr with h | h
        · left; simp [Circ.restrict, Gate.relabel, W.relabel, h]
        · right; simp [Circ.restrict, Gate.relabel, W.relabel, h]
      have hzw : zw ((C.restrict i).defn id1) = .zero := by
        simp [zw, Circ.restrict, Gate.relabel, hop]
      rw [hzw]
      rcases hcr' with h | h
      · left; simp [Circ.replace, Gate.subst, W.subst, h]
      · right; simp [Circ.replace, Gate.subst, W.subst, h]
  | or =>
    -- B-or: i and j are seen only through x_i OR x_j, but thr2 tells (1,0) from (1,1)
    exfalso
    let x1 : Nat → Bool := fun t => decide (t = i)
    let x2 : Nat → Bool := fun t => decide (t = i ∨ t = j)
    obtain ⟨⟨v, hv⟩, hu1⟩ := hC.2 x1
    have hSat2 : C.Sat x2 v := by
      intro id hid
      by_cases hid1' : id = id1
      · subst hid1'
        rw [hv id hid]
        simp [evalG, hop, hi, hj, evalW, x1, x2]
      · rw [hv id hid]
        apply evalG_congr_x
        intro m hm
        have hmi : m ≠ i := by
          intro e; subst e; exact hid1' (hone m (Or.inl rfl) id hid hm)
        have hmj : m ≠ j := by
          intro e; subst e; exact hid1' (hone m (Or.inr rfl) id hid hm)
        simp [x1, x2, hmi, hmj]
    obtain ⟨_, hu2⟩ := hC.2 x2
    have e1 : evalW x1 v C.out = evalW x2 v C.out := by
      cases ho : C.out with
      | inp m => exact absurd ho (out_not_inp C (n + 1) hN hC m)
      | zero => exact absurd ho hZ.2
      | gate k => simp [evalW]
    have hb2 := (hu2 v hSat2).mpr (thr2P_pair (n + 1) i j hiN hjN hij)
    have hb1 : evalW x1 v C.out = true := by rw [e1]; exact hb2
    exact not_thr2P_single (n + 1) i ((hu1 v hv).mp hb1)

/-- The elimination lemma in the form used for sizes. -/
def Feasible (N k : Nat) : Prop :=
  ∃ C : Circ, C.Computes (thr2P N) ∧ C.ZF ∧ C.InLt N ∧ C.size ≤ k

theorem feasible_down (n k : Nat) (hn : 2 ≤ n) (h : Feasible (n + 1) (k + 2)) : Feasible n k := by
  obtain ⟨C, hC, hZ, hI, hs⟩ := h
  obtain ⟨D, h1, h2, h3, h4⟩ := plus_two_aux n hn C.size C rfl hC hZ hI
  exact ⟨D, h1, h2, h3, by omega⟩
end Thr2
