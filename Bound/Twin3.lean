import Bound.Twin2
/-! Correctness of the third surgery: `twin_opposite`. -/
namespace Thr2Bound
open Thr2

theorem twinCirc_defn_g1 (C : Circ) (g1 g2 h : Nat) (k : Bool) (v u1 u2 : W) :
    (twinCirc C g1 g2 h k v u1 u2).defn g1
      = ⟨.and, sg g1 g2 u1 u2 (arg C h k), sg g1 g2 u1 u2 (arg C h (!k))⟩ := by
  simp [twinCirc]

theorem twinCirc_defn_h (C : Circ) (g1 g2 h : Nat) (k : Bool) (v u1 u2 : W) (hne : h ≠ g1) :
    (twinCirc C g1 g2 h k v u1 u2).defn h = ⟨.or, v, .gate g1⟩ := by
  simp [twinCirc, hne]

theorem twinCirc_defn_other (C : Circ) (g1 g2 h : Nat) (k : Bool) (v u1 u2 : W) {m : Nat} (h1 : m ≠ g1) (h2 : m ≠ h) :
    (twinCirc C g1 g2 h k v u1 u2).defn m
      = ⟨(C.defn m).op, sg g1 g2 u1 u2 (C.defn m).l, sg g1 g2 u1 u2 (C.defn m).r⟩ := by
  simp [twinCirc, h1, h2]

/-- rank function of the rewritten circuit -/
def twinRk (rk : Nat → Nat) (g1 h : Nat) (m : Nat) : Nat := if m = g1 then 2 * rk h - 1 else 2 * rk m

theorem twinRk_g1 (rk : Nat → Nat) (g1 h : Nat) : twinRk rk g1 h g1 = 2 * rk h - 1 := by simp [twinRk]
theorem twinRk_other (rk : Nat → Nat) (g1 h : Nat) {m : Nat} (hm : m ≠ g1) : twinRk rk g1 h m = 2 * rk m := by
  simp [twinRk, hm]

theorem evalG_mk_eq (a w w' : Nat → Bool) (G : Gate) (l r : W) (hl : evalW a w l = evalW a w' G.l)
    (hr : evalW a w r = evalW a w' G.r) : evalG a w ⟨G.op, l, r⟩ = evalG a w' G := by
  unfold evalG; simp only; rw [hl, hr]

theorem twin_opposite {n : Nat} {C : Circ} (X : Ctx n C) (hZ : C.ZF) (hI : C.InLt n) {v : W}
    (hvns : ∀ m, v = .gate m → ¬ Soft C m) {g1 g2 h : Nat} {q1 q2 k : Bool} (hg1 : g1 ∈ C.ids) (hg2 : g2 ∈ C.ids)
    (hs1 : Soft C g1) (hs2 : Soft C g2) (hne : g1 ≠ g2) (ha1 : arg C g1 q1 = v) (ha2 : arg C g2 q2 = v)
    (hf1 : Feeds C (.gate g1) h k) (hf2 : Feeds C (.gate g2) h (!k)) (hand : (C.defn h).op = .and) :
    Feasible n (C.size - 1) := by
  have hWF := X.wf
  obtain ⟨hnd, rk, hrk, hout⟩ := X.wf
  obtain ⟨o, ho, hoi⟩ := X.out_gate
  have hh := feeds_mem hf1
  have hTh := not_soft_and hand
  obtain ⟨u1, hu1⟩ : ∃ u1, u1 = arg C g1 (!q1) := ⟨_, rfl⟩
  obtain ⟨u2, hu2⟩ : ∃ u2, u2 = arg C g2 (!q2) := ⟨_, rfl⟩
  have hr1 : (C.defn g1).reads u1 := by rw [hu1]; exact reads_of_arg rfl
  have hr2 : (C.defn g2).reads u2 := by rw [hu2]; exact reads_of_arg rfl
  have hrv1 : (C.defn g1).reads v := reads_of_arg ha1
  have hrv2 : (C.defn g2).reads v := reads_of_arg ha2
  have kne : k ≠ !k := by cases k <;> simp
  have tk1 : ∀ {kk}, Feeds C (.gate g1) h kk → kk = k := fun hf => (term_unique hf hf1 hs1.2.1 hTh hTh).2
  have tk2 : ∀ {kk}, Feeds C (.gate g2) h kk → kk = !k := fun hf => (term_unique hf hf2 hs2.2.1 hTh hTh).2
  have S1a : ¬ Inn C (.gate g1) g2 := by
    intro ⟨⟨kk, hf⟩, _⟩
    exact kne (tk2 (inn_feeds_term hf hs2 hs1.2.1 hf1 hTh))
  have S1b : ¬ Inn C (.gate g2) g1 := by
    intro ⟨⟨kk, hf⟩, _⟩
    exact kne (tk1 (inn_feeds_term hf hs1 hs2.2.1 hf2 hTh)).symm
  have u1g1 : u1 ≠ .gate g1 := by
    intro e; rw [e] at hr1; have := (hrk g1 hg1 g1 hr1).2; omega
  have u2g2 : u2 ≠ .gate g2 := by
    intro e; rw [e] at hr2; have := (hrk g2 hg2 g2 hr2).2; omega
  have u1g2 : u1 ≠ .gate g2 := by
    intro e; rw [e] at hr1
    obtain ⟨kk, hk⟩ := arg_of_reads hr1
    exact S1b ⟨⟨kk, Feeds.direct hg1 hk⟩, hs1⟩
  have u2g1 : u2 ≠ .gate g1 := by
    intro e; rw [e] at hr2
    obtain ⟨kk, hk⟩ := arg_of_reads hr2
    exact S1a ⟨⟨kk, Feeds.direct hg2 hk⟩, hs2⟩
  have nch1 : ∀ m, (C.defn g1).reads (.gate m) → ¬ Ch2 C g1 g2 m := by
    intro m hr hc
    rcases hc with hI' | hI'
    · rcases inn_or_term_of_inn hI' hg1 hr with h1 | h1
      · obtain ⟨⟨kk, hf⟩, _⟩ := h1; exact feeds_no_self hWF hf
      · exact h1.2 hs1
    · rcases inn_or_term_of_inn hI' hg1 hr with h1 | h1
      · exact S1b h1
      · exact h1.2 hs1
  have nch2 : ∀ m, (C.defn g2).reads (.gate m) → ¬ Ch2 C g1 g2 m := by
    intro m hr hc
    rcases hc with hI' | hI'
    · rcases inn_or_term_of_inn hI' hg2 hr with h1 | h1
      · exact S1a h1
      · exact h1.2 hs2
    · rcases inn_or_term_of_inn hI' hg2 hr with h1 | h1
      · obtain ⟨⟨kk, hf⟩, _⟩ := h1; exact feeds_no_self hWF hf
      · exact h1.2 hs2
  have chfacts : ∀ c, Ch2 C g1 g2 c → c ∈ C.ids ∧ c ≠ g1 ∧ c ≠ g2 ∧ rk c < rk h ∧ c ≠ h := by
    intro c hc
    rcases hc with hI' | hI'
    · have hI0 := hI'
      obtain ⟨⟨kk, hf⟩, hsc⟩ := hI'
      refine ⟨feeds_mem hf, ?_, ?_, feeds_rank hrk (inn_feeds_term hf hsc hs1.2.1 hf1 hTh) c rfl, fun e => hTh (e ▸ hsc)⟩
      · intro e; rw [e] at hf; exact feeds_no_self hWF hf
      · intro e; rw [e] at hI0; exact S1a hI0
    · have hI0 := hI'
      obtain ⟨⟨kk, hf⟩, hsc⟩ := hI'
      refine ⟨feeds_mem hf, ?_, ?_, feeds_rank hrk (inn_feeds_term hf hsc hs2.2.1 hf2 hTh) c rfl, fun e => hTh (e ▸ hsc)⟩
      · intro e; rw [e] at hI0; exact S1b hI0
      · intro e; rw [e] at hf; exact feeds_no_self hWF hf
  have rkg1h : rk g1 < rk h := feeds_rank hrk hf1 g1 rfl
  have rkg2h : rk g2 < rk h := feeds_rank hrk hf2 g2 rfl
  have hne1 : h ≠ g1 := fun e => hTh (e ▸ hs1)
  have hne2 : h ≠ g2 := fun e => hTh (e ▸ hs2)
  have sgc := sg_cases g1 g2 u1 u2 hne u1g2
  -- gates produced by the substitution
  have sgrank : ∀ id ∈ C.ids, ∀ o, (C.defn id).reads o → ∀ p, sg g1 g2 u1 u2 o = .gate p →
      p ∈ C.ids ∧ p ≠ g1 ∧ p ≠ g2 ∧ rk p < rk id := by
    intro id hid o hro p hp
    rcases sgc o with ⟨e, e'⟩ | ⟨e, e'⟩ | ⟨n1, n2, e'⟩
    · rw [e'] at hp; rw [e] at hro; rw [hp] at hr1
      have a1 := hrk g1 hg1 p hr1
      have a2 := hrk id hid g1 hro
      exact ⟨a1.1, fun e => u1g1 (by rw [hp, e]), fun e => u1g2 (by rw [hp, e]), by omega⟩
    · rw [e'] at hp; rw [e] at hro; rw [hp] at hr2
      have a1 := hrk g2 hg2 p hr2
      have a2 := hrk id hid g2 hro
      exact ⟨a1.1, fun e => u2g1 (by rw [hp, e]), fun e => u2g2 (by rw [hp, e]), by omega⟩
    · rw [e'] at hp; rw [hp] at hro n1 n2
      have a1 := hrk id hid p hro
      exact ⟨a1.1, fun e => n1 (by rw [e]), fun e => n2 (by rw [e]), a1.2⟩
  have sgnz : ∀ id ∈ C.ids, ∀ o, (C.defn id).reads o → sg g1 g2 u1 u2 o ≠ .zero := by
    have nz : ∀ id ∈ C.ids, ∀ o, (C.defn id).reads o → o ≠ .zero := by
      intro id hid o hro
      rcases hro with e | e
      · rw [← e]; exact (hZ.1 id hid).1
      · rw [← e]; exact (hZ.1 id hid).2
    intro id hid o hro
    rcases sgc o with ⟨_, e'⟩ | ⟨_, e'⟩ | ⟨_, _, e'⟩
    · rw [e']; exact nz g1 hg1 u1 hr1
    · rw [e']; exact nz g2 hg2 u2 hr2
    · rw [e']; exact nz id hid o hro
  have sginp : ∀ id ∈ C.ids, ∀ o, (C.defn id).reads o → ∀ j, sg g1 g2 u1 u2 o = .inp j → j < n := by
    intro id hid o hro j hj
    rcases sgc o with ⟨_, e'⟩ | ⟨_, e'⟩ | ⟨_, _, e'⟩
    · rw [e'] at hj; rw [hj] at hr1; exact hI.1 g1 hg1 j hr1
    · rw [e'] at hj; rw [hj] at hr2; exact hI.1 g2 hg2 j hr2
    · rw [e'] at hj; rw [hj] at hro; exact hI.1 id hid j hro
  have hAr : (C.defn h).reads (arg C h k) := reads_of_arg rfl
  have hBr : (C.defn h).reads (arg C h (!k)) := reads_of_arg rfl
  -- well-formedness
  have hWF2 : (twinCirc C g1 g2 h k v u1 u2).WF := by
    refine ⟨hnd.erase g2, twinRk rk g1 h, ?_, ?_⟩
    · intro id hid p hp
      have hid' := (mem_erase_iff' hnd).mp hid
      by_cases e1 : id = g1
      · rw [e1] at hp ⊢
        rw [twinCirc_defn_g1] at hp
        have fin : ∀ o, (C.defn h).reads o → sg g1 g2 u1 u2 o = .gate p →
            p ∈ (twinCirc C g1 g2 h k v u1 u2).ids ∧ twinRk rk g1 h p < twinRk rk g1 h g1 := by
          intro o hro hsg
          obtain ⟨b1, b2, b3, b4⟩ := sgrank h hh o hro p hsg
          rw [twinRk_g1, twinRk_other rk g1 h b2]
          exact ⟨(mem_erase_iff' hnd).mpr ⟨b3, b1⟩, by omega⟩
        rcases hp with hp | hp
        · exact fin _ hAr hp
        · exact fin _ hBr hp
      · by_cases e2 : id = h
        · rw [e2] at hp ⊢
          rw [twinCirc_defn_h C g1 g2 h k v u1 u2 hne1] at hp
          rw [twinRk_other rk g1 h hne1]
          rcases hp with hp | hp
          · have hp' : v = .gate p := hp
            rw [hp'] at hrv1
            have a1 := hrk g1 hg1 p hrv1
            have pg1 : p ≠ g1 := fun e => by rw [e] at a1; omega
            have pg2 : p ≠ g2 := fun e => hvns p hp' (e ▸ hs2)
            rw [twinRk_other rk g1 h pg1]
            exact ⟨(mem_erase_iff' hnd).mpr ⟨pg2, a1.1⟩, by omega⟩
          · have hp' : W.gate g1 = .gate p := hp
            cases hp'
            rw [twinRk_g1]
            exact ⟨(mem_erase_iff' hnd).mpr ⟨hne, hg1⟩, by omega⟩
        · rw [twinCirc_defn_other C g1 g2 h k v u1 u2 e1 e2] at hp
          rw [twinRk_other rk g1 h e1]
          have fin : ∀ o, (C.defn id).reads o → sg g1 g2 u1 u2 o = .gate p →
              p ∈ (twinCirc C g1 g2 h k v u1 u2).ids ∧ twinRk rk g1 h p < 2 * rk id := by
            intro o hro hsg
            obtain ⟨b1, b2, b3, b4⟩ := sgrank id hid'.2 o hro p hsg
            rw [twinRk_other rk g1 h b2]
            exact ⟨(mem_erase_iff' hnd).mpr ⟨b3, b1⟩, by omega⟩
          rcases hp with hp | hp
          · exact fin _ (Or.inl rfl) hp
          · exact fin _ (Or.inr rfl) hp
    · intro m hm
      have hm' : C.out = .gate m := hm
      exact (mem_erase_iff' hnd).mpr ⟨fun e => hs2.2.2 (by rw [hm', e]), hout m hm'⟩
  have hZ2 : (twinCirc C g1 g2 h k v u1 u2).ZF := by
    refine ⟨?_, hZ.2⟩
    intro id hid
    have hid' := (mem_erase_iff' hnd).mp hid
    by_cases e1 : id = g1
    · rw [e1, twinCirc_defn_g1]
      exact ⟨sgnz h hh _ hAr, sgnz h hh _ hBr⟩
    · by_cases e2 : id = h
      · rw [e2, twinCirc_defn_h C g1 g2 h k v u1 u2 hne1]
        refine ⟨?_, by simp⟩
        show v ≠ .zero
        rw [← ha1]
        cases q1
        · exact (hZ.1 g1 hg1).1
        · exact (hZ.1 g1 hg1).2
      · rw [twinCirc_defn_other C g1 g2 h k v u1 u2 e1 e2]
        exact ⟨sgnz id hid'.2 _ (Or.inl rfl), sgnz id hid'.2 _ (Or.inr rfl)⟩
  have hI2 : (twinCirc C g1 g2 h k v u1 u2).InLt n := by
    refine ⟨?_, hI.2⟩
    intro id hid j hj
    have hid' := (mem_erase_iff' hnd).mp hid
    by_cases e1 : id = g1
    · rw [e1, twinCirc_defn_g1] at hj
      rcases hj with hj | hj
      · exact sginp h hh _ hAr j hj
      · exact sginp h hh _ hBr j hj
    · by_cases e2 : id = h
      · rw [e2, twinCirc_defn_h C g1 g2 h k v u1 u2 hne1] at hj
        rcases hj with hj | hj
        · have hj' : v = .inp j := hj
          rw [hj'] at hrv1
          exact hI.1 g1 hg1 j hrv1
        · cases hj
      · rw [twinCirc_defn_other C g1 g2 h k v u1 u2 e1 e2] at hj
        rcases hj with hj | hj
        · exact sginp id hid'.2 _ (Or.inl rfl) j hj
        · exact sginp id hid'.2 _ (Or.inr rfl) j hj
  have hsz : (twinCirc C g1 g2 h k v u1 u2).size ≤ C.size - 1 := by
    have := List.length_erase_of_mem hg2
    simp only [twinCirc, Circ.size]; omega
  refine ⟨twinCirc C g1 g2 h k v u1 u2, ⟨hWF2, fun a => ?_⟩, hZ2, hI2, hsz⟩
  -- the valuation
  obtain ⟨wF, hFree, hwF⟩ := exists_val_free C hWF a (fun id => id = g1 ∨ id = g2)
    (fun id => if id = g1 then wval C a u1 else wval C a u2)
  have wF1 : wF g1 = wval C a u1 := by rw [hFree g1 (Or.inl rfl)]; simp
  have wF2 : wF g2 = wval C a u2 := by rw [hFree g2 (Or.inr rfl)]; simp [Ne.symm hne]
  have wFeq : ∀ id ∈ C.ids, id ≠ g1 → id ≠ g2 → wF id = evalG a wF (C.defn id) := by
    intro id hid n1 n2
    exact hwF id hid (fun e => by rcases e with e | e; exact n1 e; exact n2 e)
  have tu1 : ∀ t, Term C (.gate g1) t → t = h := fun t ⟨⟨kt, hft⟩, hT⟩ => (term_unique hft hf1 hs1.2.1 hT hTh).1
  have tu2 : ∀ t, Term C (.gate g2) t → t = h := fun t ⟨⟨kt, hft⟩, hT⟩ => (term_unique hft hf2 hs2.2.1 hT hTh).1
  have F2 : ∀ m ∈ C.ids, m ≠ g1 → m ≠ g2 → ¬ Ch2 C g1 g2 m → ¬ Reaches C h m → wF m = val C a m := by
    intro m hm n1 n2 nc nr
    exact propagate_free2 C hWF a a wF (val C a) (fun id => id = g1 ∨ id = g2) hwF
      (fun id hid _ => val_sat C hWF a id hid) (fun _ => False) (fun m => m = g1 ∨ m = g2) (Ch2 C g1 g2)
      (fun t => Term C (.gate g1) t ∨ Term C (.gate g2) t) (fun o => o = .gate g1 ∨ o = .gate g2)
      (fun id hid => Or.inr (Or.inl hid)) (fun _ _ => rfl)
      (fun id _ o _ hx => by
        rcases hx with ⟨_, _, hx⟩ | ⟨m', hm', hD⟩
        · exact absurd hx (fun hx => hx)
        · left
          rcases hD with hD | hD
          · left; rw [hm', hD]
          · right; rw [hm', hD])
      (fun id hid o hE hro => by
        rcases hE with hE | hE
        · subst hE
          rcases inn_or_term_of_reads hid hro with h1 | h1
          · exact Or.inl (Or.inl h1)
          · exact Or.inr (Or.inl h1)
        · subst hE
          rcases inn_or_term_of_reads hid hro with h1 | h1
          · exact Or.inl (Or.inr h1)
          · exact Or.inr (Or.inr h1))
      (fun id hid m' hI' hro => by
        rcases hI' with hI' | hI'
        · rcases inn_or_term_of_inn hI' hid hro with h1 | h1
          · exact Or.inl (Or.inl h1)
          · exact Or.inr (Or.inl h1)
        · rcases inn_or_term_of_inn hI' hid hro with h1 | h1
          · exact Or.inl (Or.inr h1)
          · exact Or.inr (Or.inr h1))
      m hm (fun e => by rcases e with e | e; exact n1 e; exact n2 e) nc
      (fun t ht hr => by
        have : t = h := by
          rcases ht with ht | ht
          · exact tu1 t ht
          · exact tu2 t ht
        rw [this] at hr; exact absurd hr nr)
  have F3 : wval C a v = false → ∀ m ∈ C.ids, wF m = val C a m := by
    intro hv
    apply val_unique_free C hWF a wF (val C a) (fun id => id = g1 ∨ id = g2) hwF (fun id hid _ => val_sat C hWF a id hid)
    intro id hid
    rcases hid with e | e
    · rw [e, wF1, val_or hWF a hg1 hs1.1 q1, ha1, hv, ← hu1]; rfl
    · rw [e, wF2, val_or hWF a hg2 hs2.1 q2, ha2, hv, ← hu2]; rfl
  -- values of wires under the new valuation
  have wire_val2 : ∀ o : W, (∀ c, o = .gate c → c ≠ g1 ∧ ¬ Ch2 C g1 g2 c) →
      evalW a (twinVal C g1 g2 h k a wF (val C a)) o = wval C a o := by
    intro o ho'
    cases o with
    | zero => rfl
    | inp j => rfl
    | gate c => exact twinVal_out C g1 g2 h k a wF (val C a) (ho' c rfl).1 (ho' c rfl).2
  have hu1v : evalW a (twinVal C g1 g2 h k a wF (val C a)) u1 = wval C a u1 :=
    wire_val2 u1 (fun c e => ⟨fun e' => u1g1 (by rw [e, e']), nch1 c (by rw [← e]; exact hr1)⟩)
  have hu2v : evalW a (twinVal C g1 g2 h k a wF (val C a)) u2 = wval C a u2 :=
    wire_val2 u2 (fun c e => ⟨fun e' => u2g1 (by rw [e, e']), nch2 c (by rw [← e]; exact hr2)⟩)
  have E_ch : ∀ o : W, (∀ c, o = .gate c → c ∈ C.ids ∧ (c ≠ g1 → c ≠ g2 → ¬ Ch2 C g1 g2 c → ¬ Reaches C h c)) →
      evalW a (twinVal C g1 g2 h k a wF (val C a)) (sg g1 g2 u1 u2 o) = evalW a wF o := by
    intro o hin
    rcases sgc o with ⟨e, e'⟩ | ⟨e, e'⟩ | ⟨n1, n2, e'⟩
    · rw [e', e, hu1v]; exact wF1.symm
    · rw [e', e, hu2v]; exact wF2.symm
    · rw [e']
      cases o with
      | zero => rfl
      | inp j => rfl
      | gate c =>
        have c1 : c ≠ g1 := fun e => n1 (by rw [e])
        have c2 : c ≠ g2 := fun e => n2 (by rw [e])
        show twinVal C g1 g2 h k a wF (val C a) c = wF c
        by_cases hc : Ch2 C g1 g2 c
        · exact twinVal_ch C g1 g2 h k a wF (val C a) c1 hc
        · rw [twinVal_out C g1 g2 h k a wF (val C a) c1 hc]
          exact (F2 c (hin c rfl).1 c1 c2 hc ((hin c rfl).2 c1 c2 hc)).symm
  have E_out : ∀ o : W, o ≠ .gate g1 → o ≠ .gate g2 → (∀ c, o = .gate c → ¬ Ch2 C g1 g2 c) →
      evalW a (twinVal C g1 g2 h k a wF (val C a)) (sg g1 g2 u1 u2 o) = evalW a (val C a) o := by
    intro o n1 n2 hc
    rcases sgc o with ⟨e, _⟩ | ⟨e, _⟩ | ⟨_, _, e'⟩
    · exact absurd e n1
    · exact absurd e n2
    · rw [e']
      exact wire_val2 o (fun c e => ⟨fun e2 => n1 (by rw [e, e2]), hc c e⟩)
  have hin_h : ∀ o, (C.defn h).reads o →
      ∀ c, o = .gate c → c ∈ C.ids ∧ (c ≠ g1 → c ≠ g2 → ¬ Ch2 C g1 g2 c → ¬ Reaches C h c) := by
    intro o hro c e
    rw [e] at hro
    exact ⟨wf_reads_mem hWF hh hro, fun _ _ _ => no_cycle hWF hh hro⟩
  have hvcond : ∀ c, v = .gate c → c ≠ g1 ∧ ¬ Ch2 C g1 g2 c := by
    intro c e
    refine ⟨fun e' => hvns c e (e' ▸ hs1), fun hc => ?_⟩
    rcases hc with hc | hc
    · exact hvns c e hc.2
    · exact hvns c e hc.2
  have nchh : ¬ Ch2 C g1 g2 h := fun hc => (chfacts h hc).2.2.2.2 rfl
  have hS : (twinCirc C g1 g2 h k v u1 u2).Sat a (twinVal C g1 g2 h k a wF (val C a)) := by
    intro id hid
    have hid' := (mem_erase_iff' hnd).mp hid
    by_cases e1 : id = g1
    · rw [e1, twinVal_g1, twinCirc_defn_g1]
      show _ = (evalW a (twinVal C g1 g2 h k a wF (val C a)) (sg g1 g2 u1 u2 (arg C h k)) &&
        evalW a (twinVal C g1 g2 h k a wF (val C a)) (sg g1 g2 u1 u2 (arg C h (!k))))
      rw [E_ch _ (hin_h _ hAr), E_ch _ (hin_h _ hBr)]
    · by_cases e2 : id = h
      · rw [e2, twinVal_out C g1 g2 h k a wF (val C a) hne1 nchh, twinCirc_defn_h C g1 g2 h k v u1 u2 hne1]
        show val C a h = (evalW a (twinVal C g1 g2 h k a wF (val C a)) v || twinVal C g1 g2 h k a wF (val C a) g1)
        rw [twinVal_g1, wire_val2 v hvcond, val_and hWF a hh hand k]
        cases hv : wval C a v with
        | true =>
          have s1 : wval C a (arg C h k) = true := wfeeds_true hWF a (Feeds.via hg1 ha1 hs1 hf1) hv
          have s2 : wval C a (arg C h (!k)) = true := wfeeds_true hWF a (Feeds.via hg2 ha2 hs2 hf2) hv
          rw [s1, s2]; rfl
        | false =>
          have all := F3 hv
          have s1 : evalW a wF (arg C h k) = wval C a (arg C h k) :=
            evalW_congr a wF (val C a) _ (fun m hm => all m (wf_reads_mem hWF hh (by rw [← hm]; exact hAr)))
          have s2 : evalW a wF (arg C h (!k)) = wval C a (arg C h (!k)) :=
            evalW_congr a wF (val C a) _ (fun m hm => all m (wf_reads_mem hWF hh (by rw [← hm]; exact hBr)))
          rw [s1, s2]; rfl
      · by_cases hc : Ch2 C g1 g2 id
        · obtain ⟨_, _, c2, crk, _⟩ := chfacts id hc
          rw [twinVal_ch C g1 g2 h k a wF (val C a) e1 hc, twinCirc_defn_other C g1 g2 h k v u1 u2 e1 e2,
            wFeq id hid'.2 e1 c2]
          have cond : ∀ o, (C.defn id).reads o →
              ∀ c, o = .gate c → c ∈ C.ids ∧ (c ≠ g1 → c ≠ g2 → ¬ Ch2 C g1 g2 c → ¬ Reaches C h c) := by
            intro o hro c e
            rw [e] at hro
            have a1 := hrk id hid'.2 c hro
            exact ⟨a1.1, fun _ _ _ hr => by have := reaches_rank hrk hr; omega⟩
          exact (evalG_mk_eq a _ wF (C.defn id) _ _ (E_ch _ (cond _ (Or.inl rfl))) (E_ch _ (cond _ (Or.inr rfl)))).symm
        · rw [twinVal_out C g1 g2 h k a wF (val C a) e1 hc, twinCirc_defn_other C g1 g2 h k v u1 u2 e1 e2,
            val_sat C hWF a id hid'.2]
          have rdr : ∀ o, (C.defn id).reads o → o ≠ .gate g1 ∧ o ≠ .gate g2 ∧ ∀ c, o = .gate c → ¬ Ch2 C g1 g2 c := by
            intro o hro
            refine ⟨?_, ?_, ?_⟩
            · intro e; rw [e] at hro
              rcases inn_or_term_of_reads hid'.2 hro with h1 | h1
              · exact hc (Or.inl h1)
              · exact e2 (tu1 id h1)
            · intro e; rw [e] at hro
              rcases inn_or_term_of_reads hid'.2 hro with h1 | h1
              · exact hc (Or.inr h1)
              · exact e2 (tu2 id h1)
            · intro c e hcc; rw [e] at hro
              rcases hcc with hI' | hI'
              · rcases inn_or_term_of_inn hI' hid'.2 hro with h1 | h1
                · exact hc (Or.inl h1)
                · exact e2 (tu1 id h1)
              · rcases inn_or_term_of_inn hI' hid'.2 hro with h1 | h1
                · exact hc (Or.inr h1)
                · exact e2 (tu2 id h1)
          have r1 := rdr _ (Or.inl rfl)
          have r2 := rdr _ (Or.inr rfl)
          exact (evalG_mk_eq a _ (val C a) (C.defn id) _ _ (E_out _ r1.1 r1.2.1 r1.2.2) (E_out _ r2.1 r2.2.1 r2.2.2)).symm
  refine ⟨⟨_, hS⟩, fun v' hv' => ?_⟩
  have hoe : o ∈ (twinCirc C g1 g2 h k v u1 u2).ids :=
    (mem_erase_iff' hnd).mpr ⟨fun e => hs2.2.2 (by rw [ho, e]), hoi⟩
  have huniq := sat_unique _ hWF2 a v' _ hv' hS o hoe
  have og1 : o ≠ g1 := fun e => hs1.2.2 (by rw [ho, e])
  have och : ¬ Ch2 C g1 g2 o := by
    intro hc
    rcases hc with hc | hc
    · exact not_soft_out ho hc.2
    · exact not_soft_out ho hc.2
  rw [twinVal_out C g1 g2 h k a wF (val C a) og1 och] at huniq
  have hfin := (X.comp.2 a).2 (val C a) (val_sat C hWF a)
  rw [ho] at hfin
  show evalW a v' C.out = true ↔ thr2P n a
  rw [ho]
  show v' o = true ↔ thr2P n a
  rw [huniq]
  exact hfin

end Thr2Bound
