import Bound.CountB
/-! Hypotheses hT2 and hR of the count.
    hT2 (Lemmas 8 and 10): the root-AND atoms number at most 3 k + R, R = sum over s in B* of the excess of the loud set of s.
    hR (regrouping by the loud gate): R + k^2 <= Q + k Eg + k. -/
namespace Thr2Bound
open Thr2

/-- R: sum over the gates s of B* of the excess fan-out of the loud set of s -/
noncomputable def loudTotal (C : Circ) (n : Nat) : Nat := lsum C.ids (fun s => ind (Star C n s) * loudExcess C s)

theorem ind_and_mul (p q : Prop) (e : Nat) : ind p * (ind q * e) = e * ind (p ∧ q) := by
  by_cases hp : p <;> by_cases hq : q <;> simp [ind, hp, hq]

theorem regroup_arith (e' c q k : Nat) (c1 : c ≤ q + 1) (c2 : q + 1 ≤ k) :
    (e' + 1) * c + k ≤ q + 1 + k * (e' + 1) := by
  have a1 : (e' + 1) * c ≤ (e' + 1) * (q + 1) := Nat.mul_le_mul_left _ c1
  have a2 : e' * (q + 1) ≤ e' * k := Nat.mul_le_mul_left _ c2
  have x1 : (e' + 1) * (q + 1) = e' * (q + 1) + (q + 1) := by rw [Nat.add_mul, Nat.one_mul]
  have x2 : k * (e' + 1) = e' * k + k := by rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm]
  omega

/-- per gate s of B*: at most 3 + (loud excess of s) root-AND atoms at s -/
theorem root_and_count {n : Nat} {C : Circ} (X : Ctx n C) {s : Nat} (hS : Star C n s) :
    lsum (List.range n) (fun x => ind (∃ h k, RootAnd C s x (aw C x) h k)) ≤ 3 + loudExcess C s := by
  have h1 : lsum (List.range n) (fun x => ind (∃ h k, RootAnd C s x (aw C x) h k))
      ≤ lsum (List.range n) (fun x => ind (x < n ∧ ∃ h, Priv C s x h)
          + ind (x < n ∧ ∃ h k, RootAnd C s x (aw C x) h k ∧ val C (e1 x) h = false)) := by
    apply lsum_mono
    intro x hx
    have hxn := List.mem_range.mp hx
    by_cases hR : ∃ h k, RootAnd C s x (aw C x) h k
    · obtain ⟨h, k, R⟩ := hR
      rw [ind_pos ⟨h, k, R⟩]
      cases hv : val C (e1 x) h with
      | true =>
        have : x < n ∧ ∃ h, Priv C s x h := ⟨hxn, h, aw C x, k, R, hv⟩
        rw [ind_pos this]; omega
      | false =>
        have : x < n ∧ ∃ h k, RootAnd C s x (aw C x) h k ∧ val C (e1 x) h = false := ⟨hxn, h, k, R, hv⟩
        rw [ind_pos this]; omega
    · rw [ind_neg hR]; exact Nat.zero_le _
  rw [lsum_add] at h1
  have h2 : lsum (List.range n) (fun x => ind (x < n ∧ ∃ h, Priv C s x h)) ≤ 1 + loudExcess C s := by
    apply lsum_ind_le _ List.nodup_range
    intro L hL hmem
    exact private_count X hS.2.1 L hL (fun x hx => (hmem x hx).2)
  have h3 : lsum (List.range n) (fun x => ind (x < n ∧ ∃ h k, RootAnd C s x (aw C x) h k ∧ val C (e1 x) h = false)) ≤ 2 := by
    apply lsum_ind_le_two _ List.nodup_range
    intro a b c hab hac hbc ⟨ha, h1, k1, R1, z1⟩ ⟨hb, h2, k2, R2, z2⟩ ⟨hc, h3, k3, R3, z3⟩
    exact nonprivate_le_two X ha hb hc hab hac hbc R1 R2 R3 z1 z2 z3
  omega

theorem count_hT2 {n : Nat} {C : Circ} (X : Ctx n C) : cnt2 C n ≤ 3 * numStar C n + loudTotal C n := by
  have h1 : cnt2 C n ≤ lsum (List.range n) (fun x => lsum C.ids (fun s =>
      ind (Star C n s ∧ ∃ h k, RootAnd C s x (aw C x) h k))) := by
    unfold cnt2
    apply lsum_mono
    intro x _
    by_cases hp : P2 C n x
    · obtain ⟨hN, s, h, k, hS, R⟩ := hp
      have h5 : ind (Star C n s ∧ ∃ h k, RootAnd C s x (aw C x) h k)
          ≤ lsum C.ids (fun s => ind (Star C n s ∧ ∃ h k, RootAnd C s x (aw C x) h k)) :=
        lsum_le_mem C.ids (fun s => ind (Star C n s ∧ ∃ h k, RootAnd C s x (aw C x) h k)) s (star_facts X hS).1
      rw [ind_pos ⟨hS, h, k, R⟩] at h5
      rw [ind_pos ⟨hN, s, h, k, hS, R⟩]; exact h5
    · rw [ind_neg hp]; exact Nat.zero_le _
  rw [lsum_swap] at h1
  refine Nat.le_trans h1 ?_
  have h2 : ∀ s ∈ C.ids, lsum (List.range n) (fun x => ind (Star C n s ∧ ∃ h k, RootAnd C s x (aw C x) h k))
      ≤ 3 * ind (Star C n s) + ind (Star C n s) * loudExcess C s := by
    intro s _
    by_cases hS : Star C n s
    · rw [ind_pos hS]
      have e : lsum (List.range n) (fun x => ind (Star C n s ∧ ∃ h k, RootAnd C s x (aw C x) h k))
          ≤ lsum (List.range n) (fun x => ind (∃ h k, RootAnd C s x (aw C x) h k)) :=
        lsum_mono _ _ _ (fun x _ => ind_mono (fun h => h.2))
      have := root_and_count X hS
      omega
    · have hz : lsum (List.range n) (fun x => ind (Star C n s ∧ ∃ h k, RootAnd C s x (aw C x) h k)) = 0 := by
        rw [← lsum_zero (List.range n)]; apply lsum_congr; intro a _; exact ind_neg (fun h => hS h.1)
      rw [hz]; exact Nat.zero_le _
  have h3 := lsum_mono C.ids _ _ h2
  rw [lsum_add, lsum_mul] at h3
  exact h3

theorem count_hR {n : Nat} {C : Circ} (X : Ctx n C) :
    loudTotal C n + numStar C n * numStar C n ≤ numLoud C n + numStar C n * excessG C n + numStar C n := by
  obtain ⟨hnd, _⟩ := X.wf
  have hWF := X.wf
  -- regroup R by the loud gate
  have hRe : loudTotal C n = lsum C.ids (fun b => ex C b * lsum C.ids (fun s => ind (Star C n s ∧ fval C s b = true))) := by
    unfold loudTotal loudExcess
    have e1 : ∀ s ∈ C.ids, ind (Star C n s) * lsum C.ids (fun b => ind (fval C s b = true) * ex C b)
        = lsum C.ids (fun b => ex C b * ind (Star C n s ∧ fval C s b = true)) := by
      intro s _
      rw [← lsum_mul]
      apply lsum_congr
      intro b _
      exact ind_and_mul _ _ _
    rw [lsum_congr C.ids _ _ e1, lsum_swap]
    apply lsum_congr
    intro b _
    rw [lsum_mul]
  have hQe : numLoud C n = lsum C.ids (fun b => lsum C.ids (fun s =>
      ind (Star C n s ∧ Star C n b ∧ b ≠ s ∧ fval C s b = true))) := by
    unfold numLoud; rw [lsum_swap]
  -- pointwise
  have pw : ∀ b ∈ C.ids, ex C b * lsum C.ids (fun s => ind (Star C n s ∧ fval C s b = true)) + numStar C n * ind (Star C n b)
      ≤ lsum C.ids (fun s => ind (Star C n s ∧ Star C n b ∧ b ≠ s ∧ fval C s b = true)) + ind (Star C n b)
        + numStar C n * (ex C b * ind (¬ GA C n b)) := by
    intro b hb
    have ck : lsum C.ids (fun s => ind (Star C n s ∧ fval C s b = true)) ≤ numStar C n :=
      lsum_mono _ _ _ (fun s _ => ind_mono (fun h => h.1))
    by_cases hGA : GA C n b
    · obtain ⟨y, hy, hG⟩ := hGA
      have hz : lsum C.ids (fun s => ind (Star C n s ∧ fval C s b = true)) = 0 := by
        rw [← lsum_zero C.ids]; apply lsum_congr; intro s _
        apply ind_neg
        intro ⟨hS, hf⟩
        obtain ⟨x', w, k', hx', hne, hA', hfw⟩ := star_other hS y
        rw [forced_gate_atom_false X hx' hy hne hA' hfw hS.1 hG] at hf
        cases hf
      have hnS : ¬ Star C n b := fun hS => (star_facts X hS).2.1 ⟨y, hy, hG⟩
      rw [hz, ind_neg hnS]; simp
    · rw [ind_pos hGA, Nat.mul_one]
      by_cases hS : Star C n b
      · obtain ⟨_, _, hex⟩ := star_facts X hS
        rw [ind_pos hS, Nat.mul_one]
        -- c <= 1 + q
        have c1 : lsum C.ids (fun s => ind (Star C n s ∧ fval C s b = true))
            ≤ lsum C.ids (fun s => ind (Star C n s ∧ Star C n b ∧ b ≠ s ∧ fval C s b = true)) + 1 := by
          have : lsum C.ids (fun s => ind (Star C n s ∧ fval C s b = true))
              ≤ lsum C.ids (fun s => ind (Star C n s ∧ Star C n b ∧ b ≠ s ∧ fval C s b = true) + ind (s = b)) := by
            apply lsum_mono
            intro s _
            by_cases e : s = b
            · rw [ind_pos e]; have := ind_le_one (Star C n s ∧ fval C s b = true); omega
            · rw [ind_neg e]
              exact Nat.le_trans (ind_mono (fun h => ⟨h.1, hS, fun e' => e e'.symm, h.2⟩)) (Nat.le_add_right _ _)
          rw [lsum_add, lsum_ind_eq_mem C.ids hnd b hb] at this
          exact this
        -- q + 1 <= k
        have c2 : lsum C.ids (fun s => ind (Star C n s ∧ Star C n b ∧ b ≠ s ∧ fval C s b = true)) + 1 ≤ numStar C n := by
          have : lsum C.ids (fun s => ind (Star C n s ∧ Star C n b ∧ b ≠ s ∧ fval C s b = true) + ind (s = b))
              ≤ numStar C n := by
            unfold numStar
            apply lsum_mono
            intro s _
            by_cases e : s = b
            · rw [ind_pos e, ind_neg (fun h => h.2.2.1 e.symm), e, ind_pos hS]; exact Nat.le_refl _
            · rw [ind_neg e]; exact ind_mono (fun h => h.1)
          rw [lsum_add, lsum_ind_eq_mem C.ids hnd b hb] at this
          exact this
        obtain ⟨e', he'⟩ : ∃ e', ex C b = e' + 1 := ⟨ex C b - 1, by omega⟩
        rw [he']
        exact regroup_arith _ _ _ _ c1 c2
      · rw [ind_neg hS]
        have m1 := Nat.mul_le_mul_left (ex C b) ck
        rw [Nat.mul_comm (numStar C n) (ex C b)]
        omega
  have s1 := lsum_mono C.ids _ _ pw
  rw [lsum_add, lsum_add, lsum_add, lsum_mul, lsum_mul, ← hRe, ← hQe] at s1
  have e2 : lsum C.ids (fun b => ex C b * ind (¬ GA C n b)) = excessG C n := rfl
  have e3 : lsum C.ids (fun b => ind (Star C n b)) = numStar C n := rfl
  rw [e2, e3] at s1
  omega

end Thr2Bound
