/-! Lemma 5 of the report, counting part ("pairwise conflicting subcubes of codimension 2: at most 4"), stand-alone.
    Objects A (atoms) carry literals `Has A g σ` (gate g, side σ).  Hypotheses: U = an object has at most one side per gate,
    T = an object has literals on at most two gates, E = the first object has literals on two different gates.
    Two objects conflict if they carry opposite literals on a common gate.  Then no five objects conflict pairwise. -/
namespace Thr2Bound

section
variable (Has : Nat → Nat → Bool → Prop)

/-- A and B carry opposite literals on a common gate -/
def Conf (A B : Nat) : Prop := ∃ g σ, Has A g σ ∧ Has B g (!σ)

variable {Has}

theorem conf_symm {A B : Nat} (h : Conf Has A B) : Conf Has B A := by
  obtain ⟨g, σ, h1, h2⟩ := h
  exact ⟨g, !σ, h2, by rw [Bool.not_not]; exact h1⟩

variable (U : ∀ A g σ σ', Has A g σ → Has A g σ' → σ = σ')
variable (T : ∀ A g g' g'' σ σ' σ'', Has A g σ → Has A g' σ' → Has A g'' σ'' → g = g' ∨ g = g'' ∨ g' = g'')
include U T

/-- three objects sharing a literal do not conflict pairwise -/
theorem no_three_share {A1 A2 A3 g : Nat} {σ : Bool} (h1 : Has A1 g σ) (h2 : Has A2 g σ) (h3 : Has A3 g σ)
    (c12 : Conf Has A1 A2) (c13 : Conf Has A1 A3) (c23 : Conf Has A2 A3) : False := by
  have ne : ∀ {A B c τ}, Has A g σ → Has B g σ → Has A c τ → Has B c (!τ) → c ≠ g := by
    intro A B c τ hA hB hAc hBc e
    subst e
    have e1 := U A c τ σ hAc hA
    have e2 := U B c (!τ) σ hBc hB
    subst e1
    cases τ <;> cases e2
  obtain ⟨c, τ, a1, a2⟩ := c12
  obtain ⟨c', τ', b1, b3⟩ := c13
  obtain ⟨c'', τ'', d2, d3⟩ := c23
  have n1 := ne h1 h2 a1 a2
  have n2 := ne h1 h3 b1 b3
  have n3 := ne h2 h3 d2 d3
  have e1 : c = c' := by
    rcases T A1 g c c' σ τ τ' h1 a1 b1 with e | e | e
    · exact absurd e.symm n1
    · exact absurd e.symm n2
    · exact e
  have e2 : c = c'' := by
    rcases T A2 g c c'' σ (!τ) τ'' h2 a2 d2 with e | e | e
    · exact absurd e.symm n1
    · exact absurd e.symm n3
    · exact e
  subst e1; subst e2
  have f1 := U A1 c τ τ' a1 b1
  have f2 := U A2 c (!τ) τ'' a2 d2
  have f3 := U A3 c (!τ') (!τ'') b3 d3
  subst f1; subst f2
  cases τ <;> cases f3

theorem conf_cases {P Q a c b d : Nat} {σa γ σb δ : Bool} (hPa : Has P a σa) (hPc : Has P c γ) (hac : c ≠ a)
    (hQb : Has Q b σb) (hQd : Has Q d δ) (hbd : d ≠ b) (h : Conf Has P Q) :
    (a = b ∧ σb = !σa) ∨ (a = d ∧ δ = !σa) ∨ (c = b ∧ σb = !γ) ∨ (c = d ∧ δ = !γ) := by
  obtain ⟨g, τ, hP, hQ⟩ := h
  have gP : g = a ∨ g = c := by
    rcases T P g a c τ σa γ hP hPa hPc with e | e | e
    · exact Or.inl e
    · exact Or.inr e
    · exact absurd e.symm hac
  have gQ : g = b ∨ g = d := by
    rcases T Q g b d (!τ) σb δ hQ hQb hQd with e | e | e
    · exact Or.inl e
    · exact Or.inr e
    · exact absurd e.symm hbd
  rcases gP with e | e
  · subst e
    have := U P g τ σa hP hPa; subst this
    rcases gQ with e | e
    · subst e; exact Or.inl ⟨rfl, U Q g σb (!τ) hQb hQ⟩
    · subst e; exact Or.inr (Or.inl ⟨rfl, U Q g δ (!τ) hQd hQ⟩)
  · subst e
    have := U P g τ γ hP hPc; subst this
    rcases gQ with e | e
    · subst e; exact Or.inr (Or.inr (Or.inl ⟨rfl, U Q g σb (!τ) hQb hQ⟩))
    · subst e; exact Or.inr (Or.inr (Or.inr ⟨rfl, U Q g δ (!τ) hQd hQ⟩))

/-- two objects carrying (a, s) and two carrying (b, t), a != b: they do not conflict pairwise -/
theorem no_two_two {P P' Q Q' a b : Nat} {s t : Bool} (hab : a ≠ b)
    (hP : Has P a s) (hP' : Has P' a s) (hQ : Has Q b t) (hQ' : Has Q' b t)
    (cPP : Conf Has P P') (cQQ : Conf Has Q Q') (cPQ : Conf Has P Q) (cPQ' : Conf Has P Q')
    (cP'Q : Conf Has P' Q) (cP'Q' : Conf Has P' Q') : False := by
  obtain ⟨c, γ, hc, hc'⟩ := cPP
  obtain ⟨d, δ, hd, hd'⟩ := cQQ
  have hca : c ≠ a := by
    intro e; subst e
    have e1 := U P c γ s hc hP
    have e2 := U P' c (!γ) s hc' hP'
    subst e1; cases γ <;> cases e2
  have hdb : d ≠ b := by
    intro e; subst e
    have e1 := U Q d δ t hd hQ
    have e2 := U Q' d (!δ) t hd' hQ'
    subst e1; cases δ <;> cases e2
  have k1 := conf_cases U T hP hc hca hQ hd hdb cPQ
  have k2 := conf_cases U T hP hc hca hQ' hd' hdb cPQ'
  have k3 := conf_cases U T hP' hc' hca hQ hd hdb cP'Q
  have k4 := conf_cases U T hP' hc' hca hQ' hd' hdb cP'Q'
  by_cases hr : c = d
  · subst hr
    have na : ¬ a = c := fun e => hca e.symm
    have nb : ¬ c = b := hdb
    rcases k1 with ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨_, f1⟩
    · exact hab e
    · exact na e
    · exact nb e
    · rcases k2 with ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨_, f2⟩
      · exact hab e
      · exact na e
      · exact nb e
      · rw [f1] at f2; cases γ <;> cases f2
  · have r1 : (a = d ∧ δ = !s) ∨ (c = b ∧ t = !γ) := by
      rcases k1 with ⟨e, _⟩ | h | h | ⟨e, _⟩
      · exact absurd e hab
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd e hr
    have r2 : (a = d ∧ (!δ) = !s) ∨ (c = b ∧ t = !γ) := by
      rcases k2 with ⟨e, _⟩ | h | h | ⟨e, _⟩
      · exact absurd e hab
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd e hr
    have r3 : (a = d ∧ δ = !s) ∨ (c = b ∧ t = !!γ) := by
      rcases k3 with ⟨e, _⟩ | h | h | ⟨e, _⟩
      · exact absurd e hab
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd e hr
    have r4 : (a = d ∧ (!δ) = !s) ∨ (c = b ∧ t = !!γ) := by
      rcases k4 with ⟨e, _⟩ | h | h | ⟨e, _⟩
      · exact absurd e hab
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd e hr
    -- either t = !γ fails or t = !!γ fails
    by_cases ht : t = !γ
    · have nt : ¬ t = !!γ := by rw [ht]; cases γ <;> simp
      have q3 : δ = !s := by
        rcases r3 with ⟨_, f⟩ | ⟨_, f⟩
        · exact f
        · exact absurd f nt
      have q4 : (!δ) = !s := by
        rcases r4 with ⟨_, f⟩ | ⟨_, f⟩
        · exact f
        · exact absurd f nt
      rw [q3] at q4; cases s <;> cases q4
    · have q1 : δ = !s := by
        rcases r1 with ⟨_, f⟩ | ⟨_, f⟩
        · exact f
        · exact absurd f ht
      have q2 : (!δ) = !s := by
        rcases r2 with ⟨_, f⟩ | ⟨_, f⟩
        · exact f
        · exact absurd f ht
      rw [q1] at q2; cases s <;> cases q2

/-- at most four objects conflict pairwise -/
theorem cube_le_four (A0 A1 A2 A3 A4 : Nat) (E : ∃ g σ g' σ', g ≠ g' ∧ Has A0 g σ ∧ Has A0 g' σ')
    (c01 : Conf Has A0 A1) (c02 : Conf Has A0 A2) (c03 : Conf Has A0 A3) (c04 : Conf Has A0 A4)
    (c12 : Conf Has A1 A2) (c13 : Conf Has A1 A3) (c14 : Conf Has A1 A4)
    (c23 : Conf Has A2 A3) (c24 : Conf Has A2 A4) (c34 : Conf Has A3 A4) : False := by
  obtain ⟨a, α, b, β, hab, ha, hb⟩ := E
  have cls : ∀ B, Conf Has A0 B → Has B a (!α) ∨ Has B b (!β) := by
    intro B ⟨g, σ, h0, hB⟩
    rcases T A0 g a b σ α β h0 ha hb with e | e | e
    · subst e; have := U A0 g σ α h0 ha; subst this; exact Or.inl hB
    · subst e; have := U A0 g σ β h0 hb; subst this; exact Or.inr hB
    · exact absurd e hab
  have three := @no_three_share Has U T
  have two := @no_two_two Has U T
  rcases cls A1 c01 with h1 | h1 <;> rcases cls A2 c02 with h2 | h2 <;> rcases cls A3 c03 with h3 | h3 <;>
    rcases cls A4 c04 with h4 | h4
  · exact three h1 h2 h3 c12 c13 c23
  · exact three h1 h2 h3 c12 c13 c23
  · exact three h1 h2 h4 c12 c14 c24
  · exact two hab h1 h2 h3 h4 c12 c34 c13 c14 c23 c24
  · exact three h1 h3 h4 c13 c14 c34
  · exact two hab h1 h3 h2 h4 c13 c24 (conf_symm c12 |> conf_symm) c14 (conf_symm c23) c34
  · exact two hab h1 h4 h2 h3 c14 c23 c12 c13 (conf_symm c24) (conf_symm c34)
  · exact three h2 h3 h4 c23 c24 c34
  · exact three h2 h3 h4 c23 c24 c34
  · exact two hab h2 h3 h1 h4 c23 c14 (conf_symm c12) c24 (conf_symm c13) c34
  · exact two hab h2 h4 h1 h3 c24 c13 (conf_symm c12) c23 (conf_symm c14) (conf_symm c34)
  · exact three h1 h3 h4 c13 c14 c34
  · exact two hab h3 h4 h1 h2 c34 c12 (conf_symm c13) (conf_symm c23) (conf_symm c14) (conf_symm c24)
  · exact three h1 h2 h4 c12 c14 c24
  · exact three h1 h2 h3 c12 c13 c23
  · exact three h1 h2 h3 c12 c13 c23

end
end Thr2Bound
