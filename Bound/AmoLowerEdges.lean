import Bound.Amo
import Bound.AmoLowerRegular
namespace Amo

variable {X : List Nat} {f : CNF} {i j k : Nat} {a : Val} {l u v : Lit}

/-- Restrict the inputs, leaving the auxiliary assignment a unchanged. -/
def tau (X : List Nat) (i : Nat) (a : Val) : Val :=
  fun v => if v ∈ X then decide (v = i) else a v

def tauPair (X : List Nat) (i j : Nat) (a : Val) : Val := put (tau X i a) j true

theorem PEncoding.tau_eq (p : PEncoding X f) (hi : i ∈ X)
    (ha : Sat a f) (ai : a i = true) : tau X i a = a := by
  funext v
  by_cases hv : v ∈ X
  · by_cases he : v = i
    · simp [tau,he,hi,ai]
    simp [tau,hv,he,p.off ha hi hv he ai]
  simp [tau,hv]

/-- Lemma 11, using satisfaction under restrictions. -/
theorem incompatible (p : PEncoding X f) (r : Regular X f)
    (hi : i ∈ X) (hj : j ∈ X) (ne : j ≠ i) (hs : Sat (tau X i a) (psi X f))
    (ei : EdgeOn f i a) (ej : EdgeOn f j a) : False := by
  have hpair : Sat (tauPair X i j a) (psi X f) :=
    fun c hc => hit_up (hs c hc) ((mem_psi.mp hc).2 j hj)
  have hs' : Sat (tauPair X i j a) f := by
    apply r.realize hpair
    intro k hk ak z hz
    have out := r.external hk hz
    have nz : z.v ≠ j := fun he => out (he.symm ▸ hj)
    have ak' : k = j ∨ k = i := by
      by_cases he : k = j
      · exact .inl he
      exact .inr (by simpa [tauPair,put,he,tau,hk] using ak)
    have az : Holds a z := by
      rcases ak' with rfl | rfl
      · exact ej z hz
      · exact ei z hz
    simpa [Holds,tauPair,put,nz,tau,out] using az
  exact ne (p.amo _ hs' j hj i hi (by simp [tauPair,put])
    (by simp [tauPair,put,Ne.symm ne,tau,hi]))

theorem separate (p : PEncoding X f) (r : Regular X f) (hi : i ∈ X)
    (hj : j ∈ X) (ne : j ≠ i) (ha : Sat a f) (ai : a i = true) : ¬ EdgeOn f j a := by
  apply incompatible p r hi hj ne _ (r.on_edge hi ha ai)
  rw [p.tau_eq hi ha ai]
  exact fun c hc => ha c (mem_psi.mp hc).1

/-- Lemma 9 as an antichain property, independent of endpoint order. -/
theorem edge_distinct (p : PEncoding X f) (r : Regular X f)
    (hi : i ∈ X) (hj : j ∈ X) (ne : j ≠ i) : ¬ L f j ⊆ L f i := by
  obtain ⟨a,ha,ai⟩ := p.one i hi
  intro h
  exact separate p r hi hj ne ha ai (fun z hz => r.on_edge hi ha ai z (h hz))

def Joins (f : CNF) (i : Nat) (l u : Lit) :=
  ∀ z, z ∈ L f i ↔ z = l ∨ z = u

theorem Regular.spoke (r : Regular X f) (hi : i ∈ X) (hl : l ∈ L f i) :
    ∃ u, Joins f i l u := by
  obtain ⟨u,v,eq⟩ := r.pair hi
  rw [eq] at hl
  simp at hl
  rcases hl with rfl | rfl
  · exact ⟨v,by simp [Joins,eq]⟩
  exact ⟨u,by simp [Joins,eq,or_comm]⟩

theorem Joins.on_iff (e : Joins f i l u) :
    EdgeOn f i a ↔ Holds a l ∧ Holds a u := by
  unfold Joins at e
  simp [EdgeOn,e,or_imp,forall_and]

theorem Joins.unique (p : PEncoding X f) (r : Regular X f) (hi : i ∈ X)
    (hj : j ∈ X) (ei : Joins f i l u) (ej : Joins f j l u) : i = j := by
  apply Classical.byContradiction
  intro ne
  exact edge_distinct p r hj hi ne fun z hz => (ej z).mpr ((ei z).mp hz)

theorem spoke_off (p : PEncoding X f) (r : Regular X f)
    (hi : i ∈ X) (hk : k ∈ X) (ne : i ≠ k) (ei : Joins f i l u)
    (ha : Sat a f) (ak : a k = true) (al : Holds a l) : ¬ Holds a u :=
  fun au => separate p r hk hi ne ha ak (ei.on_iff.mpr ⟨al,au⟩)

/-- Lemma 10 for any chosen two edges in a star with a third edge. -/
theorem spoke_vars (p : PEncoding X f) (r : Regular X f)
    (hi : i ∈ X) (hj : j ∈ X) (hk : k ∈ X) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (ei : Joins f i l u) (ej : Joins f j l v) (ek : l ∈ L f k) : u.v ≠ v.v := by
  obtain ⟨a,ha,ak⟩ := p.one k hk
  have al := r.on_edge hk ha ak l ek
  have hu := spoke_off p r hi hk ik ei ha ak al
  have hv := spoke_off p r hj hk jk ej ha ak al
  intro eq
  have he : u = v := by
    cases u with | mk x b =>
      cases v with | mk y d =>
        change x = y at eq
        subst y
        cases h : a x <;> cases b <;> cases d <;> simp_all [Holds]
  subst v
  exact ij (Joins.unique p r hi hj ei ej)

#print axioms incompatible
#print axioms edge_distinct
#print axioms spoke_vars
end Amo
