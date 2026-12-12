import Bound.Amo
import Bound.AmoLowerPins
namespace Amo

variable {X : List Nat} {f : CNF} {i j : Nat} {l u v : Lit} {a : Val}

/-- Graph with edges indexed by inputs. Each edge has endpoints L f i.
    The star lists precisely the incident edges of a literal. -/
def star (X : List Nat) (f : CNF) (l : Lit) :=
  X.filter fun i => decide (l ∈ L f i)

@[simp] theorem mem_star : i ∈ star X f l ↔ i ∈ X ∧ l ∈ L f i := by simp [star]

def Covers (X : List Nat) (f : CNF) (S : List Lit) :=
  ∀ i ∈ X, ∃ l ∈ S, l ∈ L f i

theorem cover_bound {S : List Lit} {d : Nat} (nd : X.Nodup) (hc : Covers X f S)
    (hd : ∀ l, (star X f l).length ≤ d) : X.length ≤ S.length * d := by
  have sub : X ⊆ S.flatMap (star X f) := by
    intro i hi
    obtain ⟨l,hl,he⟩ := hc i hi
    exact List.mem_flatMap.mpr ⟨l,hl,mem_star.mpr ⟨hi,he⟩⟩
  apply Nat.le_trans (nd.length_le_of_subset sub)
  clear sub hc
  induction S with
  | nil => simp
  | cons l S ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
    have := hd l
    omega

theorem small_cover (p : PEncoding X f) (r : Regular X f) (hi : i ∈ X) :
    ∃ S, Covers X f S ∧ S.length = (psi X f).length + 3 := by
  obtain ⟨a,ha,ai⟩ := p.one i hi
  obtain ⟨u,v,he⟩ := r.pair hi
  refine ⟨u :: ((L f i).map opp ++ pins a (psi X f)),?_,by simp [he]⟩
  intro j hj
  by_cases ne : j = i
  · subst j
    exact ⟨u,by simp,by simp [he]⟩
  obtain ⟨z,hz,_,hp | hp⟩ := collision p r hi hj ne ha ai
  · exact ⟨z,by simp [hp],hz⟩
  exact ⟨z,List.mem_cons_of_mem _ (List.mem_append.mpr (.inl (List.mem_map.mpr hp))),hz⟩

private theorem inject_bound (R : Nat → Lit → Prop) (A : List Nat) (S : List Lit)
    (nd : A.Nodup) (he : ∀ i ∈ A, ∃ z ∈ S, R i z)
    (hu : ∀ i ∈ A, ∀ j ∈ A, ∀ z, R i z → R j z → i = j) : A.length ≤ S.length := by
  induction A generalizing S with
  | nil => simp
  | cons i A ih =>
    obtain ⟨hn,nd⟩ := List.nodup_cons.mp nd
    obtain ⟨z,hz,hr⟩ := he i (by simp)
    have h : A.length ≤ (S.erase z).length := by
      apply ih _ nd
      · intro j hj
        obtain ⟨w,hw,hw'⟩ := he j (by simp [hj])
        have ne : w ≠ z := by
          intro e
          subst w
          exact hn ((hu j (by simp [hj]) i (by simp) z hw' hr) ▸ hj)
        exact ⟨w,(List.mem_erase_of_ne ne).mpr hw,hw'⟩
      · exact fun j hj k hk => hu j (by simp [hj]) k (by simp [hk])
    have := List.length_pos_of_mem hz
    rw [List.length_erase_of_mem hz] at h
    rw [List.length_cons]
    omega

/-- At degree at least three, the other edge cannot hit either reversed endpoint. -/
theorem spoke_pin (p : PEncoding X f) (r : Regular X f)
    (deg : 3 ≤ (star X f l).length) (hi : i ∈ X) (hj : j ∈ X)
    (ne : j ≠ i) (ei : Joins f i l u) (ej : Joins f j l v)
    (ha : Sat a f) (ai : a i = true) : v ∈ pins a (psi X f) := by
  have nd : (star X f l).Nodup := p.nd.sublist List.filter_sublist
  obtain ⟨k,hk,nk⟩ := outside _ [i,j] nd (by simp; omega)
  simp at nk
  obtain ⟨hk,ek⟩ := mem_star.mp hk
  have diff := spoke_vars p r hi hj hk (Ne.symm ne) (Ne.symm nk.1) (Ne.symm nk.2) ei ej ek
  obtain ⟨z,hz,off,h⟩ := collision p r hi hj ne ha ai
  rcases (ej z).mp hz with rfl | rfl
  · exact False.elim (off (ei.on_iff.mp (r.on_edge hi ha ai)).1)
  rcases h with hit | ⟨w,hw,eq⟩
  · exact hit
  rcases (ei w).mp hw with rfl | rfl
  · obtain ⟨b,hb,bj⟩ := p.one j hj
    obtain ⟨bl,bz⟩ := ej.on_iff.mp (r.on_edge hj hb bj)
    rw [← eq] at bz
    exact False.elim (holds_opp.mp bz bl)
  have eqv := congrArg Lit.v eq
  exact False.elim (diff eqv)

theorem degree_bound (p : PEncoding X f) (r : Regular X f) (l : Lit) :
    (star X f l).length ≤ max 2 ((psi X f).length + 1) := by
  by_cases deg : 3 ≤ (star X f l).length
  · have nd : (star X f l).Nodup := p.nd.sublist List.filter_sublist
    obtain ⟨i,hi,_⟩ := outside _ [] nd (by simp; omega)
    obtain ⟨hi,hl⟩ := mem_star.mp hi
    obtain ⟨u,ei⟩ := r.spoke hi hl
    obtain ⟨a,ha,ai⟩ := p.one i hi
    have h : (star X f l).length ≤ (u :: pins a (psi X f)).length := by
      apply inject_bound (fun j z => Joins f j l z) _ _ nd
      · intro j hj
        by_cases ne : j = i
        · subst j
          exact ⟨u,by simp,ei⟩
        obtain ⟨hj,hz⟩ := mem_star.mp hj
        obtain ⟨v,ej⟩ := r.spoke hj hz
        have hv := spoke_pin p r deg hi hj ne ei ej ha ai
        exact ⟨v,by simp [hv],ej⟩
      · intro j hj k hk z
        exact Joins.unique p r (mem_star.mp hj).1 (mem_star.mp hk).1
    simp only [List.length_cons,pins_length] at h
    omega
  omega

#print axioms small_cover
#print axioms degree_bound
end Amo
