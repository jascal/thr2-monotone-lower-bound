import Bound.Amo
import Bound.AmoLowerRestrict
namespace Amo

variable {X : List Nat} {f : CNF} {i j : Nat} {c : Clause} {l : Lit} {a : Val}

/-- The residual formula after removing all the negative input clauses. -/
def psi : List Nat → CNF → CNF
  | [], f => f
  | i::X, f => psi X (rest f i)

@[simp] theorem mem_psi : c ∈ psi X f ↔ c ∈ f ∧ ∀ i ∈ X, neg i ∉ c := by
  induction X generalizing f with
  | nil => simp [psi]
  | cons i X ih => simp [psi,ih,and_assoc]

theorem BinaryAt.other_eq (h : BinaryAt i c l) : other i c = l := by
  rcases h with rfl | rfl
  · simp [other]
  · simp [other]; exact Eq.symm

theorem Regular.disjoint (r : Regular X f) (hi : i ∈ X) (hj : j ∈ X) (ne : j ≠ i)
    (hc : c ∈ Q f j) : neg i ∉ c := by
  obtain ⟨l,hl,aux⟩ := r.aux j hj c hc
  intro h
  rcases hl.mem.mp h with e | e
  · exact ne (congrArg Lit.v e.symm)
  · exact aux ((show i = l.v from congrArg Lit.v e) ▸ hi)

theorem Regular.size (r : Regular X f) (nd : X.Nodup) :
    f.length = 2 * X.length + (psi X f).length := by
  induction X generalizing f with
  | nil => simp [psi]
  | cons i X ih =>
    obtain ⟨ni,nd⟩ := List.nodup_cons.mp nd
    have keep (j) (hj : j ∈ X) : Q (rest f i) j = Q f j := by
      have ne : j ≠ i := fun h => ni (h ▸ hj)
      have eq : Q (rest f i) j = rest (Q f j) i := by
        simp only [Q,rest,List.filter_filter]
        simp [Bool.and_comm]
      rw [eq]
      apply List.filter_eq_self.mpr
      intro c hc
      exact decide_eq_true (r.disjoint (by simp) (by simp [hj]) ne hc)
    have rr : Regular X (rest f i) := by
      constructor
      · intro j hj
        rw [keep j hj]
        exact r.two j (by simp [hj])
      · intro j hj c hc
        rw [keep j hj] at hc
        obtain ⟨l,h,aux⟩ := r.aux j (by simp [hj]) c hc
        exact ⟨l,h,fun e => aux (List.mem_cons_of_mem _ e)⟩
    have := ih rr nd
    have := q_split f i
    have := r.two i (by simp)
    rw [psi,List.length_cons]
    omega

theorem Regular.pair (r : Regular X f) (hi : i ∈ X) : ∃ u v, L f i = [u,v] := by
  have h : (L f i).length = 2 := by simp [L,r.two i hi]
  exact ⟨_,_,List.eq_getElem_of_length_eq_two _ h⟩

theorem Regular.endpoint (r : Regular X f) (hi : i ∈ X) (hl : l ∈ L f i) :
    ∃ c ∈ Q f i, BinaryAt i c l ∧ l.v ∉ X := by
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hl
  obtain ⟨l,hm,hv⟩ := r.aux i hi c hc
  rw [hm.other_eq]
  exact ⟨c,hc,hm,hv⟩

theorem Regular.external (r : Regular X f) (hi : i ∈ X) (hl : l ∈ L f i) : l.v ∉ X := by
  obtain ⟨_,_,_,h⟩ := r.endpoint hi hl
  exact h

def EdgeOn (f : CNF) (i : Nat) (a : Val) := ∀ l ∈ L f i, Holds a l

theorem Regular.on_edge (r : Regular X f) (hi : i ∈ X) (ha : Sat a f) (ai : a i = true) :
    EdgeOn f i a := by
  intro l hl
  obtain ⟨c,hc,hm,_⟩ := r.endpoint hi hl
  obtain ⟨z,hz,az⟩ := ha c (mem_Q.mp hc).1
  rcases hm.mem.mp hz with rfl | rfl
  · simp [ai] at az
  exact az

theorem Regular.realize (r : Regular X f) (hs : Sat a (psi X f))
    (h : ∀ i ∈ X, a i = true → EdgeOn f i a) : Sat a f := by
  intro c hc
  by_cases he : ∃ i ∈ X, neg i ∈ c
  · obtain ⟨i,hi,hn⟩ := he
    have hq := mem_Q.mpr ⟨hc,hn⟩
    cases ai : a i with
    | false => exact ⟨neg i,hn,ai⟩
    | true =>
      obtain ⟨l,hm,_⟩ := r.aux i hi c hq
      have hl : l ∈ L f i := List.mem_map.mpr ⟨c,hq,hm.other_eq⟩
      exact ⟨l,hm.mem.mpr (.inr rfl),h i hi ai l hl⟩
  exact hs c (mem_psi.mpr ⟨hc,fun i hi hn => he ⟨i,hi,hn⟩⟩)

#print axioms Regular.size
#print axioms Regular.realize
end Amo
