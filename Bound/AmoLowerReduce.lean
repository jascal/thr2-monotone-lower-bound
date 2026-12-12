import Bound.Amo
import Bound.AmoLowerPrime
namespace Amo

variable {X : List Nat} {f : CNF} {i j : Nat} {c : Clause}

def Reduction (X : List Nat) (f : CNF) : Prop :=
  ∃ i ∈ X, ∃ g, PEncoding (X.erase i) g ∧ g.length + 3 ≤ f.length

/-- Lemma 6. -/
theorem reduce_many (p : PEncoding X f) (m : Minimum X f) (hn : 3 ≤ X.length)
    (hi : i ∈ X) (h : (Q f i).length ≠ 2) : Reduction X f := by
  have := m.two_le p hn hi
  have := shrink_len f i
  exact ⟨i,hi,_,p.shrink hi,by omega⟩

/-- Lemma 7 for a shared clause. Only its two incident counts matter. -/
theorem reduce_shared (p : PEncoding X f) (hn : 4 ≤ X.length)
    (hi : i ∈ X) (hj : j ∈ X) (ne : j ≠ i)
    (qi : (Q f i).length = 2) (qj : (Q f j).length = 2)
    (ci : c ∈ Q f i) (cj : c ∈ Q f j) : Reduction X f := by
  have ps := p.shrink hi
  have len : 3 ≤ (X.erase i).length := by rw [List.length_erase_of_mem hi]; omega
  have hj' := p.nd.mem_erase_iff.mpr ⟨ne,hj⟩
  have := ps.q_pos (by omega) hj'
  have := shrink_overlap ci cj
  obtain ⟨g,pg,hg⟩ := ps.single len hj' (by omega)
  have := shrink_len f i
  exact ⟨i,hi,g,pg,by omega⟩

/-- Lemma 4. The regular alternative holds for the original prime minimum. -/
theorem regular_or_reduce (p : PEncoding X f) (m : Minimum X f) (pr : Prime X f)
    (hn : 4 ≤ X.length) : Regular X f ∨ Reduction X f := by
  by_cases h : Reduction X f
  · exact .inr h
  have two (k) (hk : k ∈ X) : (Q f k).length = 2 :=
    Classical.byContradiction fun ne => h (reduce_many p m (by omega) hk ne)
  refine .inl ⟨two,?_⟩
  intro i hi c hc
  obtain ⟨l,hl,aux | ⟨j,hj,ne,rfl⟩⟩ := pr.binary p m hi hc
  · exact ⟨l,hl,aux⟩
  exfalso
  apply h
  apply reduce_shared p hn hi hj ne (two i hi) (two j hj) hc
  refine mem_Q.mpr ⟨(mem_Q.mp hc).1,?_⟩
  rcases hl with rfl | rfl <;> simp

/-- Lemma 7, allowing either sign of the second input. The reduction also
    works when some negative input count differs from two. -/
theorem reduce_mixed {l : Lit} (p : PEncoding X f) (m : Minimum X f) (pr : Prime X f)
    (hn : 4 ≤ X.length) (hi : i ∈ X) (hc : c ∈ Q f i)
    (hl : l ∈ c) (hv : l.v ∈ X) (ne : l.v ≠ i) : Reduction X f := by
  rcases regular_or_reduce p m pr hn with r | h
  · obtain ⟨u,hu,out⟩ := r.aux i hi c hc
    rcases hu.mem.mp hl with rfl | rfl
    · exact False.elim (ne rfl)
    exact False.elim (out hv)
  exact h

/-- The n = 3 base case needs no enumeration. -/
theorem base_three (p : PEncoding X f) (m : Minimum X f) (hn : 3 ≤ X.length) :
    3 ≤ f.length := by
  obtain ⟨i,hi,_⟩ := outside X [] p.nd (by simp; omega)
  have ps := p.shrink hi
  have len : 2 ≤ (X.erase i).length := by rw [List.length_erase_of_mem hi]; omega
  obtain ⟨j,hj,_⟩ := outside _ [] ps.nd (by simp; omega)
  have := ps.q_pos len hj
  have := m.two_le p hn hi
  have := q_split (shrink f i) j
  have := shrink_len f i
  omega

#print axioms reduce_many
#print axioms reduce_shared
#print axioms reduce_mixed
#print axioms regular_or_reduce
#print axioms base_three
end Amo
