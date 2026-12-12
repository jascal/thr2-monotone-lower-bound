import Bound.Amo
import Bound.AmoLowerSingle
namespace Amo

variable {X : List Nat} {f : CNF} {i : Nat} {a : Val} {c : Clause}

theorem sat_insert {s t : CNF} : Sat a (s ++ c :: t) ↔ Sat a (s ++ t) ∧ Hit a c := by
  simp [Sat,or_imp,forall_and,and_left_comm,and_comm]

theorem Minimum.nontrivial (m : Minimum X f) (p : PEncoding X f) (hc : c ∈ f) :
    ¬ ∀ a, Hit a c := by
  intro h
  obtain ⟨s,t,rfl⟩ := List.mem_iff_append.mp hc
  have pm : PEncoding X (s ++ t) := by
    refine ⟨p.nd,?_,fun b hb => p.amo b (sat_insert.mpr ⟨hb,h b⟩)⟩
    intro j hj
    obtain ⟨b,hb,bj⟩ := p.one j hj
    exact ⟨b,(sat_insert.mp hb).1,bj⟩
  have := m _ pm
  simp at this
  omega

private theorem essential {x y : Lit} (hx : x ∈ c) (hy : y ∈ c) (ne : x ≠ y)
    (h : ∀ (u v : Clause) (r : Lit), c = u ++ r :: v → x ∈ u ++ v → y ∈ u ++ v → False) :
    c = [x,y] ∨ c = [y,x] := by
  have ordered (a b : Lit) (s t w : Clause) (he : c = s ++ a :: (t ++ b :: w))
      (hab : (a = x ∧ b = y) ∨ (a = y ∧ b = x)) : c = [a,b] := by
    have bad (u v : Clause) (r : Lit) (e : c = u ++ r :: v)
        (ha : a ∈ u ++ v) (hb : b ∈ u ++ v) : False := by
      rcases hab with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact h _ _ _ e ha hb
      · exact h _ _ _ e hb ha
    cases s with
    | cons r s => exact False.elim (bad [] (s ++ a :: (t ++ b :: w)) r he (by simp) (by simp))
    | nil =>
      cases t with
      | cons r t => exact False.elim (bad [a] (t ++ b :: w) r he (by simp) (by simp))
      | nil =>
        cases w with
        | cons r w => exact False.elim (bad [a,b] w r he (by simp) (by simp))
        | nil => exact he
  obtain ⟨s,t,he⟩ := List.mem_iff_append.mp hx
  rw [he,List.mem_append,List.mem_cons] at hy
  rcases hy with hy | hy | hy
  · obtain ⟨u,v,rfl⟩ := List.mem_iff_append.mp hy
    exact Or.inr (ordered y x u v t (by simpa using he) (.inr ⟨rfl,rfl⟩))
  · exact False.elim (ne hy.symm)
  obtain ⟨u,v,rfl⟩ := List.mem_iff_append.mp hy
  exact Or.inl (ordered x y s u v he (.inl ⟨rfl,rfl⟩))

/-- Semantic primeness already forces every negative input clause to be binary.
    Only the singleton witness for i must be preserved by the second literal. -/
theorem Prime.binary (pr : Prime X f) (p : PEncoding X f) (m : Minimum X f)
    (hi : i ∈ X) (hc : c ∈ Q f i) :
    ∃ l, BinaryAt i c l ∧ (l.v ∉ X ∨ ∃ j ∈ X, j ≠ i ∧ l = neg j) := by
  obtain ⟨hf,hn⟩ := mem_Q.mp hc
  obtain ⟨a,ha,ai⟩ := p.one i hi
  obtain ⟨l,hl,al⟩ := ha c hf
  have vi : l.v ≠ i := by
    intro he
    apply m.nontrivial p hf
    intro b
    cases bi : b i with
    | false => exact ⟨neg i,hn,bi⟩
    | true => exact ⟨l,hl,by simpa [Holds,he,bi,ai] using al⟩
  refine ⟨l,?_,?_⟩
  · apply essential hn hl (fun e => vi (congrArg Lit.v e.symm))
    intro u v r he hx hy
    obtain ⟨s,t,eq⟩ := List.mem_iff_append.mp hf
    subst c
    subst f
    apply pr s t u v r rfl
    refine ⟨p.nd,?_,?_⟩
    · intro j hj
      by_cases ne : j = i
      · subst j
        exact ⟨a,sat_insert.mpr ⟨(sat_insert.mp ha).1,l,hy,al⟩,ai⟩
      obtain ⟨b,hb,bj⟩ := p.one j hj
      exact ⟨b,sat_insert.mpr ⟨(sat_insert.mp hb).1,neg i,hx,p.off hb hj hi (Ne.symm ne) bj⟩,bj⟩
    intro b hb
    obtain ⟨hs,z,hz,hb⟩ := sat_insert.mp hb
    apply p.amo b
    apply sat_insert.mpr
    refine ⟨hs,z,?_,hb⟩
    rw [List.mem_append] at hz
    exact List.mem_append.mpr (hz.imp_right fun ht => List.mem_cons_of_mem _ ht)
  · by_cases hv : l.v ∈ X
    · have eq : l.pos = false := Eq.trans (Eq.symm al) (p.off ha hi hv vi ai)
      exact .inr ⟨l.v,hv,vi,by simp [neg,← eq]⟩
    exact .inl hv

#print axioms Prime.binary
end Amo
