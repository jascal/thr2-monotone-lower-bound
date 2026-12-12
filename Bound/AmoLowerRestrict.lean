import Bound.Amo
import Bound.AmoLowerDefs
namespace Amo

variable {X : List Nat} {f : CNF} {i j : Nat} {a : Val}

theorem PEncoding.off (p : PEncoding X f) (ha : Sat a f)
    (hi : i ∈ X) (hj : j ∈ X) (hne : j ≠ i) (ai : a i = true) : a j = false :=
  Bool.eq_false_iff.mpr fun aj => hne (p.amo a ha j hj i hi aj ai)

theorem outside (X Y : List Nat) (nd : X.Nodup) (lt : Y.length < X.length) :
    ∃ i ∈ X, i ∉ Y := by
  apply Classical.byContradiction
  intro h
  exact Nat.not_le_of_gt lt (nd.length_le_of_subset fun i hi =>
    Classical.byContradiction fun h' => h ⟨i,hi,h'⟩)

def put (a : Val) (i : Nat) (b : Bool) : Val := fun j => if j = i then b else a j

theorem hit_up {c : Clause} (h : Hit a c) (hn : neg i ∉ c) : Hit (put a i true) c := by
  obtain ⟨⟨v,b⟩,hv,ht⟩ := h
  refine ⟨⟨v,b⟩,hv,?_⟩
  change put a i true v = b
  by_cases he : v = i
  · subst v
    cases b
    · exact False.elim (hn hv)
    · simp [put]
  simpa [put,he] using (show a v = b from ht)

def rest (f : CNF) (i : Nat) := f.filter fun c => decide (neg i ∉ c)
@[simp] theorem mem_rest {c} : c ∈ rest f i ↔ c ∈ f ∧ neg i ∉ c := by simp [rest]

theorem q_split (f : CNF) (i : Nat) : (Q f i).length + (rest f i).length = f.length := by
  induction f with
  | nil => rfl
  | cons c f ih =>
    unfold Q rest at *
    by_cases h : neg i ∈ c <;> simp [h] at * <;> omega

theorem sat_parts : Sat a f ↔ Sat a (Q f i) ∧ Sat a (rest f i) := by
  constructor
  · exact fun h => ⟨fun c hc => h c (mem_Q.mp hc).1, fun c hc => h c (mem_rest.mp hc).1⟩
  rintro ⟨u,v⟩ c hc
  by_cases h : neg i ∈ c
  · exact u c (mem_Q.mpr ⟨hc,h⟩)
  exact v c (mem_rest.mpr ⟨hc,h⟩)

theorem PEncoding.block (p : PEncoding X f) (hi : i ∈ X) (hj : j ∈ X)
    (hne : j ≠ i) (ha : Sat a f) (aj : a j = true) :
    ¬ Sat (put a i true) (Q f i) := by
  intro h
  have hs : Sat (put a i true) f := (sat_parts (i:=i)).mpr ⟨h,by
    intro c hc
    obtain ⟨hf,hn⟩ := mem_rest.mp hc
    exact hit_up (ha c hf) hn⟩
  exact hne (p.amo _ hs j hj i hi (by simp [put,hne,aj]) (by simp [put]))

theorem PEncoding.q_pos (p : PEncoding X f) (hn : 2 ≤ X.length) (hi : i ∈ X) :
    0 < (Q f i).length := by
  obtain ⟨j,hj,hne⟩ := outside X [i] p.nd (by simp; omega)
  obtain ⟨a,ha,aj⟩ := p.one j hj
  apply Nat.pos_of_ne_zero
  intro he
  apply p.block hi hj (by simpa using hne) ha aj
  simp [List.eq_nil_of_length_eq_zero he, Sat]

def shrink (f : CNF) (i : Nat) : CNF :=
  (rest f i).map fun c => c.filter fun l => decide (l.v ≠ i)

theorem shrink_len (f : CNF) (i : Nat) :
    (shrink f i).length + (Q f i).length = f.length := by
  simp [shrink, Nat.add_comm, q_split]

theorem shrink_sat : Sat a (shrink f i) ↔ Sat (put a i false) f := by
  simp only [shrink, Sat, List.forall_mem_map, mem_rest, Hit, List.mem_filter, decide_eq_true_eq]
  constructor
  · intro h c hc
    by_cases ht : neg i ∈ c
    · exact ⟨neg i,ht,by simp [put]⟩
    obtain ⟨l,⟨hl,hn⟩,ha⟩ := h c ⟨hc,ht⟩
    exact ⟨l,hl,by simpa [Holds,put,hn] using ha⟩
  · rintro h c ⟨hc,hn⟩
    obtain ⟨⟨v,b⟩,hl,ht⟩ := h c hc
    change put a i false v = b at ht
    have ne : v ≠ i := by
      intro he
      subst v
      simp [put] at ht
      subst b
      exact hn hl
    exact ⟨⟨v,b⟩,⟨hl,ne⟩,by simpa [put,ne,Holds] using ht⟩

theorem PEncoding.shrink (p : PEncoding X f) (hi : i ∈ X) :
    PEncoding (X.erase i) (Amo.shrink f i) := by
  refine ⟨p.nd.erase _,?_,?_⟩
  · intro j hj
    obtain ⟨ne,hj⟩ := p.nd.mem_erase_iff.mp hj
    obtain ⟨a,ha,aj⟩ := p.one j hj
    have eq : put a i false = a := by
      funext k
      by_cases he : k = i
      · subst k
        simp [put,p.off ha hj hi (Ne.symm ne) aj]
      simp [put,he]
    exact ⟨a,shrink_sat.mpr (by rw [eq]; exact ha),aj⟩
  · intro a ha j hj k hk aj ak
    obtain ⟨nj,hj⟩ := p.nd.mem_erase_iff.mp hj
    obtain ⟨nk,hk⟩ := p.nd.mem_erase_iff.mp hk
    exact p.amo _ (shrink_sat.mp ha) j hj k hk (by simp [put,nj,aj]) (by simp [put,nk,ak])

theorem shrink_overlap {c : Clause} (hi : c ∈ Q f i) (hj : c ∈ Q f j) :
    (Q (shrink f i) j).length < (Q f j).length := by
  let test := fun d : Clause => decide (neg i ∉ d)
  have lt : ((Q f j).filter test).length < (Q f j).length :=
    List.length_filter_lt_length_iff_exists.mpr ⟨c,hj,by simp [test,(mem_Q.mp hi).2]⟩
  by_cases he : j = i
  · subst j
    have hz : Q (shrink f i) i = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro d hd
      obtain ⟨hd,hn⟩ := mem_Q.mp hd
      obtain ⟨d,_,rfl⟩ := List.mem_map.mp hd
      simp [neg] at hn
    rw [hz]
    simp
    omega
  refine Nat.lt_of_le_of_lt (Nat.le_of_eq ?_) lt
  simp only [Q,shrink,rest,test,List.filter_map,List.length_map,List.filter_filter]
  congr 2
  funext d
  simp [Function.comp,neg,he,Bool.and_comm]
  rfl

#print axioms PEncoding.shrink
#print axioms shrink_overlap
end Amo
