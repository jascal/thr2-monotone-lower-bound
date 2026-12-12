import Bound.Amo
import Bound.AmoLowerRestrict
namespace Amo

variable {X : List Nat} {f : CNF} {i j : Nat} {a : Val} {l : Lit}

/-- Identify the signed auxiliary literal l with the input i. -/
def identify (i : Nat) (l : Lit) (f : CNF) : CNF :=
  f.map fun c => c.map fun r => if r.v = l.v then ⟨i,r.pos == l.pos⟩ else r

def adjust (i : Nat) (l : Lit) (a : Val) := put a l.v (a i == l.pos)

theorem identify_sat : Sat a (identify i l f) ↔ Sat (adjust i l a) f := by
  have eq (r : Lit) :
      Holds a (if r.v = l.v then (⟨i,r.pos == l.pos⟩ : Lit) else r) ↔ Holds (adjust i l a) r := by
    by_cases h : r.v = l.v
    · simp only [Holds,adjust,put,h,ite_true]
      cases a i <;> cases l.pos <;> cases r.pos <;> decide
    simp [Holds,h,adjust,put]
  simp only [Sat,identify,List.forall_mem_map]
  constructor
  · intro h c hc
    obtain ⟨r,hr,ht⟩ := h c hc
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
    exact ⟨s,hs,(eq s).mp ht⟩
  · intro h c hc
    obtain ⟨r,hr,ht⟩ := h c hc
    exact ⟨_,List.mem_map_of_mem hr,(eq r).mpr ht⟩

theorem adjust_fixed (h : Holds a l ↔ a i = true) : adjust i l a = a := by
  funext v
  by_cases he : v = l.v
  · subst v
    simp only [adjust,put,ite_true,Holds] at *
    cases hi : a i <;> cases hv : a l.v <;> cases hp : l.pos <;> simp_all
  simp [adjust,put,he]

theorem single_identify (p : PEncoding X f) (hi : i ∈ X) (hl : l.v ∉ X)
    (hq : ∀ c ∈ Q f i, l ∈ c)
    (hw : ∀ j ∈ X, ∃ a, Sat a f ∧ a j = true ∧ (Holds a l ↔ a i = true)) :
    PEncoding X (identify i l (rest f i)) := by
  refine ⟨p.nd,?_,?_⟩
  · intro j hj
    obtain ⟨a,ha,aj,h⟩ := hw j hj
    exact ⟨a,identify_sat.mpr (by rw [adjust_fixed h]; exact (sat_parts.mp ha).2),aj⟩
  intro a ha j hj k hk aj ak
  have keep (v) (hv : v ∈ X) : adjust i l a v = a v := by
    have ne : v ≠ l.v := fun h => hl (h ▸ hv)
    simp [adjust,put,ne]
  have hs : Sat (adjust i l a) f := by
    refine (sat_parts (i:=i)).mpr ⟨?_,identify_sat.mp ha⟩
    intro c hc
    cases ai : a i with
    | false => exact ⟨neg i,(mem_Q.mp hc).2, (keep i hi).trans ai⟩
    | true =>
      refine ⟨l,hq c hc,?_⟩
      simp [Holds,adjust,put,ai]
  exact p.amo _ hs j hj k hk ((keep j hj).trans aj) ((keep k hk).trans ak)

/-- Lemma 5 in a form that also applies after a restriction. -/
theorem PEncoding.single (p : PEncoding X f) (hn : 3 ≤ X.length) (hi : i ∈ X)
    (h : (Q f i).length = 1) : ∃ g, PEncoding X g ∧ g.length + 1 = f.length := by
  obtain ⟨c,hc⟩ := List.length_eq_one_iff.mp h
  obtain ⟨a,ha,ai⟩ := p.one i hi
  obtain ⟨l,hl,al⟩ := ha c (mem_Q.mp (by rw [hc]; simp : c ∈ Q f i)).1
  have block (j) (hj : j ∈ X) (ne : j ≠ i) (b) (hb : Sat b f) (bj : b j = true) :
      ¬ Holds (put b i true) l := by
    intro ht
    apply p.block hi hj ne hb bj
    rw [hc]
    intro d hd
    rw [List.mem_singleton.mp hd]
    exact ⟨l,hl,ht⟩
  obtain ⟨k,hk,hk'⟩ := outside X [i,l.v] p.nd (by simp; omega)
  simp at hk'
  obtain ⟨b,hb,bk⟩ := p.one k hk
  have vi : l.v ≠ i := by
    intro he
    apply block k hk hk'.1 b hb bk
    simpa [Holds,put,he,ai] using al
  have off (j) (hj : j ∈ X) (ne : j ≠ i) (d) (hd : Sat d f) (dj : d j = true) :
      ¬ Holds d l := by simpa [Holds,put,vi] using block j hj ne d hd dj
  have aux : l.v ∉ X := by
    intro hv
    have av := p.off ha hi hv vi ai
    apply off k hk hk'.1 b hb bk
    exact (p.off hb hk hv (Ne.symm hk'.2) bk).trans (av.symm.trans al)
  refine ⟨_, single_identify (l:=l) p hi aux ?_ ?_, ?_⟩
  · simp [hc,hl]
  · intro j hj
    by_cases eq : j = i
    · subst j
      exact ⟨a,ha,ai,iff_of_true al ai⟩
    obtain ⟨d,hd,dj⟩ := p.one j hj
    exact ⟨d,hd,dj,iff_of_false (off j hj eq d hd dj) (by simp [p.off hd hj hi (Ne.symm eq) dj])⟩
  · simp only [identify,List.length_map]
    have := q_split f i
    omega

theorem Minimum.two_le (m : Minimum X f) (p : PEncoding X f) (hn : 3 ≤ X.length)
    (hi : i ∈ X) : 2 ≤ (Q f i).length := by
  have := p.q_pos (by omega) hi
  by_cases h : (Q f i).length = 1
  · obtain ⟨g,pg,hg⟩ := p.single hn hi h
    have := m g pg
    omega
  omega

#print axioms PEncoding.single
#print axioms Minimum.two_le
end Amo
