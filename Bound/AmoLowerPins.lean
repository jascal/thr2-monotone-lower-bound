import Bound.Amo
import Bound.AmoLowerEdges
namespace Amo

variable {X : List Nat} {f : CNF} {i j : Nat} {a b : Val} {c : Clause} {l : Lit}

@[simp] theorem opp_opp (l : Lit) : opp (opp l) = l := by simp [opp]

/-- Fix the choice once per clause, independently of any falsifying assignment. -/
noncomputable def pin (a : Val) (c : Clause) : Lit := by
  classical
  exact if h : Hit a c then opp h.choose else neg 0

theorem pin_spec (h : Hit a c) : opp (pin a c) ∈ c ∧ ¬ Holds a (pin a c) := by
  simp [pin,h,h.choose_spec.1,h.choose_spec.2]

theorem bad_clause (hb : ¬ Sat b f) : ∃ c ∈ f, ¬ Hit b c := by
  apply Classical.byContradiction
  intro h
  exact hb fun c hc => Classical.byContradiction fun hn => h ⟨c,hc,hn⟩

theorem pin_true (h : Hit a c) (hb : ¬ Hit b c) : Holds b (pin a c) :=
  Classical.byContradiction fun hn => hb ⟨_,(pin_spec h).1,holds_opp.mpr hn⟩

/-- Lemma 12, with a common choice of literal whenever clauses coincide. -/
theorem clause_witnesses {ι : Type} (ha : Sat a f) (B : ι → Val) (hb : ∀ t, ¬ Sat (B t) f) :
    ∃ (C : ι → Clause) (m : ι → Lit),
      (∀ t, C t ∈ f ∧ Holds (B t) (m t) ∧ ¬ Holds a (m t) ∧ opp (m t) ∈ C t) ∧
      ∀ s t, C s = C t → Holds (B s) (m t) ∧ Holds (B t) (m s) := by
  let C := fun t => (bad_clause (hb t)).choose
  have hc (t) : C t ∈ f ∧ ¬ Hit (B t) (C t) := (bad_clause (hb t)).choose_spec
  have ht (t) := pin_true (ha _ (hc t).1) (hc t).2
  refine ⟨C,fun t => pin a (C t),?_,?_⟩
  · intro t
    have h := pin_spec (ha _ (hc t).1)
    exact ⟨(hc t).1,ht t,h.2,h.1⟩
  intro s t eq
  exact ⟨by simpa only [eq] using ht s,by simpa only [eq] using ht t⟩

noncomputable def pins (a : Val) (f : CNF) := f.map (pin a)
@[simp] theorem pins_length : (pins a f).length = f.length := List.length_map _

theorem pins_off (ha : Sat a f) (hl : l ∈ pins a f) : ¬ Holds a l := by
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hl
  exact (pin_spec (ha _ hc)).2

theorem pins_hit (ha : Sat a f) (hb : ¬ Sat b f) : ∃ l ∈ pins a f, Holds b l := by
  obtain ⟨c,hc,hn⟩ := bad_clause hb
  exact ⟨_,List.mem_map_of_mem hc,pin_true (ha _ hc) hn⟩

/-- Copy b on the variables of the given edge. -/
def patch (a b : Val) (e : List Lit) : Val :=
  fun v => if v ∈ e.map Lit.v then b v else a v

theorem patch_on (a : Val) (h : EdgeOn f j b) : EdgeOn f j (patch a b (L f j)) := by
  intro z hz
  have hv : z.v ∈ (L f j).map Lit.v := List.mem_map_of_mem hz
  simpa [Holds,patch,hv] using h z hz

theorem patch_changed (h : EdgeOn f j b) (old : ¬ Holds a l)
    (new : Holds (patch a b (L f j)) l) : l ∈ L f j := by
  unfold Holds patch at new
  split at new
  · rename_i hv
    obtain ⟨z,hz,eq⟩ := List.mem_map.mp hv
    have ht := h z hz
    unfold Holds at ht
    rw [eq] at ht
    have he : z = l := by
      cases z
      cases l
      simp_all
    exact he ▸ hz
  exact False.elim (old new)

theorem patch_tau (p : PEncoding X f) (r : Regular X f) (hi : i ∈ X)
    (hj : j ∈ X) (ha : Sat a f) (ai : a i = true) :
    tau X i (patch a b (L f j)) = patch a b (L f j) := by
  funext v
  by_cases hv : v ∈ X
  · have hn : v ∉ (L f j).map Lit.v := by
      intro h
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
      exact r.external hj hz hv
    simpa [tau,patch,hv,hn] using congrFun (p.tau_eq hi ha ai) v
  simp [tau,hv]

/-- For every other edge, forcing its literals either falsifies a residual
    clause or reverses an endpoint of the selected edge. -/
theorem collision (p : PEncoding X f) (r : Regular X f) (hi : i ∈ X)
    (hj : j ∈ X) (ne : j ≠ i) (ha : Sat a f) (ai : a i = true) :
    ∃ z ∈ L f j, ¬ Holds a z ∧ (z ∈ pins a (psi X f) ∨ ∃ u ∈ L f i, opp u = z) := by
  obtain ⟨b,hb,bj⟩ := p.one j hj
  have ej := r.on_edge hj hb bj
  let d := patch a b (L f j)
  by_cases hd : Sat d (psi X f)
  · have hn : ¬ EdgeOn f i d := by
      intro h
      apply incompatible p r hi hj ne _ h (patch_on a ej)
      rw [patch_tau p r hi hj ha ai]
      exact hd
    apply Classical.byContradiction
    intro he
    apply hn
    intro u hu
    apply Classical.byContradiction
    intro h
    have off : ¬ Holds a (opp u) := fun hon => holds_opp.mp hon (r.on_edge hi ha ai u hu)
    exact he ⟨_,patch_changed ej off (holds_opp.mpr h),off,.inr ⟨u,hu,rfl⟩⟩
  have hs : Sat a (psi X f) := fun c hc => ha c (mem_psi.mp hc).1
  obtain ⟨z,hz,ht⟩ := pins_hit hs hd
  have off := pins_off hs hz
  exact ⟨z,patch_changed ej off ht,off,.inl hz⟩

#print axioms clause_witnesses
#print axioms collision
end Amo
