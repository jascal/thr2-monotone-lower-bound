import Bound.Closed
import Circuits.Main2
namespace Thr2Bound
open Thr2

/-- complete multipartite function: input i lies in part `part i`; true iff two inputs of different parts are both 1 -/
def mpP (part : Nat → Nat) (N : Nat) (x : Nat → Bool) : Prop :=
  ∃ a b, a < N ∧ b < N ∧ part a ≠ part b ∧ x a = true ∧ x b = true

def MFeasible (part : Nat → Nat) (N k : Nat) : Prop :=
  ∃ C : Circ, C.Computes (mpP part N) ∧ C.ZF ∧ C.InLt N ∧ C.size ≤ k

theorem mpP_id (N : Nat) (x : Nat → Bool) : mpP (fun i => i) N x ↔ thr2P N x := Iff.rfl

theorem mfeasible_id (N k : Nat) : MFeasible (fun i => i) N k ↔ Feasible N k := Iff.rfl

/-- It suffices to preserve the set of parts containing a true input. -/
private theorem mpP_transfer {part : Nat → Nat} {n m : Nat} {x y : Nat → Bool}
    (f : ∀ i, i < n → x i = true → ∃ k, k < m ∧ part k = part i ∧ y k = true) :
    mpP part n x → mpP part m y := by
  rintro ⟨a, b, ha, hb, hab, hxa, hxb⟩
  obtain ⟨u, hu, hua, hyu⟩ := f a ha hxa
  obtain ⟨v, hv, hvb, hyv⟩ := f b hb hxb
  exact ⟨u, v, hu, hv, by rw [hua, hvb]; exact hab, hyu, hyv⟩

private def mergeInput (j N : Nat) (x : Nat → Bool) (i : Nat) : Bool :=
  if i = j then (x j || x N) else x i

private theorem mpP_merge {part : Nat → Nat} {j N : Nat} (hj : j < N)
    (hpj : part N = part j) (x : Nat → Bool) :
    mpP part N (mergeInput j N x) ↔ mpP part (N + 1) x := by
  constructor
  · apply mpP_transfer
    intro i hi h
    by_cases e : i = j
    · subst i
      simp [mergeInput] at h
      rcases h with h | h
      · exact ⟨j, by omega, rfl, h⟩
      · exact ⟨N, by omega, hpj, h⟩
    · exact ⟨i, by omega, rfl, by simpa [mergeInput, e] using h⟩
  · apply mpP_transfer
    intro i hi h
    by_cases e : i = N
    · subst i
      exact ⟨j, hj, hpj.symm, by simp [mergeInput, h]⟩
    · refine ⟨i, by omega, rfl, ?_⟩
      by_cases hij : i = j
      · subst i; simp [mergeInput, h]
      · simp [mergeInput, hij, h]

private def redirect (j g : Nat) (w : W) : W :=
  if w = .inp j then .gate g else w

private def redirectGate (j g : Nat) (d : Gate) : Gate :=
  { d with l := redirect j g d.l, r := redirect j g d.r }

/-- Only the old gates and output are redirected. The new OR reads both inputs directly. -/
private def addTwin (C : Circ) (j N g : Nat) : Circ where
  ids := g :: C.ids
  defn k := if k = g then ⟨.or, .inp j, .inp N⟩ else redirectGate j g (C.defn k)
  out := redirect j g C.out

private theorem redirect_eq {j g : Nat} {w u : W} (h : redirect j g w = u) :
    .gate g = u ∨ w = u := by
  unfold redirect at h
  split at h
  · exact Or.inl h
  · exact Or.inr h

private theorem redirect_reads {j g : Nat} {d : Gate} {u : W}
    (h : (redirectGate j g d).reads u) : .gate g = u ∨ d.reads u := by
  rcases h with hl | hr
  · exact (redirect_eq hl).imp_right Or.inl
  · exact (redirect_eq hr).imp_right Or.inr

private theorem eval_redirect {j g N : Nat} {x v : Nat → Bool}
    (hv : v g = (x j || x N)) (w : W) :
    evalW x v (redirect j g w) = evalW (mergeInput j N x) v w := by
  cases w with
  | inp i => by_cases e : i = j <;> simp [redirect, evalW, mergeInput, e, hv]
  | gate k => simp [redirect, evalW]
  | zero => simp [redirect, evalW]

private theorem eval_redirectGate {j g N : Nat} {x v : Nat → Bool}
    (hv : v g = (x j || x N)) (d : Gate) :
    evalG x v (redirectGate j g d) = evalG (mergeInput j N x) v d := by
  unfold evalG redirectGate
  simp only [eval_redirect hv]

private theorem addTwin_wf {C : Circ} {g : Nat} (fresh : g ∉ C.ids) (h : C.WF)
    (j N : Nat) : (addTwin C j N g).WF := by
  obtain ⟨hnd, rk, hrk, hout⟩ := h
  let rank := fun k => if k = g then 0 else rk k + 1
  have old : ∀ k ∈ C.ids, k ≠ g := fun k hk e => fresh (e ▸ hk)
  refine ⟨List.nodup_cons.mpr ⟨fresh, hnd⟩, rank, ?_, ?_⟩
  · intro k hk m hm
    rcases List.mem_cons.mp hk with rfl | hk
    · simp [addTwin, Gate.reads] at hm
    · simp only [addTwin, old k hk, ite_false] at hm
      rcases redirect_reads hm with e | hr
      · cases e
        exact ⟨List.mem_cons_self, by simp [rank, old k hk]⟩
      · obtain ⟨hmem, hlt⟩ := hrk k hk m hr
        refine ⟨List.mem_cons_of_mem _ hmem, ?_⟩
        simpa [rank, old k hk, old m hmem] using hlt
  · intro m hm
    rcases redirect_eq hm with e | e
    · cases e; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (hout m e)

private theorem addTwin_computes {part : Nat → Nat} {C : Circ} {j N g : Nat}
    (fresh : g ∉ C.ids) (hj : j < N) (hpj : part N = part j)
    (hC : C.Computes (mpP part N)) : (addTwin C j N g).Computes (mpP part (N + 1)) := by
  have hwf := addTwin_wf fresh hC.1 j N
  refine ⟨hwf, fun x => ⟨exists_sat _ hwf x, ?_⟩⟩
  intro v hv
  have hg : v g = (x j || x N) := by
    simpa [addTwin, evalG, evalW] using hv g List.mem_cons_self
  have hs : C.Sat (mergeInput j N x) v := by
    intro k hk
    have hkg : k ≠ g := fun e => fresh (e ▸ hk)
    have he := hv k (List.mem_cons_of_mem _ hk)
    simp only [addTwin, hkg, ite_false, eval_redirectGate hg] at he
    exact he
  change evalW x v (redirect j g C.out) = true ↔ _
  rw [eval_redirect hg, (hC.2 _).2 v hs, mpP_merge hj hpj]

theorem mfeasible_up (part : Nat → Nat) (N s j : Nat) (hj : j < N) (hpj : part N = part j)
    (h : MFeasible part N s) : MFeasible part (N + 1) (s + 1) := by
  obtain ⟨C, hC, hZ, hI, hs⟩ := h
  obtain ⟨g, hg⟩ := exists_rank_bound C.ids (fun k => k)
  have fresh : g ∉ C.ids := fun h => Nat.lt_irrefl g (hg g h)
  have old : ∀ k ∈ C.ids, (addTwin C j N g).defn k = redirectGate j g (C.defn k) := by
    intro k hk
    simp [addTwin, Nat.ne_of_lt (hg k hk)]
  have nz : ∀ w, w ≠ W.zero → redirect j g w ≠ .zero := by
    intro w hw e
    exact hw ((redirect_eq e).resolve_left (by simp))
  refine ⟨addTwin C j N g, addTwin_computes fresh hj hpj hC, ⟨?_, nz _ hZ.2⟩,
    ⟨?_, ?_⟩, Nat.succ_le_succ hs⟩
  · intro k hk
    rcases List.mem_cons.mp hk with rfl | hk
    · simp [addTwin]
    · rw [old k hk]
      exact ⟨nz _ (hZ.1 k hk).1, nz _ (hZ.1 k hk).2⟩
  · intro k hk m hm
    rcases List.mem_cons.mp hk with rfl | hk
    · simp [addTwin, Gate.reads] at hm
      omega
    · rw [old k hk] at hm
      exact Nat.lt_succ_of_lt (hI.1 k hk m ((redirect_reads hm).resolve_left (by simp)))
  · intro m hm
    exact Nat.lt_succ_of_lt (hI.2 m ((redirect_eq hm).resolve_left (by simp)))

private theorem mpP_ext (part : Nat → Nat) (N : Nat) (x : Nat → Bool) :
    mpP part (N + 1) (ext N x) ↔ mpP part N x := by
  have old : ∀ i, i < N → ext N x i = x i := by
    intro i hi
    simp [ext, Nat.ne_of_lt hi, tau, hi]
  constructor
  · apply mpP_transfer
    intro i hi hx
    have hne : i ≠ N := by
      intro e
      simp [ext, e] at hx
    have hlt : i < N := by omega
    exact ⟨i, hlt, rfl, (old i hlt).symm.trans hx⟩
  · apply mpP_transfer
    intro i hi hx
    exact ⟨i, by omega, rfl, (old i hi).trans hx⟩

private theorem restrict_mpP {C : Circ} {part : Nat → Nat} {N : Nat}
    (hC : C.Computes (mpP part (N + 1))) : (C.restrict N).Computes (mpP part N) := by
  obtain ⟨⟨hnd, rk, hrk, hout⟩, hx⟩ := hC
  have hsat : ∀ x v, (C.restrict N).Sat x v ↔ C.Sat (ext N x) v := by
    intro x v
    simp only [Circ.Sat, Circ.restrict, evalG_relabel]
  refine ⟨⟨hnd, rk, ?_, ?_⟩, ?_⟩
  · intro k hk m hm
    exact hrk k hk m ((relabel_reads_gate _ N m).mp hm)
  · intro m hm
    exact hout m ((relabel_eq_gate C.out N m).mp hm)
  · intro x
    obtain ⟨⟨v, hv⟩, hu⟩ := hx (ext N x)
    refine ⟨⟨v, (hsat x v).mpr hv⟩, ?_⟩
    intro w hw
    change evalW x w (C.out.relabel N) = true ↔ _
    rw [evalW_relabel, hu w ((hsat x w).mp hw), mpP_ext]

private theorem mpP_not_single (part : Nat → Nat) (N i : Nat) : ¬ mpP part N (e1 i) := by
  rintro ⟨a, b, ha, hb, hab, hxa, hxb⟩
  exact not_thr2P_single N i ⟨a, b, ha, hb, fun e => hab (congrArg part e), hxa, hxb⟩

/-- A singleton never suffices, but adding the last input to a singleton
    from another part changes the output. -/
private theorem last_reader {C : Circ} {part : Nat → Nat} {N : Nat}
    (hC : C.Computes (mpP part (N + 1))) (hex : ∃ a, a < N ∧ part a ≠ part N) :
    ∃ k ∈ C.ids, (C.defn k).reads (.inp N) := by
  obtain ⟨a, ha, hne⟩ := hex
  have hout : ∀ i, C.out ≠ .inp i := by
    intro i e
    obtain ⟨⟨v, hv⟩, hu⟩ := hC.2 (e1 i)
    exact mpP_not_single part (N + 1) i ((hu v hv).mp (by simp [e, evalW, e1]))
  apply Classical.byContradiction
  intro h
  obtain ⟨⟨v, hv⟩, hu⟩ := hC.2 (e1 a)
  have hv' : C.Sat (e2 a N) v := by
    intro k hk
    rw [hv k hk]
    apply evalG_congr_x
    intro i hi
    have hin : i ≠ N := fun e => h ⟨k, hk, e ▸ hi⟩
    simp [e1, e2, hin]
  have he : evalW (e1 a) v C.out = evalW (e2 a N) v C.out := by
    cases e : C.out with
    | inp i => exact absurd e (hout i)
    | gate k => rfl
    | zero => rfl
  apply mpP_not_single part (N + 1) a
  apply (hu v hv).mp
  rw [he]
  exact ((hC.2 _).2 v hv').mpr ⟨a, N, by omega, by omega, hne, by simp [e2], by simp [e2]⟩

theorem mfeasible_down (part : Nat → Nat) (N s : Nat) (hex : ∃ a, a < N ∧ part a ≠ part N)
    (hne : ∃ a b, a < N ∧ b < N ∧ part a ≠ part b) (h : MFeasible part (N + 1) s) :
    1 ≤ s ∧ MFeasible part N (s - 1) := by
  obtain ⟨C, hC, _, hI, hs⟩ := h
  obtain ⟨k, hk, hr⟩ := last_reader hC hex
  have hI0 : (C.restrict N).InLt N := restrict_InLt C (N + 1) N hI (Nat.lt_succ_self _)
  have hz := restrict_zero_reader C N k hr
  obtain ⟨hD, hsize⟩ := replace_zero_step (C.restrict N) _ (restrict_mpP hC) k hk hz
  have hI1 := replace_InLt (C.restrict N) N k _ hI0 hk (zw_reads _ hz)
  obtain ⟨a, b, ha, hb, hab⟩ := hne
  have hp : ∃ x, mpP part N x := ⟨fun _ => true, a, b, ha, hb, hab, rfl, rfl⟩
  obtain ⟨D, h1, h2, h3, h4⟩ := elim_zero _ hp N _ _ rfl hD hI1
  have hbound : (C.restrict N).size ≤ s := hs
  exact ⟨by omega, D, h1, h2, h3, by omega⟩

private theorem mpP_reps {part : Nat → Nat} {p : Nat}
    (hrep : ∀ i, i < p → part i = i) : mpP part p = thr2P p := by
  funext x
  apply propext
  constructor
  · rintro ⟨a, b, ha, hb, hab, hxa, hxb⟩
    exact ⟨a, b, ha, hb, fun e => hab (congrArg part e), hxa, hxb⟩
  · rintro ⟨a, b, ha, hb, hab, hxa, hxb⟩
    exact ⟨a, b, ha, hb, by rw [hrep a ha, hrep b hb]; exact hab, hxa, hxb⟩

private theorem mfeasible_step {part : Nat → Nat} {p N : Nat}
    (hp : 2 ≤ p) (hpN : p ≤ N) (hrep : ∀ i, i < p → part i = i)
    (hj : part N < p) (s : Nat) :
    MFeasible part (N + 1) s ↔ 1 ≤ s ∧ MFeasible part N (s - 1) := by
  have hjN : part N < N := Nat.lt_of_lt_of_le hj hpN
  have he : part (part N) = part N := hrep _ hj
  constructor
  · intro h
    have hex : ∃ a, a < N ∧ part a ≠ part N := by
      by_cases e : part N = 0
      · exact ⟨1, by omega, by rw [hrep 1 (by omega), e]; decide⟩
      · exact ⟨0, by omega, by rw [hrep 0 (by omega)]; exact Ne.symm e⟩
    obtain ⟨a, ha, hne⟩ := hex
    exact mfeasible_down part N s ⟨a, ha, hne⟩
      ⟨a, part N, ha, hjN, by rw [he]; exact hne⟩ h
  · rintro ⟨hs, h⟩
    have hu := mfeasible_up part N (s - 1) (part N) hjN he.symm h
    rwa [Nat.sub_add_cancel hs] at hu

theorem mfeasible_iff (part : Nat → Nat) (p N s : Nat) (hp : 2 ≤ p) (hpN : p ≤ N)
    (hrep : ∀ i, i < p → part i = i) (hbd : ∀ i, i < N → part i < p) :
    MFeasible part N s ↔ N - p ≤ s ∧ Feasible p (s - (N - p)) := by
  obtain ⟨d, rfl⟩ := Nat.le.dest hpN
  induction d generalizing s with
  | zero =>
    simp [MFeasible, mpP_reps hrep, Feasible]
  | succ d ih =>
    have hlt : ∀ i, i < p + d → part i < p := fun i hi => hbd i (by omega)
    rw [Nat.add_succ, mfeasible_step hp (Nat.le_add_right p d) hrep (hbd (p + d) (by omega)) s,
      ih (s - 1) (by omega) hlt]
    rw [show s - 1 - (p + d - p) = s - (p + d + 1 - p) by omega, ← and_assoc]
    exact and_congr (by omega) Iff.rfl

theorem multipartite_lower (part : Nat → Nat) (p N s : Nat) (hp : 3 ≤ p) (hpN : p ≤ N)
    (hrep : ∀ i, i < p → part i = i) (hbd : ∀ i, i < N → part i < p) (h : MFeasible part N s) :
    N - p ≤ s ∧ 4 * p ≤ 2 * (s - (N - p)) + 11 ∧
      8 * p + 9 ≤ (2 * (s - (N - p)) + 11 - 4 * p) * (2 * (s - (N - p)) + 11 - 4 * p) := by
  obtain ⟨hs, hf⟩ := (mfeasible_iff part p N s (by omega) hpN hrep hbd).mp h
  exact ⟨hs, thr2_feasible_sq p hp _ hf⟩

#print axioms mpP_id
#print axioms mfeasible_id
#print axioms mfeasible_up
#print axioms mfeasible_down
#print axioms mfeasible_iff
#print axioms multipartite_lower

end Thr2Bound
