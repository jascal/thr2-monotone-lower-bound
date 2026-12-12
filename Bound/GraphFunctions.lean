import Bound.Multipartite
namespace Thr2Bound
open Thr2

/-- quadratic (graph) function on inputs 0..N-1: true iff two distinct inputs joined by an edge are both 1 -/
def gP (adj : Nat → Nat → Prop) (N : Nat) (x : Nat → Bool) : Prop :=
  ∃ a b, a < N ∧ b < N ∧ a ≠ b ∧ adj a b ∧ x a = true ∧ x b = true

def GFeasible (adj : Nat → Nat → Prop) (N k : Nat) : Prop :=
  ∃ C : Circ, C.Computes (gP adj N) ∧ C.ZF ∧ C.InLt N ∧ C.size ≤ k

/-- delete vertex y and close the gap -/
def delIdx (y a : Nat) : Nat := if a < y then a else a + 1
def delAdj (adj : Nat → Nat → Prop) (y : Nat) : Nat → Nat → Prop := fun a b => adj (delIdx y a) (delIdx y b)

-- 0. the complete multipartite function is a graph function
theorem mpP_eq_gP (part : Nat → Nat) (N : Nat) (x : Nat → Bool) :
    mpP part N x ↔ gP (fun a b => part a ≠ part b) N x := by
  constructor
  · rintro ⟨a, b, ha, hb, hab, hxa, hxb⟩
    exact ⟨a, b, ha, hb, fun e => hab (congrArg part e), hab, hxa, hxb⟩
  · rintro ⟨a, b, ha, hb, _, hab, hxa, hxb⟩
    exact ⟨a, b, ha, hb, hab, hxa, hxb⟩

-- 1. only the edges among inputs 0..N-1 matter
theorem gfeasible_congr (adj adj' : Nat → Nat → Prop) (N k : Nat)
    (h : ∀ a b, a < N → b < N → (adj a b ↔ adj' a b)) : GFeasible adj N k → GFeasible adj' N k := by
  have he : gP adj N = gP adj' N := by
    funext x
    apply propext
    constructor <;> rintro ⟨a, b, ha, hb, hab, he, hx⟩
    · exact ⟨a, b, ha, hb, hab, (h a b ha hb).mp he, hx⟩
    · exact ⟨a, b, ha, hb, hab, (h a b ha hb).mpr he, hx⟩
  unfold GFeasible
  rw [he]
  exact id

private def renameInput (τ : Nat → Nat) : W → W
  | .inp i => .inp (τ i)
  | w => w

private def renameGate (τ : Nat → Nat) (d : Gate) : Gate :=
  { d with l := renameInput τ d.l, r := renameInput τ d.r }

private theorem eval_renameInput (x v τ w) :
    evalW x v (renameInput τ w) = evalW (x ∘ τ) v w := by
  cases w <;> rfl

private theorem eval_renameGate (x v τ d) :
    evalG x v (renameGate τ d) = evalG (x ∘ τ) v d := by
  unfold evalG renameGate
  simp only [eval_renameInput]

-- 2. relabelling the vertices
theorem gfeasible_perm (adj : Nat → Nat → Prop) (N k : Nat) (σ τ : Nat → Nat)
    (hσ : ∀ a, a < N → σ a < N) (hτ : ∀ a, a < N → τ a < N)
    (hστ : ∀ a, a < N → τ (σ a) = a) (hτσ : ∀ a, a < N → σ (τ a) = a) :
    GFeasible adj N k → GFeasible (fun a b => adj (σ a) (σ b)) N k := by
  rintro ⟨C, ⟨⟨hnd, rk, hrk, hout⟩, hx⟩, hZ, hI, hs⟩
  let D : Circ := ⟨C.ids, fun i => renameGate τ (C.defn i), renameInput τ C.out⟩
  have gate : ∀ w m, renameInput τ w = .gate m ↔ w = .gate m := by
    intro w m
    cases w <;> simp [renameInput]
  have nz : ∀ w, w ≠ .zero → renameInput τ w ≠ .zero := by
    intro w
    cases w <;> simp [renameInput]
  have inp : ∀ w, (∀ i, w = .inp i → i < N) → ∀ m, renameInput τ w = .inp m → m < N := by
    intro w hw m hm
    cases w with
    | inp i => cases hm; exact hτ _ (hw i rfl)
    | _ => cases hm
  have sat : ∀ x v, D.Sat x v ↔ C.Sat (x ∘ τ) v := by
    intro x v
    simp only [Circ.Sat, D, eval_renameGate]
  refine ⟨D, ⟨⟨hnd, rk, ?_, ?_⟩, ?_⟩, ⟨?_, nz _ hZ.2⟩, ⟨?_, inp _ hI.2⟩, hs⟩
  · intro i hi m hm
    exact hrk i hi m (by simpa only [D, Gate.reads, renameGate, gate] using hm)
  · exact fun m hm => hout m ((gate _ _).mp hm)
  · intro x
    obtain ⟨⟨v, hv⟩, hu⟩ := hx (x ∘ τ)
    refine ⟨⟨v, (sat x v).mpr hv⟩, ?_⟩
    intro w hw
    change evalW x w (renameInput τ C.out) = true ↔ _
    rw [eval_renameInput, hu w ((sat x w).mp hw)]
    constructor <;> rintro ⟨a, b, ha, hb, hab, he, hxa, hxb⟩
    · refine ⟨τ a, τ b, hτ a ha, hτ b hb, ?_, ?_, hxa, hxb⟩
      · intro e
        exact hab (by simpa only [hτσ a ha, hτσ b hb] using congrArg σ e)
      · simpa only [hτσ a ha, hτσ b hb] using he
    · refine ⟨σ a, σ b, hσ a ha, hσ b hb, ?_, he, ?_, ?_⟩
      · intro e
        exact hab (by simpa only [hστ a ha, hστ b hb] using congrArg τ e)
      · simpa only [Function.comp_apply, hστ a ha] using hxa
      · simpa only [Function.comp_apply, hστ b hb] using hxb
  · exact fun i hi => ⟨nz _ (hZ.1 i hi).1, nz _ (hZ.1 i hi).2⟩
  · intro i hi m hm
    rcases hm with hl | hr
    · exact inp _ (fun k hk => hI.1 i hi k (Or.inl hk)) m hl
    · exact inp _ (fun k hk => hI.1 i hi k (Or.inr hk)) m hr

/-- An edge either already belonged to the smaller graph or meets the last vertex. -/
private theorem gP_succ {adj : Nat → Nat → Prop} (hsym : ∀ a b, adj a b → adj b a)
    (hirr : ∀ a, ¬ adj a a) (N : Nat) (x : Nat → Bool) :
    gP adj (N + 1) x ↔ gP adj N x ∨ (x N = true ∧ ∃ c, c < N ∧ adj N c ∧ x c = true) := by
  constructor
  · rintro ⟨a, b, ha, hb, hab, he, hxa, hxb⟩
    by_cases ea : a = N
    · subst a
      exact Or.inr ⟨hxa, b, by omega, he, hxb⟩
    by_cases eb : b = N
    · subst b
      exact Or.inr ⟨hxb, a, by omega, hsym _ _ he, hxa⟩
    exact Or.inl ⟨a, b, by omega, by omega, hab, he, hxa, hxb⟩
  · rintro (⟨a, b, ha, hb, hab, he, hx⟩ | ⟨hx, c, hc, he, hxc⟩)
    · exact ⟨a, b, by omega, by omega, hab, he, hx⟩
    · exact ⟨N, c, by omega, by omega, fun e => hirr c (e ▸ he), he, hx, hxc⟩

private def mergeInput (j N : Nat) (x : Nat → Bool) (i : Nat) : Bool :=
  if i = j then (x j || x N) else x i

private theorem gP_merge {adj : Nat → Nat → Prop} (hsym : ∀ a b, adj a b → adj b a)
    (hirr : ∀ a, ¬ adj a a) {N j : Nat} (hj : j < N)
    (htw : ∀ c, c < N → (adj N c ↔ adj j c)) (x : Nat → Bool) :
    gP adj N (mergeInput j N x) ↔ gP adj (N + 1) x := by
  have keep : ∀ i, x i = true → mergeInput j N x i = true := by
    intro i hi
    by_cases e : i = j
    · subst i; simp [mergeInput, hi]
    · simp [mergeInput, e, hi]
  have new : ∀ i, mergeInput j N x i = true → x i ≠ true → i = j ∧ x N = true := by
    intro i hi h
    by_cases e : i = j
    · subst i; exact ⟨rfl, by simpa [mergeInput, h] using hi⟩
    · exact absurd (by simpa [mergeInput, e] using hi) h
  rw [gP_succ hsym hirr]
  constructor
  · rintro ⟨a, b, ha, hb, hab, he, hxa, hxb⟩
    by_cases ea : x a = true
    · by_cases eb : x b = true
      · exact Or.inl ⟨a, b, ha, hb, hab, he, ea, eb⟩
      obtain ⟨rfl, hx⟩ := new b hxb eb
      exact Or.inr ⟨hx, a, ha, (htw a ha).mpr (hsym _ _ he), ea⟩
    obtain ⟨rfl, hx⟩ := new a hxa ea
    exact Or.inr ⟨hx, b, hb, (htw b hb).mpr he, by simpa [mergeInput, Ne.symm hab] using hxb⟩
  · rintro (⟨a, b, ha, hb, hab, he, hxa, hxb⟩ | ⟨hx, c, hc, he, hxc⟩)
    · exact ⟨a, b, ha, hb, hab, he, keep a hxa, keep b hxb⟩
    have hjc := (htw c hc).mp he
    exact ⟨j, c, hj, hc, fun e => hirr c (e ▸ hjc), hjc, by simp [mergeInput, hx], keep c hxc⟩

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

private theorem addTwin_computes {adj : Nat → Nat → Prop} {C : Circ} {j N g : Nat}
    (fresh : g ∉ C.ids) (hj : j < N) (hsym : ∀ a b, adj a b → adj b a)
    (hirr : ∀ a, ¬ adj a a) (htw : ∀ c, c < N → (adj N c ↔ adj j c))
    (hC : C.Computes (gP adj N)) : (addTwin C j N g).Computes (gP adj (N + 1)) := by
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
  rw [eval_redirect hg, (hC.2 _).2 v hs, gP_merge hsym hirr hj htw]

-- 3. last vertex: false twin costs one gate
theorem gfeasible_up_twin_last (adj : Nat → Nat → Prop) (hsym : ∀ a b, adj a b → adj b a)
    (hirr : ∀ a, ¬ adj a a) (N s j : Nat) (hj : j < N) (htw : ∀ c, c < N → (adj N c ↔ adj j c))
    (h : GFeasible adj N s) : GFeasible adj (N + 1) (s + 1) := by
  obtain ⟨C, hC, hZ, hI, hs⟩ := h
  obtain ⟨g, hg⟩ := exists_rank_bound C.ids (fun k => k)
  have fresh : g ∉ C.ids := fun h => Nat.lt_irrefl g (hg g h)
  have old : ∀ k ∈ C.ids, (addTwin C j N g).defn k = redirectGate j g (C.defn k) := by
    intro k hk
    simp [addTwin, Nat.ne_of_lt (hg k hk)]
  have nz : ∀ w, w ≠ W.zero → redirect j g w ≠ .zero := by
    intro w hw e
    exact hw ((redirect_eq e).resolve_left (by simp))
  refine ⟨addTwin C j N g, addTwin_computes fresh hj hsym hirr htw hC, ⟨?_, nz _ hZ.2⟩,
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

/-- The old wires remain available while the output tracks a new computation. -/
private structure Extension (C D : Circ) (n : Nat) : Prop where
  wf : D.WF
  zf : D.ZF
  bound : D.InLt n
  mem : ∀ m ∈ C.ids, m ∈ D.ids
  sat : ∀ x v, D.Sat x v → C.Sat x v

/-- Combine a wire and the current output, giving the fresh gate a rank above all old ranks. -/
private theorem addOutput {C D : Circ} {n : Nat} (h : Extension C D n) (op : Op) (w : W)
    (hz : w ≠ .zero) (hi : ∀ i, w = .inp i → i < n) (hg : ∀ m, w = .gate m → m ∈ D.ids) :
    ∃ E, Extension C E n ∧ E.size = D.size + 1 ∧
      ∀ x v, E.Sat x v → D.Sat x v ∧ evalW x v E.out = evalG x v ⟨op, w, D.out⟩ := by
  obtain ⟨hnd, rk, hrk, hout⟩ := h.wf
  obtain ⟨g, hgt⟩ := exists_rank_bound D.ids (fun i => i)
  obtain ⟨r, hr⟩ := exists_rank_bound D.ids rk
  let E : Circ := ⟨g :: D.ids, fun i => if i = g then ⟨op, w, D.out⟩ else D.defn i, .gate g⟩
  let rank := fun i => if i = g then r else rk i
  have old : ∀ i ∈ D.ids, E.defn i = D.defn i := by
    intro i hi
    simp [E, Nat.ne_of_lt (hgt i hi)]
  have rold : ∀ i ∈ D.ids, rank i = rk i := by
    intro i hi
    simp [rank, Nat.ne_of_lt (hgt i hi)]
  have fresh : g ∉ D.ids := fun e => Nat.lt_irrefl g (hgt g e)
  have here : E.defn g = ⟨op, w, D.out⟩ := by simp [E]
  have mem : ∀ i ∈ D.ids, i ∈ E.ids := fun _ hi => List.mem_cons_of_mem _ hi
  have sat : ∀ x v, E.Sat x v → D.Sat x v := by
    intro x v hv i hi
    rw [← old i hi]
    exact hv i (mem i hi)
  refine ⟨E, ⟨⟨List.nodup_cons.mpr ⟨fresh, hnd⟩, rank, ?_, ?_⟩, ⟨?_, by simp [E]⟩,
    ⟨?_, by simp [E]⟩, fun i hi => mem i (h.mem i hi), fun x v hv => h.sat x v (sat x v hv)⟩,
    rfl, ?_⟩
  · intro i hi m hm
    rcases List.mem_cons.mp hi with rfl | hi
    · rw [here] at hm
      have hm' := hm.elim (hg m) (hout m)
      exact ⟨mem _ hm', by rw [rold m hm']; simpa [rank] using hr m hm'⟩
    · rw [old i hi] at hm
      obtain ⟨hmem, hlt⟩ := hrk i hi m hm
      exact ⟨mem _ hmem, by rwa [rold m hmem, rold i hi]⟩
  · intro m hm
    cases hm
    exact List.mem_cons_self
  · intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · rw [here]; exact ⟨hz, h.zf.2⟩
    · rw [old i hi]; exact h.zf.1 i hi
  · intro i hmem m hm
    rcases List.mem_cons.mp hmem with rfl | hmem
    · rw [here] at hm
      exact hm.elim (hi m) (h.bound.2 m)
    · rw [old i hmem] at hm
      exact h.bound.1 i hmem m hm
  · intro x v hv
    refine ⟨sat x v hv, ?_⟩
    rw [← here]
    exact hv g List.mem_cons_self

private theorem orChain {C : Circ} {n : Nat} (hw : C.WF) (hz : C.ZF) (hi : C.InLt n)
    (L : List Nat) (hne : L ≠ []) (hb : ∀ i ∈ L, i < n) :
    ∃ D, Extension C D n ∧ D.size + 1 = C.size + L.length ∧
      ∀ x v, D.Sat x v → (evalW x v D.out = true ↔ ∃ i ∈ L, x i = true) := by
  induction L with
  | nil => exact absurd rfl hne
  | cons i t ih =>
    have hilt := hb i List.mem_cons_self
    by_cases ht : t = []
    · subst t
      obtain ⟨hnd, rk, hrk, _⟩ := hw
      let D := { C with out := W.inp i }
      refine ⟨D, ⟨⟨hnd, rk, hrk, by simp [D]⟩, ⟨hz.1, by simp [D]⟩,
        ⟨hi.1, ?_⟩, fun _ h => h, fun _ _ h => h⟩, rfl, ?_⟩
      · intro m hm
        cases hm
        exact hilt
      · simp [D, evalW]
    obtain ⟨D, hD, hs, he⟩ := ih ht (fun j hj => hb j (List.mem_cons_of_mem _ hj))
    obtain ⟨E, hE, hs', he'⟩ := addOutput hD .or (.inp i) (by simp)
      (by intro m hm; cases hm; exact hilt) (by simp)
    refine ⟨E, hE, by rw [hs', hs, List.length_cons]; omega, ?_⟩
    intro x v hv
    obtain ⟨hvD, e⟩ := he' x v hv
    rw [e]
    change (x i || evalW x v D.out) = true ↔ _
    rw [Bool.or_eq_true, he x v hvD]
    simp [List.mem_cons, or_and_right, exists_or]

-- 4. last vertex: a vertex with neighbour list L costs at most |L| + 1 gates
theorem gfeasible_up_vertex_last (adj : Nat → Nat → Prop) (hsym : ∀ a b, adj a b → adj b a)
    (hirr : ∀ a, ¬ adj a a) (N s : Nat) (L : List Nat) (hLne : L ≠ [])
    (hL : ∀ c, c < N → (adj N c ↔ c ∈ L)) (h : GFeasible adj N s) :
    GFeasible adj (N + 1) (s + L.length + 1) := by
  obtain ⟨C, hC, hZ, hI, hs⟩ := h
  have hi : C.InLt (N + 1) :=
    ⟨fun i h m hm => Nat.lt_succ_of_lt (hI.1 i h m hm), fun m hm => Nat.lt_succ_of_lt (hI.2 m hm)⟩
  -- Even a nonempty list may have no entries in range, so we handle the empty case anyway.
  let T := L.filter (fun i => decide (i < N))
  have mem : ∀ i, i ∈ T ↔ i < N ∧ adj N i := by
    intro i
    simp only [T, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun ⟨h, hi⟩ => ⟨hi, (hL i hi).mpr h⟩, fun ⟨hi, h⟩ => ⟨(hL i hi).mp h, hi⟩⟩
  have splitEdge : ∀ x, gP adj (N + 1) x ↔
      gP adj N x ∨ (x N = true ∧ ∃ i ∈ T, x i = true) := by
    intro x
    simp only [gP_succ hsym hirr, mem, and_assoc]
  by_cases ht : T = []
  · have hpos := List.length_pos_iff.mpr hLne
    refine ⟨C, ⟨hC.1, ?_⟩, hZ, hi, by omega⟩
    intro x
    simpa [splitEdge, ht] using hC.2 x
  obtain ⟨D, hD, hsD, evalD⟩ := orChain hC.1 hZ hi T ht
    (fun i h => Nat.lt_succ_of_lt ((mem i).mp h).1)
  obtain ⟨E, hE, hsE, evalE⟩ := addOutput hD .and (.inp N) (by simp)
    (by intro m hm; cases hm; omega) (by simp)
  obtain ⟨_, _, _, hout⟩ := hC.1
  obtain ⟨F, hF, hsF, evalF⟩ := addOutput hE .or C.out hZ.2 hi.2
    (fun m hm => hE.mem m (hout m hm))
  refine ⟨F, ⟨hF.wf, ?_⟩, hF.zf, hF.bound, ?_⟩
  · intro x
    refine ⟨exists_sat _ hF.wf x, ?_⟩
    intro v hv
    obtain ⟨hvE, ef⟩ := evalF x v hv
    obtain ⟨hvD, ee⟩ := evalE x v hvE
    rw [ef]
    change (evalW x v C.out || evalW x v E.out) = true ↔ _
    rw [ee]
    change (evalW x v C.out || (x N && evalW x v D.out)) = true ↔ _
    rw [Bool.or_eq_true, Bool.and_eq_true, (hC.2 x).2 v (hF.sat x v hv), evalD x v hvD, splitEdge]
  · have hlen : T.length ≤ L.length := List.length_filter_le _ _
    omega

private theorem gP_ext (adj : Nat → Nat → Prop) (N : Nat) (x : Nat → Bool) :
    gP adj (N + 1) (ext N x) ↔ gP adj N x := by
  have old : ∀ i, i < N → ext N x i = x i := by
    intro i hi
    simp [ext, Nat.ne_of_lt hi, tau, hi]
  have lt : ∀ i, i < N + 1 → ext N x i = true → i < N := by
    intro i hi hx
    have : i ≠ N := by intro e; simp [ext, e] at hx
    omega
  constructor <;> rintro ⟨a, b, ha, hb, hab, he, hxa, hxb⟩
  · have ha' := lt a ha hxa
    have hb' := lt b hb hxb
    exact ⟨a, b, ha', hb', hab, he, (old a ha').symm.trans hxa, (old b hb').symm.trans hxb⟩
  · exact ⟨a, b, by omega, by omega, hab, he, (old a ha).trans hxa, (old b hb).trans hxb⟩

private theorem restrict_gP {C : Circ} {adj : Nat → Nat → Prop} {N : Nat}
    (hC : C.Computes (gP adj (N + 1))) : (C.restrict N).Computes (gP adj N) := by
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
    rw [evalW_relabel, hu w ((hsat x w).mp hw), gP_ext]

private theorem gP_not_single (adj : Nat → Nat → Prop) (N i : Nat) : ¬ gP adj N (e1 i) := by
  rintro ⟨a, b, ha, hb, hab, _, hxa, hxb⟩
  exact not_thr2P_single N i ⟨a, b, ha, hb, hab, hxa, hxb⟩

/-- Without a reader of N, the same valuation would work for the singleton and the edge. -/
private theorem last_reader {C : Circ} {adj : Nat → Nat → Prop} {N : Nat}
    (hC : C.Computes (gP adj (N + 1))) (hsym : ∀ a b, adj a b → adj b a)
    (hrel : ∃ c, c < N ∧ adj N c) : ∃ k ∈ C.ids, (C.defn k).reads (.inp N) := by
  obtain ⟨a, ha, hadj⟩ := hrel
  have hout : ∀ i, C.out ≠ .inp i := by
    intro i e
    obtain ⟨⟨v, hv⟩, hu⟩ := hC.2 (e1 i)
    exact gP_not_single adj (N + 1) i ((hu v hv).mp (by simp [e, evalW, e1]))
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
  apply gP_not_single adj (N + 1) a
  apply (hu v hv).mp
  rw [he]
  exact ((hC.2 _).2 v hv').mpr
    ⟨a, N, by omega, by omega, by omega, hsym _ _ hadj, by simp [e2], by simp [e2]⟩

-- 5. last vertex: deleting a non-isolated vertex removes at least one gate
theorem gfeasible_down_last (adj : Nat → Nat → Prop) (hsym : ∀ a b, adj a b → adj b a)
    (N s : Nat) (hrel : ∃ c, c < N ∧ adj N c) (hne : ∃ a b, a < N ∧ b < N ∧ a ≠ b ∧ adj a b)
    (h : GFeasible adj (N + 1) s) : 1 ≤ s ∧ GFeasible adj N (s - 1) := by
  obtain ⟨C, hC, _, hI, hs⟩ := h
  obtain ⟨k, hk, hr⟩ := last_reader hC hsym hrel
  have hI0 : (C.restrict N).InLt N := restrict_InLt C (N + 1) N hI (Nat.lt_succ_self _)
  have hz := restrict_zero_reader C N k hr
  obtain ⟨hD, hsize⟩ := replace_zero_step (C.restrict N) _ (restrict_gP hC) k hk hz
  have hI1 := replace_InLt (C.restrict N) N k _ hI0 hk (zw_reads _ hz)
  obtain ⟨a, b, ha, hb, hab, he⟩ := hne
  have hp : ∃ x, gP adj N x := ⟨fun _ => true, a, b, ha, hb, hab, he, rfl, rfl⟩
  obtain ⟨D, h1, h2, h3, h4⟩ := elim_zero _ hp N _ _ rfl hD hI1
  have hbound : (C.restrict N).size ≤ s := hs
  exact ⟨by omega, D, h1, h2, h3, by omega⟩

/-- Enumerate the surviving vertices first, then y. -/
private def moveLast (N y i : Nat) := if i < N then delIdx y i else y

private theorem moveLast_tau {N y a : Nat} (hy : y < N + 1) (ha : a < N + 1) (h : a ≠ y) :
    moveLast N y (tau y a) = a := by
  rw [moveLast, ite_eq_left (tau_lt y a N ha h hy)]
  unfold delIdx tau
  split
  · rfl
  · split <;> omega

private theorem moveLast_iff (adj : Nat → Nat → Prop) (N s y : Nat) (hy : y < N + 1) :
    GFeasible adj (N + 1) s ↔
      GFeasible (fun a b => adj (moveLast N y a) (moveLast N y b)) (N + 1) s := by
  let σ := moveLast N y
  let τ := fun a => if a = y then N else tau y a
  have hσ : ∀ a, a < N + 1 → σ a < N + 1 := by
    intro a _
    unfold σ moveLast
    split
    · exact sig_lt y a N (by assumption) hy
    · exact hy
  have hτ : ∀ a, a < N + 1 → τ a < N + 1 := by
    intro a ha
    unfold τ
    split
    · omega
    · exact Nat.lt_succ_of_lt (tau_lt y a N ha (by assumption) hy)
  have hστ : ∀ a, a < N + 1 → τ (σ a) = a := by
    intro a ha
    by_cases h : a < N
    · have e : σ a = sig y a := ite_eq_left h
      simp only [e, τ, sig_ne, ite_false, tau_sig]
    · have e : σ a = y := ite_eq_right h
      simp only [e, τ, ite_true]
      omega
  have hτσ : ∀ a, a < N + 1 → σ (τ a) = a := by
    intro a ha
    by_cases e : a = y
    · subst a; simp [τ, σ, moveLast]
    · rw [show τ a = tau y a from ite_eq_right e]
      exact moveLast_tau hy ha e
  constructor
  · exact gfeasible_perm adj _ s σ τ hσ hτ hστ hτσ
  · intro h
    apply gfeasible_congr _ adj _ s _ (gfeasible_perm _ _ s τ σ hτ hσ hτσ hστ h)
    intro a b ha hb
    change adj (σ (τ a)) (σ (τ b)) ↔ adj a b
    rw [hτσ a ha, hτσ b hb]

private theorem moveLast_old (adj : Nat → Nat → Prop) (N y a b : Nat) (ha : a < N) (hb : b < N) :
    adj (moveLast N y a) (moveLast N y b) ↔ delAdj adj y a b := by
  simp [moveLast, ha, hb, delAdj]

-- 6. any vertex y
theorem gfeasible_delete (adj : Nat → Nat → Prop) (hsym : ∀ a b, adj a b → adj b a)
    (N s y : Nat) (hy : y < N + 1) (hrel : ∃ c, c < N + 1 ∧ c ≠ y ∧ adj y c)
    (hne : ∃ a b, a < N + 1 ∧ b < N + 1 ∧ a ≠ y ∧ b ≠ y ∧ a ≠ b ∧ adj a b)
    (h : GFeasible adj (N + 1) s) : 1 ≤ s ∧ GFeasible (delAdj adj y) N (s - 1) := by
  let A := fun a b => adj (moveLast N y a) (moveLast N y b)
  have sym : ∀ a b, A a b → A b a := fun _ _ => hsym _ _
  have rel : ∃ c, c < N ∧ A N c := by
    obtain ⟨c, hc, hcy, he⟩ := hrel
    refine ⟨tau y c, tau_lt _ _ _ hc hcy hy, ?_⟩
    unfold A
    rw [moveLast_tau hy hc hcy]
    simpa [moveLast] using he
  have edge : ∃ a b, a < N ∧ b < N ∧ a ≠ b ∧ A a b := by
    obtain ⟨a, b, ha, hb, hay, hby, hab, he⟩ := hne
    refine ⟨tau y a, tau y b, tau_lt _ _ _ ha hay hy, tau_lt _ _ _ hb hby hy,
      tau_inj _ _ _ hay hby hab, ?_⟩
    unfold A
    rwa [moveLast_tau hy ha hay, moveLast_tau hy hb hby]
  obtain ⟨hs, hA⟩ := gfeasible_down_last A sym N s rel edge ((moveLast_iff adj N s y hy).mp h)
  exact ⟨hs, gfeasible_congr A _ N _ (moveLast_old adj N y) hA⟩

-- 7. false twins, any vertex: c(G) = c(G - y) + 1
theorem gfeasible_twin_iff (adj : Nat → Nat → Prop) (hsym : ∀ a b, adj a b → adj b a)
    (hirr : ∀ a, ¬ adj a a) (N s y y' : Nat) (hy : y < N + 1) (hy' : y' < N + 1) (hne : y ≠ y')
    (hnb : ∀ c, c < N + 1 → c ≠ y → c ≠ y' → (adj y c ↔ adj y' c)) (hnadj : ¬ adj y y')
    (hrel : ∃ c, c < N + 1 ∧ adj y c) :
    GFeasible adj (N + 1) (s + 1) ↔ GFeasible (delAdj adj y) N s := by
  constructor
  · intro h
    obtain ⟨c, hc, he⟩ := hrel
    have hcy : c ≠ y := fun e => hirr y (e ▸ he)
    have hcy' : c ≠ y' := fun e => hnadj (e ▸ he)
    have edge := (hnb c hc hcy hcy').mp he
    exact (gfeasible_delete adj hsym N (s + 1) y hy ⟨c, hc, hcy, he⟩
      ⟨y', c, hy', hc, Ne.symm hne, hcy, Ne.symm hcy', edge⟩ h).2
  · intro h
    let A := fun a b => adj (moveLast N y a) (moveLast N y b)
    have sym : ∀ a b, A a b → A b a := fun _ _ => hsym _ _
    have irr : ∀ a, ¬ A a a := fun _ => hirr _
    have hj := tau_lt y y' N hy' (Ne.symm hne) hy
    have twins : ∀ c, c < N → (A N c ↔ A (tau y y') c) := by
      intro c hc
      unfold A
      rw [moveLast_tau hy hy' (Ne.symm hne)]
      have last : moveLast N y N = y := ite_eq_right (Nat.lt_irrefl _)
      have old : moveLast N y c = sig y c := ite_eq_left hc
      rw [last, old]
      by_cases e : sig y c = y'
      · simp [e, hnadj, hirr]
      · exact hnb _ (sig_lt _ _ _ hc hy) (sig_ne _ _) e
    apply (moveLast_iff adj N (s + 1) y hy).mpr
    apply gfeasible_up_twin_last A sym irr N s _ hj twins
    exact gfeasible_congr _ A N s (fun a b ha hb => (moveLast_old adj N y a b ha hb).symm) h

#print axioms gfeasible_perm
#print axioms gfeasible_up_twin_last
#print axioms gfeasible_up_vertex_last
#print axioms gfeasible_down_last
#print axioms gfeasible_delete
#print axioms gfeasible_twin_iff

end Thr2Bound
