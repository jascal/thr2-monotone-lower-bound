import Bound.T2Nested1
/-! Nested threshold-2 gate lists, part 2: the multipartite block on an arbitrary wire list.
    The m wires of `X` are placed on the first m edges of the complete multipartite graph with part sizes `Q`
    (the placement `ends Q` of `T2Build5`); vertex ORs, a solver `rec` (with OR output) on every live part,
    the threshold-3 counter on the part ORs, and a final OR chain. With `f` the block also returns the OR of
    all wires, for 2 more gates when there are at least three live parts. Core Lean only. -/
namespace T2Build
open Thr2 Thr2Bound

/-- the wire lists of the live parts: `vlists` with positions replaced by the wires of `X` -/
def wl (X : List Nat) (Q : List Nat) : List (List (List Nat)) :=
  (vlists X.length Q).map (fun Ls => Ls.map (fun L => L.map (fun t => X.getD t 0)))

/-- exact number of gates of the multipartite block on `m` wires, parts solved at cost `cst` -/
def mcost (cst : Nat → Nat) (m : Nat) (Q : List Nat) (f : Bool) : Nat :=
  ((vlists m Q).map jcost).sum + ((vlists m Q).map (fun Ls => cst Ls.length)).sum
    + (5 * (vlists m Q).length - 13) + (if f then min ((vlists m Q).length - 1) 2 else 0)
    + ((vlists m Q).countP (fun Ls => decide (2 ≤ Ls.length)) + (if 3 ≤ (vlists m Q).length then 1 else 0) - 1)

def multiF (n : Nat) (rec : List Nat → List Gt → SRes) (Q : List Nat) (X : List Nat) (D : List Gt) : SRes :=
  ((none, some (join n ((mapR n rec (mapJJ n (wl X Q) D).1 (mapJJ n (wl X Q) D).2).1.2 ++
      (t3 n (mapR n rec (mapJJ n (wl X Q) D).1 (mapJJ n (wl X Q) D).2).1.1
        (mapR n rec (mapJJ n (wl X Q) D).1 (mapJJ n (wl X Q) D).2).2).1.toList)
      (t3 n (mapR n rec (mapJJ n (wl X Q) D).1 (mapJJ n (wl X Q) D).2).1.1
        (mapR n rec (mapJJ n (wl X Q) D).1 (mapJJ n (wl X Q) D).2).2).2).1),
   (join n ((mapR n rec (mapJJ n (wl X Q) D).1 (mapJJ n (wl X Q) D).2).1.2 ++
      (t3 n (mapR n rec (mapJJ n (wl X Q) D).1 (mapJJ n (wl X Q) D).2).1.1
        (mapR n rec (mapJJ n (wl X Q) D).1 (mapJJ n (wl X Q) D).2).2).1.toList)
      (t3 n (mapR n rec (mapJJ n (wl X Q) D).1 (mapJJ n (wl X Q) D).2).1.1
        (mapR n rec (mapJJ n (wl X Q) D).1 (mapJJ n (wl X Q) D).2).2).2).2)

def multiT (n : Nat) (rec : List Nat → List Gt → SRes) (Q : List Nat) (X : List Nat) (D : List Gt) : SRes :=
  ((some (t3O n (mapR n rec (mapJJ n (wl X Q) D).1 (mapJJ n (wl X Q) D).2).1.1
        (mapR n rec (mapJJ n (wl X Q) D).1 (mapJJ n (wl X Q) D).2).2).1.1,
    some (join n ((mapR n rec (mapJJ n (wl X Q) D).1 (mapJJ n (wl X Q) D).2).1.2 ++
      (t3O n (mapR n rec (mapJJ n (wl X Q) D).1 (mapJJ n (wl X Q) D).2).1.1
        (mapR n rec (mapJJ n (wl X Q) D).1 (mapJJ n (wl X Q) D).2).2).1.2.toList)
      (t3O n (mapR n rec (mapJJ n (wl X Q) D).1 (mapJJ n (wl X Q) D).2).1.1
        (mapR n rec (mapJJ n (wl X Q) D).1 (mapJJ n (wl X Q) D).2).2).2).1),
   (join n ((mapR n rec (mapJJ n (wl X Q) D).1 (mapJJ n (wl X Q) D).2).1.2 ++
      (t3O n (mapR n rec (mapJJ n (wl X Q) D).1 (mapJJ n (wl X Q) D).2).1.1
        (mapR n rec (mapJJ n (wl X Q) D).1 (mapJJ n (wl X Q) D).2).2).1.2.toList)
      (t3O n (mapR n rec (mapJJ n (wl X Q) D).1 (mapJJ n (wl X Q) D).2).1.1
        (mapR n rec (mapJJ n (wl X Q) D).1 (mapJJ n (wl X Q) D).2).2).2).2)

def multiStep (n : Nat) (rec : List Nat → List Gt → SRes) (Q : List Nat) (f : Bool) (X : List Nat) (D : List Gt) : SRes :=
  if f then multiT n rec Q X D else multiF n rec Q X D

/-- all wires are true on the all-true input (gates are AND/OR, no constants) -/
theorem wv_true (n : Nat) : ∀ (D : List Gt) (w : Nat), wv n (fun _ => true) D w = true
  | [], _ => rfl
  | g :: D, w => by
    rw [wv]
    split
    · rw [wv_true n D, wv_true n D]; cases g.op <;> rfl
    · exact wv_true n D w

theorem live_count (n : Nat) (Q : List Nat) (x : Nat → Bool) :
    ((vlists n Q).map (fun Ls => Ls.countP (fun L => L.any x))).countP (fun c => decide (1 ≤ c))
      = (List.range Q.length).countP (fun k => decide (1 ≤ ckE n (fun k => Q.getD k 0) (ends Q) x k)) := by
  unfold vlists
  have nz : ∀ (Ls : List (List Nat)), 1 ≤ Ls.countP (fun L => L.any x) → (!Ls.isEmpty) = true := by
    intro Ls h; cases Ls <;> simp_all
  rw [List.countP_map,
    countP_filter_imp (p := (fun c => decide (1 ≤ c)) ∘ fun Ls => List.countP (fun L => L.any x) Ls)
      (fun Ls h => nz Ls (by simpa using h)),
    List.countP_map]
  simp only [Function.comp_def, part_count]

/-- some live part has a lit vertex iff some input is true -/
theorem or_vlists (n : Nat) (Q : List Nat) (hcap : n ≤ cap Q) (x : Nat → Bool) :
    1 ≤ ((vlists n Q).map (fun Ls => Ls.countP (fun L => L.any x))).countP (fun c => decide (1 ≤ c))
      ↔ orAll n x := by
  obtain ⟨hE, _⟩ := ends_spec n Q hcap
  rw [live_count, cnt1]
  constructor
  · rintro ⟨k, _, hk⟩
    obtain ⟨i, t, _, ht, _, hx⟩ := (ck_one n _ (ends Q) x k).mp (by simpa using hk)
    exact ⟨t, ht, hx⟩
  · rintro ⟨t, ht, hx⟩
    obtain ⟨o1, o2, o3, o4⟩ := hE t ht
    refine ⟨(ends Q t).1, by omega, ?_⟩
    have : 1 ≤ ckE n (fun k => Q.getD k 0) (ends Q) x (ends Q t).1 :=
      (ck_one n _ (ends Q) x _).mpr ⟨_, t, o3, ht, (incE_iff _ t _ _).mpr (Or.inl ⟨rfl, rfl⟩), hx⟩
    simpa using this

theorem wl_ok {n : Nat} {D : List Gt} (X : List Nat) (Q : List Nat) (hX : ∀ b ∈ X, b < n + D.length) :
    ∀ Ls ∈ wl X Q, Ls ≠ [] ∧ ∀ L ∈ Ls, L ≠ [] ∧ ∀ b ∈ L, b < n + D.length := by
  intro Ls hLs
  obtain ⟨Ls0, h0, rfl⟩ := List.mem_map.mp hLs
  obtain ⟨ne0, ok0⟩ := vlists_ok X.length Q Ls0 h0
  refine ⟨by simpa using ne0, ?_⟩
  intro L hL
  obtain ⟨L0, hL0, rfl⟩ := List.mem_map.mp hL
  obtain ⟨ne1, ok1⟩ := ok0 L0 hL0
  refine ⟨by simpa using ne1, ?_⟩
  intro b hb
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hb
  exact hX _ (getD_mem X t (by simpa using ok1 t ht))

theorem wl_len (X : List Nat) (Q : List Nat) : (wl X Q).map List.length = (vlists X.length Q).map List.length := by
  simp [wl, List.map_map, Function.comp_def]

theorem wl_jcost (X : List Nat) (Q : List Nat) : (wl X Q).map jcost = (vlists X.length Q).map jcost := by
  simp [wl, List.map_map, Function.comp_def, jcost]

theorem wl_count (n : Nat) (x : Nat → Bool) (D : List Gt) (X : List Nat) (Q : List Nat) :
    (wl X Q).map (fun Ls => Ls.countP (fun L => L.any (wv n x D)))
      = (vlists X.length Q).map (fun Ls => Ls.countP (fun L => L.any (fun t => wv n x D (X.getD t 0)))) := by
  simp [wl, List.map_map, Function.comp_def, List.countP_map, List.any_map]

/-- the stages shared by both variants: vertex ORs and the solver on every live part -/
theorem multi_pre (n : Nat) (rec : List Nat → List Gt → SRes) (cst : Nat → Nat)
    (hrec : ∀ X D, X ≠ [] → (∀ b ∈ X, b < n + D.length) → SPost n true X D (rec X D) (cst X.length))
    (Q : List Nat) (X : List Nat) (D : List Gt) (hX : ∀ b ∈ X, b < n + D.length) :
    Ext n D (mapR n rec (mapJJ n (wl X Q) D).1 (mapJJ n (wl X Q) D).2).2
      (((vlists X.length Q).map jcost).sum + ((vlists X.length Q).map (fun Ls => cst Ls.length)).sum) ∧
    (∀ z ∈ (mapR n rec (mapJJ n (wl X Q) D).1 (mapJJ n (wl X Q) D).2).1.1,
      z < n + (mapR n rec (mapJJ n (wl X Q) D).1 (mapJJ n (wl X Q) D).2).2.length) ∧
    (∀ w ∈ (mapR n rec (mapJJ n (wl X Q) D).1 (mapJJ n (wl X Q) D).2).1.2,
      w < n + (mapR n rec (mapJJ n (wl X Q) D).1 (mapJJ n (wl X Q) D).2).2.length) ∧
    (mapR n rec (mapJJ n (wl X Q) D).1 (mapJJ n (wl X Q) D).2).1.1.length = (vlists X.length Q).length ∧
    (mapR n rec (mapJJ n (wl X Q) D).1 (mapJJ n (wl X Q) D).2).1.2.length
      = (vlists X.length Q).countP (fun Ls => decide (2 ≤ Ls.length)) ∧
    ∀ x, (mapR n rec (mapJJ n (wl X Q) D).1 (mapJJ n (wl X Q) D).2).1.1.countP
          (wv n x (mapR n rec (mapJJ n (wl X Q) D).1 (mapJJ n (wl X Q) D).2).2)
        = ((vlists X.length Q).map (fun Ls => Ls.countP (fun L => L.any (fun t => wv n x D (X.getD t 0))))).countP
          (fun c => decide (1 ≤ c)) ∧
      (mapR n rec (mapJJ n (wl X Q) D).1 (mapJJ n (wl X Q) D).2).1.2.any
          (wv n x (mapR n rec (mapJJ n (wl X Q) D).1 (mapJJ n (wl X Q) D).2).2)
        = ((vlists X.length Q).map (fun Ls => Ls.countP (fun L => L.any (fun t => wv n x D (X.getD t 0))))).any
          (fun c => decide (2 ≤ c)) := by
  have ok := wl_ok (n := n) (D := D) X Q hX
  obtain ⟨e1, lt1, len1, v1⟩ := mapJJ_spec n (wl X Q) D (fun Ls hLs => (ok Ls hLs).2)
  have ne1 : ∀ Y ∈ (mapJJ n (wl X Q) D).1, Y ≠ [] := by
    intro Y hY e
    have h1 : Y.length ∈ (mapJJ n (wl X Q) D).1.map List.length := List.mem_map.mpr ⟨Y, hY, rfl⟩
    rw [len1] at h1
    obtain ⟨Ls, hLs, hl⟩ := List.mem_map.mp h1
    rw [e] at hl
    exact (ok Ls hLs).1 (List.length_eq_zero_iff.mp hl)
  obtain ⟨e2, lz2, lw2, nz2, nw2, v2⟩ := mapR_spec n rec cst hrec (mapJJ n (wl X Q) D).1 (mapJJ n (wl X Q) D).2
    (fun Y hY => ⟨ne1 Y hY, lt1 Y hY⟩)
  rw [wl_len] at len1
  rw [wl_jcost] at e1
  have lenY : (mapJJ n (wl X Q) D).1.length = (vlists X.length Q).length := by
    have := congrArg List.length len1
    simpa using this
  have cs : ((mapJJ n (wl X Q) D).1.map (fun Y => cst Y.length)).sum
      = ((vlists X.length Q).map (fun Ls => cst Ls.length)).sum := by
    have := congrArg (fun l => (l.map (fun m => cst m)).sum) len1
    simpa [List.map_map, Function.comp_def] using this
  have cw : (mapJJ n (wl X Q) D).1.countP (fun Y => decide (2 ≤ Y.length))
      = (vlists X.length Q).countP (fun Ls => decide (2 ≤ Ls.length)) := by
    have := congrArg (fun l => l.countP (fun m => decide (2 ≤ m))) len1
    simpa [List.countP_map, Function.comp_def] using this
  rw [cs] at e2
  refine ⟨e1.trans e2, lz2, lw2, by rw [nz2, lenY], by rw [nw2, cw], fun x => ⟨?_, ?_⟩⟩
  · rw [countP_of_map_eq (g := fun (Y : List Nat) => decide (1 ≤ Y.countP (wv n x (mapJJ n (wl X Q) D).2))) (v2 x).1]
    have := congrArg (fun l => l.countP (fun c => decide (1 ≤ c))) ((v1 x).trans (wl_count n x D X Q))
    simpa [List.countP_map, Function.comp_def] using this
  · rw [(v2 x).2]
    have := congrArg (fun l => l.any (fun c => decide (2 ≤ c))) ((v1 x).trans (wl_count n x D X Q))
    simpa [List.any_map, Function.comp_def] using this

/-- the vertex-list predicate on the wires of `X` is threshold-2 of those wires -/
theorem sem_wires (n : Nat) (x : Nat → Bool) (D : List Gt) (X : List Nat) (Q : List Nat) (hcap : X.length ≤ cap Q) :
    sem X.length Q (fun t => wv n x D (X.getD t 0)) = decide (2 ≤ X.countP (wv n x D)) := by
  rw [Bool.eq_iff_iff, sem_thr2 X.length Q hcap, decide_eq_true_eq, countP_getD, cnt2]

theorem multiF_spec (n : Nat) (rec : List Nat → List Gt → SRes) (cst : Nat → Nat)
    (hrec : ∀ X D, X ≠ [] → (∀ b ∈ X, b < n + D.length) → SPost n true X D (rec X D) (cst X.length))
    (Q : List Nat) (X : List Nat) (D : List Gt) (hm : 2 ≤ X.length) (hcap : X.length ≤ cap Q)
    (hX : ∀ b ∈ X, b < n + D.length) :
    SPost n false X D (multiF n rec Q X D) (mcost cst X.length Q false) := by
  obtain ⟨e2, lz2, lw2, nz2, nw2, v2⟩ := multi_pre n rec cst hrec Q X D hX
  obtain ⟨e3, l3, s3, v3⟩ := t3_spec n _ _ lz2
  rw [nz2] at s3 e3
  have lh : ∀ h ∈ (mapR n rec (mapJJ n (wl X Q) D).1 (mapJJ n (wl X Q) D).2).1.2 ++
      (t3 n (mapR n rec (mapJJ n (wl X Q) D).1 (mapJJ n (wl X Q) D).2).1.1
        (mapR n rec (mapJJ n (wl X Q) D).1 (mapJJ n (wl X Q) D).2).2).1.toList,
      h < n + (t3 n (mapR n rec (mapJJ n (wl X Q) D).1 (mapJJ n (wl X Q) D).2).1.1
        (mapR n rec (mapJJ n (wl X Q) D).1 (mapJJ n (wl X Q) D).2).2).2.length := by
    intro h hh
    rcases List.mem_append.mp hh with h1 | h1
    · exact e3.lt (lw2 h h1)
    · exact l3 h (by simpa using h1)
  have vh : ∀ x, ((mapR n rec (mapJJ n (wl X Q) D).1 (mapJJ n (wl X Q) D).2).1.2 ++
      (t3 n (mapR n rec (mapJJ n (wl X Q) D).1 (mapJJ n (wl X Q) D).2).1.1
        (mapR n rec (mapJJ n (wl X Q) D).1 (mapJJ n (wl X Q) D).2).2).1.toList).any
      (wv n x (t3 n (mapR n rec (mapJJ n (wl X Q) D).1 (mapJJ n (wl X Q) D).2).1.1
        (mapR n rec (mapJJ n (wl X Q) D).1 (mapJJ n (wl X Q) D).2).2).2)
      = decide (2 ≤ X.countP (wv n x D)) := by
    intro x
    have a1 : ∀ (o : Option Nat) (E : List Gt), o.toList.any (wv n x E) = optVal n x E o := by
      intro o E; cases o <;> simp [optVal]
    rw [List.any_append, a1, v3 x, e3.any x lw2, (v2 x).1, (v2 x).2, ← sem_wires n x D X Q hcap]
    rfl
  have nh : ((mapR n rec (mapJJ n (wl X Q) D).1 (mapJJ n (wl X Q) D).2).1.2 ++
      (t3 n (mapR n rec (mapJJ n (wl X Q) D).1 (mapJJ n (wl X Q) D).2).1.1
        (mapR n rec (mapJJ n (wl X Q) D).1 (mapJJ n (wl X Q) D).2).2).1.toList).length
      = (vlists X.length Q).countP (fun Ls => decide (2 ≤ Ls.length))
        + (if 3 ≤ (vlists X.length Q).length then 1 else 0) := by
    rw [List.length_append, nw2]
    congr 1
    cases h : (t3 n (mapR n rec (mapJJ n (wl X Q) D).1 (mapJJ n (wl X Q) D).2).1.1
        (mapR n rec (mapJJ n (wl X Q) D).1 (mapJJ n (wl X Q) D).2).2).1 with
    | none => rw [h] at s3; simp at s3 ⊢; omega
    | some w => rw [h] at s3; simp at s3 ⊢; omega
  have hne : (mapR n rec (mapJJ n (wl X Q) D).1 (mapJJ n (wl X Q) D).2).1.2 ++
      (t3 n (mapR n rec (mapJJ n (wl X Q) D).1 (mapJJ n (wl X Q) D).2).1.1
        (mapR n rec (mapJJ n (wl X Q) D).1 (mapJJ n (wl X Q) D).2).2).1.toList ≠ [] := by
    intro h0
    have h1 := vh (fun _ => true)
    rw [h0] at h1
    have h2 : 2 ≤ X.countP (wv n (fun _ => true) D) := by
      have : X.countP (wv n (fun _ => true) D) = X.length :=
        List.countP_eq_length.mpr (fun a _ => wv_true n D a)
      omega
    simp at h1
    omega
  obtain ⟨ej, lj, vj⟩ := join_spec n hne lh
  rw [nh] at ej
  unfold multiF
  refine ⟨((e2.trans e3).trans ej).cast (by simp [mcost]), ?_, by simp; omega, fun x => ?_, fun h => by cases h⟩
  · intro w hw; cases hw; exact lj
  · show wv n x _ _ = _
    rw [vj x, vh x]

theorem multiT_spec (n : Nat) (rec : List Nat → List Gt → SRes) (cst : Nat → Nat)
    (hrec : ∀ X D, X ≠ [] → (∀ b ∈ X, b < n + D.length) → SPost n true X D (rec X D) (cst X.length))
    (Q : List Nat) (X : List Nat) (D : List Gt) (hm : 2 ≤ X.length) (hcap : X.length ≤ cap Q)
    (hX : ∀ b ∈ X, b < n + D.length) :
    SPost n true X D (multiT n rec Q X D) (mcost cst X.length Q true) := by
  obtain ⟨e2, lz2, lw2, nz2, nw2, v2⟩ := multi_pre n rec cst hrec Q X D hX
  have hall : X.countP (wv n (fun _ => true) D) = X.length :=
    List.countP_eq_length.mpr (fun a _ => wv_true n D a)
  have orw : ∀ x, decide (1 ≤ (mapR n rec (mapJJ n (wl X Q) D).1 (mapJJ n (wl X Q) D).2).1.1.countP
      (wv n x (mapR n rec (mapJJ n (wl X Q) D).1 (mapJJ n (wl X Q) D).2).2))
      = decide (1 ≤ X.countP (wv n x D)) := by
    intro x
    rw [(v2 x).1, Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq, or_vlists X.length Q hcap,
      countP_getD, cnt1]
  have zne : (mapR n rec (mapJJ n (wl X Q) D).1 (mapJJ n (wl X Q) D).2).1.1 ≠ [] := by
    intro h0
    have h1 := orw (fun _ => true)
    have h2 : decide (1 ≤ X.countP (wv n (fun _ => true) D)) = true := decide_eq_true (by omega)
    rw [h0, h2] at h1
    simp at h1
  obtain ⟨e3, lo3, l3, s3, vo3, v3⟩ := t3O_spec n _ _ zne lz2
  rw [nz2] at s3 e3
  have lh : ∀ h ∈ (mapR n rec (mapJJ n (wl X Q) D).1 (mapJJ n (wl X Q) D).2).1.2 ++
      (t3O n (mapR n rec (mapJJ n (wl X Q) D).1 (mapJJ n (wl X Q) D).2).1.1
        (mapR n rec (mapJJ n (wl X Q) D).1 (mapJJ n (wl X Q) D).2).2).1.2.toList,
      h < n + (t3O n (mapR n rec (mapJJ n (wl X Q) D).1 (mapJJ n (wl X Q) D).2).1.1
        (mapR n rec (mapJJ n (wl X Q) D).1 (mapJJ n (wl X Q) D).2).2).2.length := by
    intro h hh
    rcases List.mem_append.mp hh with h1 | h1
    · exact e3.lt (lw2 h h1)
    · exact l3 h (by simpa using h1)
  have vh : ∀ x, ((mapR n rec (mapJJ n (wl X Q) D).1 (mapJJ n (wl X Q) D).2).1.2 ++
      (t3O n (mapR n rec (mapJJ n (wl X Q) D).1 (mapJJ n (wl X Q) D).2).1.1
        (mapR n rec (mapJJ n (wl X Q) D).1 (mapJJ n (wl X Q) D).2).2).1.2.toList).any
      (wv n x (t3O n (mapR n rec (mapJJ n (wl X Q) D).1 (mapJJ n (wl X Q) D).2).1.1
        (mapR n rec (mapJJ n (wl X Q) D).1 (mapJJ n (wl X Q) D).2).2).2)
      = decide (2 ≤ X.countP (wv n x D)) := by
    intro x
    have a1 : ∀ (o : Option Nat) (E : List Gt), o.toList.any (wv n x E) = optVal n x E o := by
      intro o E; cases o <;> simp [optVal]
    rw [List.any_append, a1, v3 x, e3.any x lw2, (v2 x).1, (v2 x).2, ← sem_wires n x D X Q hcap]
    rfl
  have nh : ((mapR n rec (mapJJ n (wl X Q) D).1 (mapJJ n (wl X Q) D).2).1.2 ++
      (t3O n (mapR n rec (mapJJ n (wl X Q) D).1 (mapJJ n (wl X Q) D).2).1.1
        (mapR n rec (mapJJ n (wl X Q) D).1 (mapJJ n (wl X Q) D).2).2).1.2.toList).length
      = (vlists X.length Q).countP (fun Ls => decide (2 ≤ Ls.length))
        + (if 3 ≤ (vlists X.length Q).length then 1 else 0) := by
    rw [List.length_append, nw2]
    congr 1
    cases h : (t3O n (mapR n rec (mapJJ n (wl X Q) D).1 (mapJJ n (wl X Q) D).2).1.1
        (mapR n rec (mapJJ n (wl X Q) D).1 (mapJJ n (wl X Q) D).2).2).1.2 with
    | none => rw [h] at s3; simp at s3 ⊢; omega
    | some w => rw [h] at s3; simp at s3 ⊢; omega
  have hne : (mapR n rec (mapJJ n (wl X Q) D).1 (mapJJ n (wl X Q) D).2).1.2 ++
      (t3O n (mapR n rec (mapJJ n (wl X Q) D).1 (mapJJ n (wl X Q) D).2).1.1
        (mapR n rec (mapJJ n (wl X Q) D).1 (mapJJ n (wl X Q) D).2).2).1.2.toList ≠ [] := by
    intro h0
    have h1 := vh (fun _ => true)
    rw [h0] at h1
    simp at h1
    omega
  obtain ⟨ej, lj, vj⟩ := join_spec n hne lh
  rw [nh] at ej
  unfold multiT
  refine ⟨((e2.trans e3).trans ej).cast (by simp [mcost]; omega), ?_, by simp; omega, fun x => ?_,
    fun _ => ⟨_, rfl, ej.lt lo3, fun x => ?_⟩⟩
  · intro w hw; cases hw; exact lj
  · show wv n x _ _ = _
    rw [vj x, vh x]
  · rw [ej.keep x _ lo3, vo3 x, orw x]

theorem multiStep_spec (n : Nat) (rec : List Nat → List Gt → SRes) (cst : Nat → Nat)
    (hrec : ∀ X D, X ≠ [] → (∀ b ∈ X, b < n + D.length) → SPost n true X D (rec X D) (cst X.length))
    (Q : List Nat) (f : Bool) (X : List Nat) (D : List Gt) (hm : 2 ≤ X.length) (hcap : X.length ≤ cap Q)
    (hX : ∀ b ∈ X, b < n + D.length) :
    SPost n f X D (multiStep n rec Q f X D) (mcost cst X.length Q f) := by
  cases f
  · exact multiF_spec n rec cst hrec Q X D hm hcap hX
  · exact multiT_spec n rec cst hrec Q X D hm hcap hX

end T2Build
