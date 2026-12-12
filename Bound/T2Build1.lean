import Circuits.Upper1
import Bound.Basic
/-! Upper-bound construction for threshold-2 (arXiv 2603.28954 App. A.2, gate list of LEAN_READY.md).
    Part 1: gate lists (newest gate first), their wire semantics, the bridge to `Circ`, and the
    OR-chain `join` (J) with its exact cost. Core Lean only. -/
namespace T2Build
open Thr2 Thr2Bound

structure Gt where
  op : Op
  l : Nat
  r : Nat

def bop : Op → Bool → Bool → Bool
  | .and, a, b => a && b
  | .or, a, b => a || b

/-- value of wire `w`; wires `< n` are inputs, wire `n + j` is gate `j` (the list is newest first). -/
def wv (n : Nat) (x : Nat → Bool) : List Gt → Nat → Bool
  | [], w => x w
  | g :: D, w => if w = n + D.length then bop g.op (wv n x D g.l) (wv n x D g.r) else wv n x D w

def Scoped (n : Nat) : List Gt → Prop
  | [] => True
  | g :: D => g.l < n + D.length ∧ g.r < n + D.length ∧ Scoped n D

def gateAt : List Gt → Nat → Gt
  | [], _ => ⟨.or, 0, 0⟩
  | g :: D, j => if j = D.length then g else gateAt D j

def tw (n w : Nat) : W := if w < n then .inp w else .gate (w - n)

def toCirc (n : Nat) (D : List Gt) (out : Nat) : Circ :=
  ⟨List.range D.length, fun j => ⟨(gateAt D j).op, tw n (gateAt D j).l, tw n (gateAt D j).r⟩, tw n out⟩

theorem wv_cons_lt {n : Nat} {x : Nat → Bool} {g : Gt} {D : List Gt} {w : Nat} (h : w < n + D.length) :
    wv n x (g :: D) w = wv n x D w := by
  rw [wv, ite_eq_right (by omega : ¬ _)]

theorem wv_emit (n : Nat) (x : Nat → Bool) (op : Op) (u v : Nat) (D : List Gt) :
    wv n x (⟨op, u, v⟩ :: D) (n + D.length) = bop op (wv n x D u) (wv n x D v) := by
  simp [wv]

theorem wv_inp {n : Nat} {x : Nat → Bool} : ∀ (D : List Gt) {w : Nat}, w < n → wv n x D w = x w
  | [], _, _ => rfl
  | _ :: D, _, h => by rw [wv_cons_lt (by omega), wv_inp D h]

theorem gateAt_scoped {n : Nat} : ∀ {D : List Gt} {j : Nat}, Scoped n D → j < D.length →
    (gateAt D j).l < n + j ∧ (gateAt D j).r < n + j
  | [], _, _, h => by simp at h
  | g :: D, j, hs, h => by
    by_cases e : j = D.length
    · subst e; simp only [gateAt, ite_eq_left]; exact ⟨hs.1, hs.2.1⟩
    · simp only [gateAt, ite_eq_right e]
      exact gateAt_scoped hs.2.2 (by simp at h; omega)

theorem wv_gate {n : Nat} {x : Nat → Bool} : ∀ {D : List Gt} {j : Nat}, Scoped n D → j < D.length →
    wv n x D (n + j) = bop (gateAt D j).op (wv n x D (gateAt D j).l) (wv n x D (gateAt D j).r)
  | [], _, _, h => by simp at h
  | g :: D, j, hs, h => by
    by_cases e : j = D.length
    · subst e
      simp only [gateAt, ite_eq_left]
      rw [wv, ite_eq_left rfl, wv_cons_lt hs.1, wv_cons_lt hs.2.1]
    · have hj : j < D.length := by simp at h; omega
      have b := gateAt_scoped hs.2.2 hj
      simp only [gateAt, ite_eq_right e]
      rw [wv_cons_lt (by omega), wv_cons_lt (by omega), wv_cons_lt (by omega)]
      exact wv_gate hs.2.2 hj

theorem tw_gate {n w m : Nat} (h : tw n w = .gate m) : n ≤ w ∧ m = w - n := by
  unfold tw at h; split at h
  · cases h
  · exact ⟨by omega, (W.gate.inj h).symm⟩

theorem tw_inp {n w m : Nat} (h : tw n w = .inp m) : w < n ∧ m = w := by
  unfold tw at h; split at h
  · exact ⟨by assumption, (W.inp.inj h).symm⟩
  · cases h

theorem tw_ne_zero (n w : Nat) : tw n w ≠ .zero := by
  unfold tw; split <;> simp

theorem evalG_bop (x v : Nat → Bool) (op : Op) (a b : W) :
    evalG x v ⟨op, a, b⟩ = bop op (evalW x v a) (evalW x v b) := by
  cases op <;> rfl

theorem evalW_tw {n : Nat} {x v : Nat → Bool} {D : List Gt} {K w : Nat}
    (hv : ∀ j, j < K → v j = wv n x D (n + j)) (hw : w < n + K) :
    evalW x v (tw n w) = wv n x D w := by
  unfold tw; split
  · rename_i h; simp [evalW, wv_inp D h]
  · have e := hv (w - n) (by omega)
    rw [show n + (w - n) = w by omega] at e
    simpa [evalW] using e

/-- The bridge: a scoped gate list is a circuit of the model computing its output wire. -/
theorem toCirc_spec {n : Nat} {D : List Gt} {out : Nat} (hs : Scoped n D) (ho : out < n + D.length) :
    (toCirc n D out).Computes (fun x => wv n x D out = true) ∧ (toCirc n D out).ZF ∧
    (toCirc n D out).InLt n ∧ (toCirc n D out).size = D.length := by
  have wf : (toCirc n D out).WF := by
    refine ⟨List.nodup_range, id, ?_, ?_⟩
    · intro j hj m hm
      have hj' : j < D.length := List.mem_range.mp hj
      have b := gateAt_scoped hs hj'
      rcases hm with h | h
      · have := tw_gate h; exact ⟨List.mem_range.mpr (by omega), by simp; omega⟩
      · have := tw_gate h; exact ⟨List.mem_range.mpr (by omega), by simp; omega⟩
    · intro m hm
      have := tw_gate hm
      exact List.mem_range.mpr (by omega)
  refine ⟨⟨wf, ?_⟩, ⟨?_, tw_ne_zero _ _⟩, ⟨?_, ?_⟩, by simp [toCirc, Circ.size]⟩
  · intro x
    refine ⟨exists_sat _ wf x, ?_⟩
    intro v hv
    have key : ∀ j, j < D.length → v j = wv n x D (n + j) := by
      intro j
      induction j using Nat.strongRecOn with
      | _ j ih =>
        intro hj
        have b := gateAt_scoped hs hj
        have e := hv j (List.mem_range.mpr hj)
        have ih' : ∀ i, i < j → v i = wv n x D (n + i) := fun i hi => ih i hi (by omega)
        rw [e, wv_gate hs hj]
        show evalG x v ⟨_, _, _⟩ = _
        rw [evalG_bop, evalW_tw ih' b.1, evalW_tw ih' b.2]
    show evalW x v (tw n out) = true ↔ _
    rw [evalW_tw key ho]
  · intro j hj
    exact ⟨tw_ne_zero _ _, tw_ne_zero _ _⟩
  · intro j hj m hm
    have hj' : j < D.length := List.mem_range.mp hj
    have b := gateAt_scoped hs hj'
    rcases hm with h | h
    · exact (tw_inp h).2 ▸ (tw_inp h).1
    · exact (tw_inp h).2 ▸ (tw_inp h).1
  · intro m hm
    exact (tw_inp hm).2 ▸ (tw_inp hm).1

/-! ### extension of a gate list by `k` gates -/
structure Ext (n : Nat) (D D' : List Gt) (k : Nat) : Prop where
  len : D'.length = D.length + k
  sc : Scoped n D → Scoped n D'
  keep : ∀ x w, w < n + D.length → wv n x D' w = wv n x D w

theorem Ext.refl (n : Nat) (D : List Gt) : Ext n D D 0 := ⟨rfl, id, fun _ _ _ => rfl⟩

theorem Ext.trans {n : Nat} {D D1 D2 : List Gt} {k1 k2 : Nat} (h1 : Ext n D D1 k1) (h2 : Ext n D1 D2 k2) :
    Ext n D D2 (k1 + k2) :=
  ⟨by rw [h2.len, h1.len]; omega, fun h => h2.sc (h1.sc h), fun x w hw => by
    rw [h2.keep x w (by rw [h1.len]; omega), h1.keep x w hw]⟩

theorem Ext.cast {n : Nat} {D D' : List Gt} {k k' : Nat} (h : Ext n D D' k) (e : k = k') : Ext n D D' k' := e ▸ h

theorem Ext.lt {n : Nat} {D D' : List Gt} {k w : Nat} (h : Ext n D D' k) (hw : w < n + D.length) :
    w < n + D'.length := by rw [h.len]; omega

theorem ext_emit {n : Nat} {D : List Gt} (op : Op) {u v : Nat} (hu : u < n + D.length) (hv : v < n + D.length) :
    Ext n D (⟨op, u, v⟩ :: D) 1 :=
  ⟨rfl, fun h => ⟨hu, hv, h⟩, fun _ _ hw => wv_cons_lt hw⟩

theorem any_congr' {α : Type} {p q : α → Bool} : ∀ {l : List α}, (∀ a ∈ l, p a = q a) → l.any p = l.any q
  | [], _ => rfl
  | a :: l, h => by
    rw [List.any_cons, List.any_cons, h a List.mem_cons_self,
      any_congr' (fun b hb => h b (List.mem_cons_of_mem _ hb))]

theorem countP_congr' {α : Type} {p q : α → Bool} : ∀ {l : List α}, (∀ a ∈ l, p a = q a) → l.countP p = l.countP q
  | [], _ => rfl
  | a :: l, h => by
    rw [List.countP_cons, List.countP_cons, h a List.mem_cons_self,
      countP_congr' (fun b hb => h b (List.mem_cons_of_mem _ hb))]

theorem Ext.any {n : Nat} {D D' : List Gt} {k : Nat} (h : Ext n D D' k) (x : Nat → Bool) {X : List Nat}
    (hX : ∀ b ∈ X, b < n + D.length) : X.any (wv n x D') = X.any (wv n x D) :=
  any_congr' (fun b hb => h.keep x b (hX b hb))

theorem Ext.countP {n : Nat} {D D' : List Gt} {k : Nat} (h : Ext n D D' k) (x : Nat → Bool) {X : List Nat}
    (hX : ∀ b ∈ X, b < n + D.length) : X.countP (wv n x D') = X.countP (wv n x D) :=
  countP_congr' (fun b hb => h.keep x b (hX b hb))

theorem Ext.map {n : Nat} {D D' : List Gt} {k : Nat} (h : Ext n D D' k) (x : Nat → Bool) {X : List Nat}
    (hX : ∀ b ∈ X, b < n + D.length) : X.map (wv n x D') = X.map (wv n x D) :=
  List.map_congr_left (fun b hb => h.keep x b (hX b hb))

/-! ### J: OR of a nonempty list of wires, `length - 1` gates -/
def joinFrom (n : Nat) : Nat → List Nat → List Gt → Nat × List Gt
  | acc, [], D => (acc, D)
  | acc, b :: R, D => joinFrom n (n + D.length) R (⟨.or, acc, b⟩ :: D)

def join (n : Nat) : List Nat → List Gt → Nat × List Gt
  | [], D => (0, D)
  | a :: R, D => joinFrom n a R D

theorem joinFrom_spec (n : Nat) : ∀ (R : List Nat) (acc : Nat) (D : List Gt), acc < n + D.length →
    (∀ b ∈ R, b < n + D.length) →
    Ext n D (joinFrom n acc R D).2 R.length ∧ (joinFrom n acc R D).1 < n + (joinFrom n acc R D).2.length ∧
    ∀ x, wv n x (joinFrom n acc R D).2 (joinFrom n acc R D).1 = (wv n x D acc || R.any (wv n x D))
  | [], acc, D, ha, _ => ⟨Ext.refl n D, ha, fun x => by simp [joinFrom]⟩
  | b :: R, acc, D, ha, hR => by
    have hb := hR b List.mem_cons_self
    have E1 : Ext n D (⟨.or, acc, b⟩ :: D) 1 := ext_emit .or ha hb
    have hR' : ∀ c ∈ R, c < n + D.length := fun c hc => hR c (List.mem_cons_of_mem _ hc)
    obtain ⟨e, lt, val⟩ := joinFrom_spec n R (n + D.length) (⟨.or, acc, b⟩ :: D) (by simp)
      (fun c hc => E1.lt (hR' c hc))
    refine ⟨(E1.trans e).cast (by simp; omega), lt, fun x => ?_⟩
    show wv n x (joinFrom n (n + D.length) R (⟨.or, acc, b⟩ :: D)).2 (joinFrom n (n + D.length) R (⟨.or, acc, b⟩ :: D)).1 = _
    rw [val x, wv_emit, E1.any x hR', List.any_cons]
    simp [bop, Bool.or_assoc]

theorem join_spec (n : Nat) {X : List Nat} {D : List Gt} (hne : X ≠ []) (hX : ∀ b ∈ X, b < n + D.length) :
    Ext n D (join n X D).2 (X.length - 1) ∧ (join n X D).1 < n + (join n X D).2.length ∧
    ∀ x, wv n x (join n X D).2 (join n X D).1 = X.any (wv n x D) := by
  cases X with
  | nil => exact absurd rfl hne
  | cons a R =>
    obtain ⟨e, lt, val⟩ := joinFrom_spec n R a D (hX a List.mem_cons_self)
      (fun c hc => hX c (List.mem_cons_of_mem _ hc))
    exact ⟨e.cast (by simp), lt, fun x => by rw [List.any_cons]; exact val x⟩

/-! ### a sequence of J's -/
def mapJ (n : Nat) : List (List Nat) → List Gt → List Nat × List Gt
  | [], D => ([], D)
  | L :: Ls, D => ((join n L D).1 :: (mapJ n Ls (join n L D).2).1, (mapJ n Ls (join n L D).2).2)

def jcost (Ls : List (List Nat)) : Nat := (Ls.map (fun L => L.length - 1)).sum

theorem mapJ_spec (n : Nat) : ∀ (Ls : List (List Nat)) (D : List Gt),
    (∀ L ∈ Ls, L ≠ [] ∧ ∀ b ∈ L, b < n + D.length) →
    Ext n D (mapJ n Ls D).2 (jcost Ls) ∧ (∀ r ∈ (mapJ n Ls D).1, r < n + (mapJ n Ls D).2.length) ∧
    (mapJ n Ls D).1.length = Ls.length ∧
    ∀ x, (mapJ n Ls D).1.map (wv n x (mapJ n Ls D).2) = Ls.map (fun L => L.any (wv n x D))
  | [], D, _ => ⟨Ext.refl n D, by simp [mapJ], rfl, fun x => rfl⟩
  | L :: Ls, D, h => by
    obtain ⟨hne, hL⟩ := h L List.mem_cons_self
    obtain ⟨e1, lt1, v1⟩ := join_spec n hne hL
    have h' : ∀ M ∈ Ls, M ≠ [] ∧ ∀ b ∈ M, b < n + (join n L D).2.length := fun M hM =>
      ⟨(h M (List.mem_cons_of_mem _ hM)).1, fun b hb => e1.lt ((h M (List.mem_cons_of_mem _ hM)).2 b hb)⟩
    obtain ⟨e2, lt2, len2, v2⟩ := mapJ_spec n Ls (join n L D).2 h'
    refine ⟨(e1.trans e2).cast (by simp [jcost]), ?_, by simp [mapJ, len2], fun x => ?_⟩
    · intro r hr
      simp only [mapJ, List.mem_cons] at hr
      rcases hr with rfl | hr
      · exact e2.lt lt1
      · exact lt2 r hr
    · simp only [mapJ, List.map_cons]
      rw [e2.keep x _ lt1, v1 x, v2 x]
      congr 1
      exact List.map_congr_left (fun M hM => e1.any x (h M (List.mem_cons_of_mem _ hM)).2)

end T2Build
