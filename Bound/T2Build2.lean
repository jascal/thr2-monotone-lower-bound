import Bound.T2Build1
/-! Part 2: counting lemmas, the base threshold-2 loop (S for 2 ≤ m ≤ 8), cost 3m - 5 + [f]. -/
namespace T2Build
open Thr2 Thr2Bound

/-! ### counting on `List.range` versus `orAll` / `thr2P` -/
theorem cnt1 (g : Nat → Bool) : ∀ N, 1 ≤ (List.range N).countP g ↔ orAll N g
  | 0 => by simp [orAll]
  | N + 1 => by
    rw [List.range_succ, List.countP_append, orAll_succ, ← cnt1 g N]
    cases h : g N <;> simp [h]

theorem cnt2 (g : Nat → Bool) : ∀ N, 2 ≤ (List.range N).countP g ↔ thr2P N g
  | 0 => by simp [thr2P]
  | N + 1 => by
    rw [List.range_succ, List.countP_append, thr2P_succ, ← cnt2 g N, ← cnt1 g N]
    have e : List.countP g [N] = if g N then 1 else 0 := by simp [List.countP_cons]
    rw [e]
    cases h : g N
    · simp
    · simp only [ite_true, true_and]; omega

theorem countP_getD (f : Nat → Bool) : ∀ X : List Nat,
    X.countP f = (List.range X.length).countP (fun t => f (X.getD t 0))
  | [] => rfl
  | a :: X => by
    rw [List.length_cons, List.range_succ_eq_map, List.countP_cons, List.countP_cons, List.countP_map,
      countP_getD f X]
    simp [Function.comp_def]

theorem getD_mem : ∀ (X : List Nat) (t : Nat), t < X.length → X.getD t 0 ∈ X
  | [], _, h => by simp at h
  | a :: X, 0, _ => by simp
  | a :: X, t + 1, h => by
    simp only [List.getD_cons_succ]
    exact List.mem_cons_of_mem _ (getD_mem X t (by simpa using h))

theorem countP_of_map_eq {α β : Type} {f : α → Bool} {g : β → Bool} {l : List α} {l' : List β}
    (h : l.map f = l'.map g) : l.countP f = l'.countP g := by
  have e := congrArg (List.countP id) h
  rw [List.countP_map, List.countP_map] at e
  exact e

def optVal (n : Nat) (x : Nat → Bool) (D : List Gt) : Option Nat → Bool
  | none => false
  | some w => wv n x D w

theorem Ext.optVal {n : Nat} {D D' : List Gt} {k : Nat} (h : Ext n D D' k) (x : Nat → Bool) {w : Option Nat}
    (hw : ∀ w0, w = some w0 → w0 < n + D.length) : optVal n x D' w = T2Build.optVal n x D w := by
  cases w with
  | none => rfl
  | some w0 => exact h.keep x w0 (hw w0 rfl)

/-! ### elementary emit steps -/
def emit (n : Nat) (op : Op) (u v : Nat) (D : List Gt) : Nat × List Gt := (n + D.length, ⟨op, u, v⟩ :: D)

theorem emit_spec (n : Nat) (op : Op) {u v : Nat} {D : List Gt} (hu : u < n + D.length) (hv : v < n + D.length) :
    Ext n D (emit n op u v D).2 1 ∧ (emit n op u v D).1 < n + (emit n op u v D).2.length ∧
    ∀ x, wv n x (emit n op u v D).2 (emit n op u v D).1 = bop op (wv n x D u) (wv n x D v) :=
  ⟨ext_emit op hu hv, by simp [emit], fun x => wv_emit n x op u v D⟩

def condOr (n : Nat) (c : Bool) (z b : Nat) (D : List Gt) : Nat × List Gt :=
  if c then emit n .or z b D else (z, D)

theorem condOr_spec (n : Nat) (c : Bool) {z b : Nat} {D : List Gt} (hz : z < n + D.length) (hb : b < n + D.length) :
    Ext n D (condOr n c z b D).2 c.toNat ∧ (condOr n c z b D).1 < n + (condOr n c z b D).2.length ∧
    (c = true → ∀ x, wv n x (condOr n c z b D).2 (condOr n c z b D).1 = (wv n x D z || wv n x D b)) := by
  cases c
  · exact ⟨Ext.refl n D, hz, fun h => by cases h⟩
  · obtain ⟨e, l, v⟩ := emit_spec n .or hz hb
    exact ⟨e, l, fun _ => v⟩

def orOpt (n : Nat) (w : Option Nat) (h : Nat) (D : List Gt) : Nat × List Gt :=
  match w with
  | none => (h, D)
  | some w0 => emit n .or w0 h D

theorem orOpt_spec (n : Nat) {w : Option Nat} {h : Nat} {D : List Gt}
    (hw : ∀ w0, w = some w0 → w0 < n + D.length) (hh : h < n + D.length) :
    Ext n D (orOpt n w h D).2 w.isSome.toNat ∧ (orOpt n w h D).1 < n + (orOpt n w h D).2.length ∧
    ∀ x, wv n x (orOpt n w h D).2 (orOpt n w h D).1 = (optVal n x D w || wv n x D h) := by
  cases w with
  | none => exact ⟨Ext.refl n D, hh, fun x => by simp [orOpt, optVal]⟩
  | some w0 =>
    obtain ⟨e, l, v⟩ := emit_spec n .or (hw w0 rfl) hh
    exact ⟨e, l, v⟩

theorem lemA (c : Nat) (v : Bool) : (decide (1 ≤ c) || v) = decide (1 ≤ c + (if v then 1 else 0)) := by
  cases v <;> simp

theorem lemB (c : Nat) (v : Bool) :
    (decide (2 ≤ c) || (decide (1 ≤ c) && v)) = decide (2 ≤ c + (if v then 1 else 0)) := by
  cases v
  · simp
  · rw [Bool.eq_iff_iff]; simp; omega

theorem lemC (c : Nat) (v : Bool) :
    (decide (3 ≤ c) || (decide (2 ≤ c) && v)) = decide (3 ≤ c + (if v then 1 else 0)) := by
  cases v
  · simp
  · rw [Bool.eq_iff_iff]; simp; omega

/-! ### the base loop: prefix OR `z`, one AND per new input, OR of the ANDs `w` -/
def baseLoop (n : Nat) (f : Bool) : Nat → Option Nat → List Nat → List Gt → (Nat × Option Nat) × List Gt
  | z, w, [], D => ((z, w), D)
  | z, w, b :: R, D =>
    baseLoop n f (condOr n (f || !R.isEmpty) z b D).1
      (some (orOpt n w (emit n .and z b (condOr n (f || !R.isEmpty) z b D).2).1
        (emit n .and z b (condOr n (f || !R.isEmpty) z b D).2).2).1) R
      (orOpt n w (emit n .and z b (condOr n (f || !R.isEmpty) z b D).2).1
        (emit n .and z b (condOr n (f || !R.isEmpty) z b D).2).2).2

def bcost (f ws : Bool) (L : Nat) : Nat := if L = 0 then 0 else 3 * L - 2 + f.toNat + ws.toNat

theorem baseLoop_spec (n : Nat) (f : Bool) : ∀ (R : List Nat) (z : Nat) (w : Option Nat) (D : List Gt)
    (c : (Nat → Bool) → Nat), z < n + D.length → (∀ w0, w = some w0 → w0 < n + D.length) →
    (∀ b ∈ R, b < n + D.length) →
    ((f = true ∨ R ≠ []) → ∀ x, wv n x D z = decide (1 ≤ c x)) →
    (∀ x, optVal n x D w = decide (2 ≤ c x)) →
    Ext n D (baseLoop n f z w R D).2 (bcost f w.isSome R.length) ∧
    (baseLoop n f z w R D).1.1 < n + (baseLoop n f z w R D).2.length ∧
    (∀ w1, (baseLoop n f z w R D).1.2 = some w1 → w1 < n + (baseLoop n f z w R D).2.length) ∧
    ((baseLoop n f z w R D).1.2.isSome = (w.isSome || !R.isEmpty)) ∧
    (∀ x, optVal n x (baseLoop n f z w R D).2 (baseLoop n f z w R D).1.2
      = decide (2 ≤ c x + R.countP (wv n x D))) ∧
    (f = true → ∀ x, wv n x (baseLoop n f z w R D).2 (baseLoop n f z w R D).1.1
      = decide (1 ≤ c x + R.countP (wv n x D)))
  | [], z, w, D, c, hz, hw, _, hzv, hwv =>
    ⟨Ext.refl n D, hz, hw, by simp [baseLoop], fun x => hwv x,
      fun hf x => hzv (Or.inl hf) x⟩
  | b :: R, z, w, D, c, hz, hw, hR, hzv, hwv => by
    have hb := hR b List.mem_cons_self
    have hR' : ∀ a ∈ R, a < n + D.length := fun a ha => hR a (List.mem_cons_of_mem _ ha)
    obtain ⟨e1, l1, v1⟩ := condOr_spec n (f || !R.isEmpty) hz hb
    obtain ⟨e2, l2, v2⟩ := emit_spec n .and (e1.lt hz) (e1.lt hb)
    obtain ⟨e3, l3, v3⟩ := orOpt_spec n (w := w) (fun w0 h0 => e2.lt (e1.lt (hw w0 h0))) l2
    have e123 := e1.trans (e2.trans e3)
    have ih := baseLoop_spec n f R _ (some _) _ (fun x => c x + (if wv n x D b then 1 else 0))
      (e3.lt (e2.lt l1)) (fun w0 h0 => by cases h0; exact l3) (fun a ha => e123.lt (hR' a ha))
      (by
        intro hc x
        have hc' : (f || !R.isEmpty) = true := by
          rcases hc with h | h
          · simp [h]
          · cases R with
            | nil => exact absurd rfl h
            | cons _ _ => simp
        rw [e3.keep x _ (e2.lt l1), e2.keep x _ l1, v1 hc' x, hzv (Or.inr (by simp)) x]
        exact lemA _ _)
      (by
        intro x
        show wv n x _ _ = _
        rw [v3 x, e2.optVal x (fun w0 h0 => e1.lt (hw w0 h0)), e1.optVal x hw, v2 x, e1.keep x z hz,
          e1.keep x b hb, hwv x, hzv (Or.inr (by simp)) x]
        exact lemB _ _)
    obtain ⟨e4, l4, lw4, s4, vw4, vz4⟩ := ih
    have cnt : ∀ x, c x + (if wv n x D b then 1 else 0) + R.countP (wv n x (orOpt n w (emit n .and z b (condOr n (f || !R.isEmpty) z b D).2).1
        (emit n .and z b (condOr n (f || !R.isEmpty) z b D).2).2).2) = c x + (b :: R).countP (wv n x D) := by
      intro x
      rw [e123.countP x hR', List.countP_cons]; omega
    refine ⟨(e123.trans e4).cast ?_, l4, lw4, ?_, ?_, ?_⟩
    · cases f <;> cases w <;> cases R <;> simp [bcost] <;> omega
    · rw [baseLoop, s4]; simp
    · intro x; rw [← cnt x]; exact vw4 x
    · intro hf x; rw [← cnt x]; exact vz4 hf x

/-- S(X, f) for a list `a :: R` handled by the base loop. -/
def sBase (n : Nat) (f : Bool) (a : Nat) (R : List Nat) (D : List Gt) : (Option Nat × Option Nat) × List Gt :=
  ((if f then some (baseLoop n f a none R D).1.1 else none, (baseLoop n f a none R D).1.2),
    (baseLoop n f a none R D).2)

/-- postcondition of S on wire list `X` from state `D`, with `k` new gates -/
def SPost (n : Nat) (f : Bool) (X : List Nat) (D : List Gt) (r : (Option Nat × Option Nat) × List Gt)
    (k : Nat) : Prop :=
  Ext n D r.2 k ∧ (∀ w, r.1.2 = some w → w < n + r.2.length) ∧ r.1.2.isSome = decide (2 ≤ X.length) ∧
  (∀ x, optVal n x r.2 r.1.2 = decide (2 ≤ X.countP (wv n x D))) ∧
  (f = true → ∃ z, r.1.1 = some z ∧ z < n + r.2.length ∧
    ∀ x, wv n x r.2 z = decide (1 ≤ X.countP (wv n x D)))

theorem sBase_spec (n : Nat) (f : Bool) (a b : Nat) (R : List Nat) (D : List Gt)
    (hX : ∀ c ∈ a :: b :: R, c < n + D.length) :
    SPost n f (a :: b :: R) D (sBase n f a (b :: R) D) (3 * (a :: b :: R).length - 5 + f.toNat) := by
  have ha := hX a List.mem_cons_self
  obtain ⟨e, l, lw, s, vw, vz⟩ := baseLoop_spec n f (b :: R) a none D (fun x => if wv n x D a then 1 else 0)
    ha (fun _ h => by cases h) (fun c hc => hX c (List.mem_cons_of_mem _ hc))
    (fun _ x => by cases h : wv n x D a <;> simp)
    (fun x => by cases h : wv n x D a <;> simp [optVal])
  have cnt : ∀ x, (if wv n x D a then 1 else 0) + (b :: R).countP (wv n x D) = (a :: b :: R).countP (wv n x D) := by
    intro x; rw [List.countP_cons (l := b :: R)]; omega
  refine ⟨e.cast ?_, lw, ?_, ?_, ?_⟩
  · simp [bcost]; omega
  · show (baseLoop n f a none (b :: R) D).1.2.isSome = _
    rw [s]; simp
  · intro x; rw [← cnt x]; exact vw x
  · intro hf
    refine ⟨(baseLoop n f a none (b :: R) D).1.1, by simp [sBase, hf], l, ?_⟩
    intro x; rw [← cnt x]; exact vz hf x

end T2Build
