import Bound.T2Build3
/-! Part 4: the threshold-3 prefix counter on the part ORs (cost 5r - 13), and the per-part stages. -/
namespace T2Build
open Thr2 Thr2Bound

/-- if `src` is present: h = AND(src, b); acc = h or OR(acc, h) -/
def stepAO (n : Nat) (src acc : Option Nat) (b : Nat) (D : List Gt) : Option Nat × List Gt :=
  match src with
  | none => (acc, D)
  | some d => (some (orOpt n acc (emit n .and d b D).1 (emit n .and d b D).2).1,
      (orOpt n acc (emit n .and d b D).1 (emit n .and d b D).2).2)

theorem stepAO_spec (n : Nat) {src acc : Option Nat} {b : Nat} {D : List Gt}
    (hs : ∀ w, src = some w → w < n + D.length) (ha : ∀ w, acc = some w → w < n + D.length)
    (hb : b < n + D.length) :
    Ext n D (stepAO n src acc b D).2 (if src.isSome then 1 + acc.isSome.toNat else 0) ∧
    (∀ w, (stepAO n src acc b D).1 = some w → w < n + (stepAO n src acc b D).2.length) ∧
    ((stepAO n src acc b D).1.isSome = (acc.isSome || src.isSome)) ∧
    ∀ x, optVal n x (stepAO n src acc b D).2 (stepAO n src acc b D).1
      = (optVal n x D acc || (optVal n x D src && wv n x D b)) := by
  cases src with
  | none => exact ⟨Ext.refl n D, ha, by simp [stepAO], fun x => by simp [stepAO, optVal]⟩
  | some d =>
    obtain ⟨e1, l1, v1⟩ := emit_spec n .and (hs d rfl) hb
    obtain ⟨e2, l2, v2⟩ := orOpt_spec n (w := acc) (fun w hw => e1.lt (ha w hw)) l1
    refine ⟨(e1.trans e2).cast (by simp), ?_, by simp [stepAO], fun x => ?_⟩
    · intro w hw; cases hw; exact l2
    · show wv n x (orOpt n acc (emit n .and d b D).1 (emit n .and d b D).2).2 _ = _
      rw [v2 x, e1.optVal x ha, v1 x]; rfl

def t3Loop (n : Nat) : Nat → Option Nat → Option Nat → List Nat → List Gt → Option Nat × List Gt
  | _, _, three, [], D => (three, D)
  | one, two, three, b :: R, D =>
    t3Loop n
      (condOr n (decide (2 ≤ R.length)) one b
        (stepAO n (if R.isEmpty then none else some one) two b (stepAO n two three b D).2).2).1
      (stepAO n (if R.isEmpty then none else some one) two b (stepAO n two three b D).2).1
      (stepAO n two three b D).1
      R
      (condOr n (decide (2 ≤ R.length)) one b
        (stepAO n (if R.isEmpty then none else some one) two b (stepAO n two three b D).2).2).2

def tcost : Bool → Bool → Nat → Nat
  | _, _, 0 => 0
  | t2, t3, L + 1 => (if t2 then 1 + t3.toNat else 0) + (if L = 0 then 0 else 1 + t2.toNat)
      + (decide (2 ≤ L)).toNat + tcost (t2 || decide (L ≠ 0)) (t3 || t2) L

theorem t3Loop_spec (n : Nat) : ∀ (R : List Nat) (one : Nat) (two three : Option Nat) (D : List Gt)
    (c : (Nat → Bool) → Nat), one < n + D.length → (∀ w, two = some w → w < n + D.length) →
    (∀ w, three = some w → w < n + D.length) → (∀ b ∈ R, b < n + D.length) →
    (2 ≤ R.length → ∀ x, wv n x D one = decide (1 ≤ c x)) →
    (1 ≤ R.length → ∀ x, optVal n x D two = decide (2 ≤ c x)) →
    (∀ x, optVal n x D three = decide (3 ≤ c x)) →
    Ext n D (t3Loop n one two three R D).2 (tcost two.isSome three.isSome R.length) ∧
    (∀ w, (t3Loop n one two three R D).1 = some w → w < n + (t3Loop n one two three R D).2.length) ∧
    ((three.isSome = true ∨ (two.isSome = true ∧ R ≠ []) ∨ 2 ≤ R.length) →
      (t3Loop n one two three R D).1.isSome = true) ∧
    ∀ x, optVal n x (t3Loop n one two three R D).2 (t3Loop n one two three R D).1
      = decide (3 ≤ c x + R.countP (wv n x D))
  | [], one, two, three, D, c, _, _, h3, _, _, _, v3 =>
    ⟨Ext.refl n D, h3, fun h => by
      rcases h with h | h | h
      · exact h
      · exact absurd rfl h.2
      · simp at h, fun x => v3 x⟩
  | b :: R, one, two, three, D, c, h1, h2, h3, hR, hv1, hv2, hv3 => by
    have hb := hR b List.mem_cons_self
    have hR' : ∀ a ∈ R, a < n + D.length := fun a ha => hR a (List.mem_cons_of_mem _ ha)
    obtain ⟨e1, l1, i1, v1⟩ := stepAO_spec n (src := two) (acc := three) (b := b) (D := D) h2 h3 hb
    have hsrc : ∀ d, (if R.isEmpty then none else some one) = some d →
        d < n + (stepAO n two three b D).2.length := by
      intro d hd
      split at hd
      · cases hd
      · cases hd; exact e1.lt h1
    obtain ⟨e2, l2, i2, v2⟩ := stepAO_spec n (src := if R.isEmpty then none else some one) (acc := two) (b := b)
      (D := (stepAO n two three b D).2) hsrc (fun w hw => e1.lt (h2 w hw)) (e1.lt hb)
    have e12 := e1.trans e2
    obtain ⟨e3, l3, v3⟩ := condOr_spec n (decide (2 ≤ R.length)) (z := one) (b := b)
      (D := (stepAO n (if R.isEmpty then none else some one) two b (stepAO n two three b D).2).2)
      (e12.lt h1) (e12.lt hb)
    have e123 := e12.trans e3
    have ih := t3Loop_spec n R _ _ _ _ (fun x => c x + (if wv n x D b then 1 else 0)) l3
      (fun w hw => e3.lt (l2 w hw)) (fun w hw => e3.lt (e2.lt (l1 w hw))) (fun a ha => e123.lt (hR' a ha))
      (by
        intro hl x
        rw [v3 (by simpa using hl) x, e12.keep x one h1, e12.keep x b hb, hv1 (by simp; omega) x]
        exact lemA _ _)
      (by
        intro hl x
        have hs : (if R.isEmpty then none else some one) = some one := by
          cases R with
          | nil => simp at hl
          | cons _ _ => rfl
        rw [e3.optVal x l2, v2 x, e1.optVal x h2, hv2 (by simp) x, hs]
        show (_ || (wv n x _ one && _)) = _
        rw [e1.keep x one h1, e1.keep x b hb, hv1 (by simp; omega) x]
        exact lemB _ _)
      (by
        intro x
        rw [(e2.trans e3).optVal x l1, v1 x, hv2 (by simp) x, hv3 x]
        exact lemC _ _)
    obtain ⟨e4, l4, s4, v4⟩ := ih
    refine ⟨(e123.trans e4).cast ?_, l4, ?_, ?_⟩
    · rw [i1, i2]
      cases two <;> cases three <;> cases R <;> simp [tcost] <;> omega
    · intro h
      apply s4
      rw [i1, i2]
      cases two <;> cases three <;> cases R <;> simp_all
    · intro x
      have e := v4 x
      rw [e123.countP x hR'] at e
      rw [List.countP_cons]
      rw [show c x + (R.countP (wv n x D) + if wv n x D b = true then 1 else 0)
        = c x + (if wv n x D b = true then 1 else 0) + R.countP (wv n x D) by omega]
      exact e

theorem tcost_tt : ∀ L, tcost true true L = if L ≤ 1 then 2 * L else 5 * L - 4
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | L + 3 => by
    have ih := tcost_tt (L + 2)
    simp only [tcost] at ih ⊢
    simp at ih ⊢
    omega

theorem tcost_init : ∀ L, 2 ≤ L → tcost false false L = 5 * (L + 1) - 13
  | 0, h => by omega
  | 1, h => by omega
  | 2, _ => rfl
  | 3, _ => rfl
  | L + 4, _ => by
    have e := tcost_tt (L + 2)
    simp only [tcost] at e ⊢
    simp at e ⊢
    omega

/-- T3 on the list Z of part ORs: `none` for fewer than three parts. -/
def t3 (n : Nat) (Z : List Nat) (D : List Gt) : Option Nat × List Gt :=
  match Z with
  | [] => (none, D)
  | a :: R => if 2 ≤ R.length then t3Loop n a none none R D else (none, D)

theorem t3_spec (n : Nat) (Z : List Nat) (D : List Gt) (hZ : ∀ z ∈ Z, z < n + D.length) :
    Ext n D (t3 n Z D).2 (5 * Z.length - 13) ∧
    (∀ w, (t3 n Z D).1 = some w → w < n + (t3 n Z D).2.length) ∧
    ((t3 n Z D).1.isSome = decide (3 ≤ Z.length)) ∧
    ∀ x, optVal n x (t3 n Z D).2 (t3 n Z D).1 = decide (3 ≤ Z.countP (wv n x D)) := by
  cases Z with
  | nil => exact ⟨Ext.refl n D, fun w h => (by cases h), (by simp [t3]), fun x => (by simp [t3, optVal])⟩
  | cons a R =>
    by_cases h : 2 ≤ R.length
    · obtain ⟨e, l, s, v⟩ := t3Loop_spec n R a none none D (fun x => if wv n x D a then 1 else 0)
        (hZ a List.mem_cons_self) (fun w hw => (by cases hw)) (fun w hw => (by cases hw))
        (fun b hb => hZ b (List.mem_cons_of_mem _ hb))
        (fun _ x => by cases h : wv n x D a <;> simp)
        (fun _ x => by cases h : wv n x D a <;> simp [optVal])
        (fun x => by cases h : wv n x D a <;> simp [optVal])
      have ht : t3 n (a :: R) D = t3Loop n a none none R D := by simp [t3, h]
      rw [ht]
      refine ⟨e.cast ?_, l, ?_, fun x => ?_⟩
      · show tcost false false R.length = _
        rw [tcost_init _ h]; simp
      · rw [s (Or.inr (Or.inr h))]; simp; omega
      · rw [v x, List.countP_cons]
        congr 2; omega
    · have ht : t3 n (a :: R) D = (none, D) := by simp [t3, h]
      rw [ht]
      refine ⟨(Ext.refl n D).cast (by simp; omega), fun w hw => (by cases hw), (by simp; omega), fun x => ?_⟩
      have := List.countP_le_length (p := wv n x D) (l := a :: R)
      simp only [List.length_cons] at this
      simp [optVal]; omega

/-! ### S on every live part -/
def mapS (n : Nat) : List (List Nat) → List Gt → (List Nat × List Nat) × List Gt
  | [], D => (([], []), D)
  | Y :: Ys, D =>
    (((S n Y.length true Y D).1.1.toList ++ (mapS n Ys (S n Y.length true Y D).2).1.1,
      (S n Y.length true Y D).1.2.toList ++ (mapS n Ys (S n Y.length true Y D).2).1.2),
      (mapS n Ys (S n Y.length true Y D).2).2)

theorem mapS_spec (n : Nat) : ∀ (Ys : List (List Nat)) (D : List Gt),
    (∀ Y ∈ Ys, Y ≠ [] ∧ ∀ b ∈ Y, b < n + D.length) →
    Ext n D (mapS n Ys D).2 ((Ys.map (fun Y => scost Y.length Y.length true)).sum) ∧
    (∀ z ∈ (mapS n Ys D).1.1, z < n + (mapS n Ys D).2.length) ∧
    (∀ w ∈ (mapS n Ys D).1.2, w < n + (mapS n Ys D).2.length) ∧
    (mapS n Ys D).1.1.length = Ys.length ∧
    (mapS n Ys D).1.2.length = Ys.countP (fun Y => decide (2 ≤ Y.length)) ∧
    ∀ x, (mapS n Ys D).1.1.map (wv n x (mapS n Ys D).2) = Ys.map (fun Y => decide (1 ≤ Y.countP (wv n x D))) ∧
      (mapS n Ys D).1.2.any (wv n x (mapS n Ys D).2) = Ys.any (fun Y => decide (2 ≤ Y.countP (wv n x D)))
  | [], D, _ => ⟨Ext.refl n D, by simp [mapS], by simp [mapS], rfl, rfl, fun x => ⟨rfl, rfl⟩⟩
  | Y :: Ys, D, h => by
    obtain ⟨hne, hY⟩ := h Y List.mem_cons_self
    obtain ⟨e1, lw, sw, vw, vz⟩ := S_spec n Y.length true Y D hne hY
    obtain ⟨z, hz, lz, vz⟩ := vz rfl
    have h' : ∀ M ∈ Ys, M ≠ [] ∧ ∀ b ∈ M, b < n + (S n Y.length true Y D).2.length := fun M hM =>
      ⟨(h M (List.mem_cons_of_mem _ hM)).1, fun b hb => e1.lt ((h M (List.mem_cons_of_mem _ hM)).2 b hb)⟩
    obtain ⟨e2, lz2, lw2, nz2, nw2, v2⟩ := mapS_spec n Ys (S n Y.length true Y D).2 h'
    have cz : ∀ x, Ys.map (fun Y' => decide (1 ≤ Y'.countP (wv n x (S n Y.length true Y D).2)))
        = Ys.map (fun Y' => decide (1 ≤ Y'.countP (wv n x D))) := fun x =>
      List.map_congr_left (fun M hM => by rw [e1.countP x (h M (List.mem_cons_of_mem _ hM)).2])
    have cw : ∀ x, Ys.any (fun Y' => decide (2 ≤ Y'.countP (wv n x (S n Y.length true Y D).2)))
        = Ys.any (fun Y' => decide (2 ≤ Y'.countP (wv n x D))) := fun x =>
      any_congr' (fun M hM => by rw [e1.countP x (h M (List.mem_cons_of_mem _ hM)).2])
    simp only [mapS, hz, Option.toList_some]
    refine ⟨(e1.trans e2).cast (by simp), ?_, ?_, by simp [nz2], ?_, fun x => ⟨?_, ?_⟩⟩
    · intro z' hz'
      rcases List.mem_append.mp hz' with h1 | h1
      · simp at h1; subst h1; exact e2.lt lz
      · exact lz2 z' h1
    · intro w hw
      rcases List.mem_append.mp hw with h1 | h1
      · exact e2.lt (lw w (by simpa using h1))
      · exact lw2 w h1
    · rw [List.length_append, nw2, List.countP_cons, ← sw]
      cases (S n Y.length true Y D).1.2 <;> simp <;> omega
    · rw [List.map_append, (v2 x).1, cz x]
      simp only [List.map_cons, List.map_nil, List.singleton_append]
      rw [e2.keep x z lz, vz x]
    · rw [List.any_append, (v2 x).2, cw x, List.any_cons, ← vw x]
      congr 1
      cases hw : (S n Y.length true Y D).1.2 with
      | none => simp [optVal]
      | some w =>
        simp only [Option.toList_some, List.any_cons, List.any_nil, Bool.or_false, optVal]
        exact e2.keep x w (lw w hw)

/-! ### the vertex ORs of every live part -/
def mapJJ (n : Nat) : List (List (List Nat)) → List Gt → List (List Nat) × List Gt
  | [], D => ([], D)
  | Ls :: Lss, D => ((mapJ n Ls D).1 :: (mapJJ n Lss (mapJ n Ls D).2).1, (mapJJ n Lss (mapJ n Ls D).2).2)

theorem mapJJ_spec (n : Nat) : ∀ (Lss : List (List (List Nat))) (D : List Gt),
    (∀ Ls ∈ Lss, ∀ L ∈ Ls, L ≠ [] ∧ ∀ b ∈ L, b < n + D.length) →
    Ext n D (mapJJ n Lss D).2 ((Lss.map jcost).sum) ∧
    (∀ Y ∈ (mapJJ n Lss D).1, ∀ b ∈ Y, b < n + (mapJJ n Lss D).2.length) ∧
    (mapJJ n Lss D).1.map List.length = Lss.map List.length ∧
    ∀ x, (mapJJ n Lss D).1.map (fun Y => Y.countP (wv n x (mapJJ n Lss D).2))
      = Lss.map (fun Ls => Ls.countP (fun L => L.any (wv n x D)))
  | [], D, _ => ⟨Ext.refl n D, by simp [mapJJ], rfl, fun x => rfl⟩
  | Ls :: Lss, D, h => by
    obtain ⟨e1, lt1, len1, v1⟩ := mapJ_spec n Ls D (h Ls List.mem_cons_self)
    have h' : ∀ Ms ∈ Lss, ∀ L ∈ Ms, L ≠ [] ∧ ∀ b ∈ L, b < n + (mapJ n Ls D).2.length := fun Ms hMs L hL =>
      ⟨(h Ms (List.mem_cons_of_mem _ hMs) L hL).1, fun b hb => e1.lt ((h Ms (List.mem_cons_of_mem _ hMs) L hL).2 b hb)⟩
    obtain ⟨e2, lt2, len2, v2⟩ := mapJJ_spec n Lss (mapJ n Ls D).2 h'
    simp only [mapJJ]
    refine ⟨(e1.trans e2).cast (by simp), ?_, by simp [len1, len2], fun x => ?_⟩
    · intro Y hY b hb
      rcases List.mem_cons.mp hY with rfl | hY
      · exact e2.lt (lt1 b hb)
      · exact lt2 Y hY b hb
    · simp only [List.map_cons]
      rw [v2 x, e2.countP x lt1, countP_of_map_eq (v1 x)]
      congr 1
      exact List.map_congr_left (fun Ms hMs => countP_congr' (fun L hL =>
        e1.any x (h Ms (List.mem_cons_of_mem _ hMs) L hL).2))

end T2Build
