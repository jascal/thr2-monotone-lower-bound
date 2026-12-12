import Bound.T2Build7
/-! Nested threshold-2 gate lists, part 1: building blocks that take the in-part solver as a parameter.
    Every block has the postcondition `SPost` of `Bound/T2Build2.lean` (threshold-2 wire, and the OR wire when
    `f`), with an exact number of new gates. `rec`/`cst` stand for any solver meeting `SPost` with cost `cst`.
    * `gridG`     : the grid step of `T2Build3` for any numbers of rows and columns
    * `peelStep`  : one wire against a block on the rest (T2(a, R) = T2(R) or (a and OR(R)))
    * `t3O`       : the threshold-3 prefix counter that also delivers the OR of its inputs (2 more gates)
    * `mapR`      : a solver run on each of a list of wire lists
    Core Lean only. -/
namespace T2Build
open Thr2 Thr2Bound

/-- one grid level with `a` rows and `b` columns (any numbers with `b (a-1) < m ≤ b a`): row ORs, column ORs, S on rows (keeping f), S on columns, final OR -/
def gridG (n : Nat) (rec : Bool → List Nat → List Gt → SRes) (a b : Nat) (f : Bool) (X : List Nat) (D : List Gt) : SRes :=
  combine n
    (rec f (mapJ n (groupsOf X (fun t => t / b) (a)) D).1
      (mapJ n (groupsOf X (fun t => t % b) (b))
        (mapJ n (groupsOf X (fun t => t / b) (a)) D).2).2).1.1
    (rec f (mapJ n (groupsOf X (fun t => t / b) (a)) D).1
      (mapJ n (groupsOf X (fun t => t % b) (b))
        (mapJ n (groupsOf X (fun t => t / b) (a)) D).2).2).1.2
    (rec false (mapJ n (groupsOf X (fun t => t % b) (b))
        (mapJ n (groupsOf X (fun t => t / b) (a)) D).2).1
      (rec f (mapJ n (groupsOf X (fun t => t / b) (a)) D).1
        (mapJ n (groupsOf X (fun t => t % b) (b))
          (mapJ n (groupsOf X (fun t => t / b) (a)) D).2).2).2).1.2
    (rec false (mapJ n (groupsOf X (fun t => t % b) (b))
        (mapJ n (groupsOf X (fun t => t / b) (a)) D).2).1
      (rec f (mapJ n (groupsOf X (fun t => t / b) (a)) D).1
        (mapJ n (groupsOf X (fun t => t % b) (b))
          (mapJ n (groupsOf X (fun t => t / b) (a)) D).2).2).2).2

theorem gridG_spec (n : Nat) (rec : Bool → List Nat → List Gt → SRes) (cst : Nat → Bool → Nat)
    (hrec : ∀ f X D, X ≠ [] → (∀ b ∈ X, b < n + D.length) → SPost n f X D (rec f X D) (cst X.length f))
    (a b : Nat) (f : Bool) (X : List Nat) (D : List Gt) (ha2 : 2 ≤ a) (hb2 : 2 ≤ b)
    (hba : X.length ≤ b * a) (hba' : b * (a - 1) < X.length) (hX : ∀ b ∈ X, b < n + D.length) :
    SPost n f X D (gridG n rec a b f X D)
      ((X.length - a) + (X.length - b) + cst (a) f
        + cst (b) false + 1) := by
  have hbm : b ≤ X.length := by
    have := Nat.mul_le_mul_left b (show 1 ≤ a - 1 by omega)
    omega
  have hκ1 : ∀ t, t < X.length → t / b < a :=
    fun t ht => Nat.div_lt_of_lt_mul (by omega)
  have hne1 : ∀ i, i < a → ∃ t, t < X.length ∧ t / b = i := fun i hi => by
    have := Nat.mul_le_mul_left (b) (show i ≤ a - 1 by omega)
    exact ⟨b * i, by omega, Nat.mul_div_cancel_left i (by omega)⟩
  have hκ2 : ∀ t, t < X.length → t % b < b := fun t _ => Nat.mod_lt _ (by omega)
  have hne2 : ∀ j, j < b → ∃ t, t < X.length ∧ t % b = j :=
    fun j hj => ⟨j, by omega, Nat.mod_eq_of_lt hj⟩
  have c1 := jcost_groups X _ _ hκ1 hne1
  have c2 := jcost_groups X _ _ hκ2 hne2
  obtain ⟨e1, lt1, len1, v1⟩ := mapJ_spec n _ D (groups_ok X _ _ hne1 hX)
  obtain ⟨e2, lt2, len2, v2⟩ := mapJ_spec n (groupsOf X (fun t => t % b) (b)) _
    (fun L hL => ⟨(groups_ok X _ _ hne2 hX L hL).1, fun c hc => e1.lt ((groups_ok X _ _ hne2 hX L hL).2 c hc)⟩)
  have gl1 : (groupsOf X (fun t => t / b) (a)).length = a := by simp [groupsOf]
  have gl2 : (groupsOf X (fun t => t % b) (b)).length = b := by simp [groupsOf]
  rw [gl1] at len1
  rw [gl2] at len2
  obtain ⟨e3, lw3, s3, vw3, vz3⟩ := hrec f _ _ (fun h => by rw [h] at len1; simp at len1; omega)
    (fun c hc => e2.lt (lt1 c hc))
  obtain ⟨e4, lw4, s4, vw4, _⟩ := hrec false _ _ (fun h => by rw [h] at len2; simp at len2; omega)
    (fun c hc => e3.lt (lt2 c hc))
  rw [len1] at s3 e3
  rw [len2] at s4 e4
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp (s3.trans (by simpa using ha2))
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (s4.trans (by simpa using hb2))
  have lu := lw3 u hu
  have lv := lw4 v hv
  have e5 := ext_emit .or (e4.lt lu) lv
  have cnt : ∀ x, (decide (2 ≤ (mapJ n (groupsOf X (fun t => t / b) (a)) D).1.countP
        (wv n x (mapJ n (groupsOf X (fun t => t % b) (b))
        (mapJ n (groupsOf X (fun t => t / b) (a)) D).2).2)) ||
      decide (2 ≤ (mapJ n (groupsOf X (fun t => t % b) (b))
        (mapJ n (groupsOf X (fun t => t / b) (a)) D).2).1.countP
        (wv n x (mapJ n (groupsOf X (fun t => t % b) (b))
        (mapJ n (groupsOf X (fun t => t / b) (a)) D).2).2)))
      = decide (2 ≤ X.countP (wv n x D)) := by
    intro x
    have v2' := (v2 x).trans (List.map_congr_left (fun L hL => e1.any x (groups_ok X _ _ hne2 hX L hL).2))
    rw [e2.countP x lt1, groups_count (v1 x), groups_count v2', Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    rw [cnt2, cnt2, countP_getD, cnt2]
    exact grid_thr2 _ _ _ _ _ _ hκ1 hκ2 (fun t t' _ _ h1 h2 => by
      rw [← Nat.div_add_mod t (b), ← Nat.div_add_mod t' (b), h1, h2])
  have cnt1' : ∀ x, decide (1 ≤ (mapJ n (groupsOf X (fun t => t / b) (a)) D).1.countP
        (wv n x (mapJ n (groupsOf X (fun t => t % b) (b))
        (mapJ n (groupsOf X (fun t => t / b) (a)) D).2).2))
      = decide (1 ≤ X.countP (wv n x D)) := by
    intro x
    rw [e2.countP x lt1, groups_count (v1 x), Bool.eq_iff_iff]
    simp only [decide_eq_true_eq]
    rw [cnt1, countP_getD, cnt1]
    exact grid_or _ _ _ _ hκ1
  unfold gridG
  rw [hu, hv]
  refine ⟨(e1.trans (e2.trans (e3.trans (e4.trans e5)))).cast (by omega), ?_, ?_, ?_, ?_⟩
  · intro w hw
    cases hw
    simp [combine]
  · simp [combine]; omega
  · intro x
    show wv n x (_ :: _) (n + _) = _
    rw [wv_emit, e4.keep x u lu, ← cnt x]
    have a3 := vw3 x
    have a4 := vw4 x
    rw [hu] at a3
    rw [hv] at a4
    rw [e3.countP x lt2] at a4
    show (wv n x _ u || wv n x _ v) = _
    exact congr (congrArg _ a3) a4
  · intro hf
    obtain ⟨z, hz, lz, vz⟩ := vz3 hf
    refine ⟨z, hz, e5.lt (e4.lt lz), fun x => ?_⟩
    show wv n x (_ :: _) z = _
    rw [e5.keep x z (e4.lt lz), e4.keep x z lz, vz x, cnt1' x]


/-! ### peel: one wire `a` against a block (with OR) on the rest `R` -/
def peelStep (n : Nat) (rec : List Nat → List Gt → SRes) (f : Bool) (a : Nat) (R : List Nat) (D : List Gt) : SRes :=
  ((if f then some (condOr n f ((rec R D).1.1.getD 0) a
      (orOpt n (rec R D).1.2 (emit n .and ((rec R D).1.1.getD 0) a (rec R D).2).1
        (emit n .and ((rec R D).1.1.getD 0) a (rec R D).2).2).2).1 else none,
    some (orOpt n (rec R D).1.2 (emit n .and ((rec R D).1.1.getD 0) a (rec R D).2).1
        (emit n .and ((rec R D).1.1.getD 0) a (rec R D).2).2).1),
   (condOr n f ((rec R D).1.1.getD 0) a
      (orOpt n (rec R D).1.2 (emit n .and ((rec R D).1.1.getD 0) a (rec R D).2).1
        (emit n .and ((rec R D).1.1.getD 0) a (rec R D).2).2).2).2)

theorem peelStep_spec (n : Nat) (rec : List Nat → List Gt → SRes) (k : Nat) (f : Bool) (a : Nat) (R : List Nat)
    (D : List Gt) (hR : R ≠ []) (hrec : SPost n true R D (rec R D) k)
    (hX : ∀ c ∈ a :: R, c < n + D.length) :
    SPost n f (a :: R) D (peelStep n rec f a R D) (k + 1 + (decide (2 ≤ R.length)).toNat + f.toNat) := by
  have ha := hX a List.mem_cons_self
  obtain ⟨e0, lw, sw, vw, vz⟩ := hrec
  obtain ⟨z, hz, lz, vz⟩ := vz rfl
  have hz' : (rec R D).1.1.getD 0 = z := by rw [hz]; rfl
  obtain ⟨e1, l1, v1⟩ := emit_spec n .and (u := z) (v := a) (D := (rec R D).2) lz (e0.lt ha)
  obtain ⟨e2, l2, v2⟩ := orOpt_spec n (w := (rec R D).1.2) (h := (emit n .and z a (rec R D).2).1)
    (D := (emit n .and z a (rec R D).2).2) (fun w0 hw0 => e1.lt (lw w0 hw0)) l1
  have e12 := e1.trans e2
  obtain ⟨e3, l3, v3⟩ := condOr_spec n f (z := z) (b := a)
    (D := (orOpt n (rec R D).1.2 (emit n .and z a (rec R D).2).1 (emit n .and z a (rec R D).2).2).2)
    (e12.lt lz) (e12.lt (e0.lt ha))
  have cnt : ∀ x, (a :: R).countP (wv n x D) = R.countP (wv n x D) + (if wv n x D a then 1 else 0) := by
    intro x; rw [List.countP_cons]
  unfold peelStep
  rw [hz']
  refine ⟨(e0.trans (e12.trans e3)).cast ?_, ?_, ?_, ?_, ?_⟩
  · rw [sw]; omega
  · intro w hw
    cases hw
    exact e3.lt l2
  · have : 1 ≤ R.length := List.length_pos_iff.mpr hR
    simp; omega
  · intro x
    show wv n x _ _ = _
    rw [e3.keep x _ l2, v2 x, e1.optVal x lw, vw x, v1 x, cnt x]
    show (_ || (wv n x _ z && wv n x _ a)) = _
    rw [vz x, e0.keep x a ha]
    exact lemB _ _
  · intro hf
    subst hf
    refine ⟨_, rfl, l3, fun x => ?_⟩
    rw [v3 rfl x, e12.keep x z lz, e12.keep x a (e0.lt ha), vz x, e0.keep x a ha, cnt x]
    exact lemA _ _

/-! ### the threshold-3 counter with OR output -/
def t3LoopO (n : Nat) : Nat → Option Nat → Option Nat → List Nat → List Gt → (Nat × Option Nat) × List Gt
  | one, _, three, [], D => ((one, three), D)
  | one, two, three, b :: R, D =>
    t3LoopO n
      (emit n .or one b
        (stepAO n (if R.isEmpty then none else some one) two b (stepAO n two three b D).2).2).1
      (stepAO n (if R.isEmpty then none else some one) two b (stepAO n two three b D).2).1
      (stepAO n two three b D).1
      R
      (emit n .or one b
        (stepAO n (if R.isEmpty then none else some one) two b (stepAO n two three b D).2).2).2

def tcostO : Bool → Bool → Nat → Nat
  | _, _, 0 => 0
  | t2, t3, L + 1 => (if t2 then 1 + t3.toNat else 0) + (if L = 0 then 0 else 1 + t2.toNat)
      + 1 + tcostO (t2 || decide (L ≠ 0)) (t3 || t2) L

theorem tcostO_eq : ∀ (L : Nat) (t2 t3 : Bool), tcostO t2 t3 L = tcost t2 t3 L + min L 2
  | 0, _, _ => rfl
  | 1, t2, t3 => by cases t2 <;> cases t3 <;> rfl
  | 2, t2, t3 => by cases t2 <;> cases t3 <;> rfl
  | L + 3, t2, t3 => by
    have ih := tcostO_eq (L + 2) (t2 || decide (L + 2 ≠ 0)) (t3 || t2)
    rw [tcostO, tcost, ih]
    simp
    omega

theorem t3LoopO_spec (n : Nat) : ∀ (R : List Nat) (one : Nat) (two three : Option Nat) (D : List Gt)
    (c : (Nat → Bool) → Nat), one < n + D.length → (∀ w, two = some w → w < n + D.length) →
    (∀ w, three = some w → w < n + D.length) → (∀ b ∈ R, b < n + D.length) →
    (∀ x, wv n x D one = decide (1 ≤ c x)) →
    (1 ≤ R.length → ∀ x, optVal n x D two = decide (2 ≤ c x)) →
    (∀ x, optVal n x D three = decide (3 ≤ c x)) →
    Ext n D (t3LoopO n one two three R D).2 (tcostO two.isSome three.isSome R.length) ∧
    (t3LoopO n one two three R D).1.1 < n + (t3LoopO n one two three R D).2.length ∧
    (∀ w, (t3LoopO n one two three R D).1.2 = some w → w < n + (t3LoopO n one two three R D).2.length) ∧
    ((t3LoopO n one two three R D).1.2.isSome
      = (three.isSome || (two.isSome && !R.isEmpty) || decide (2 ≤ R.length))) ∧
    (∀ x, wv n x (t3LoopO n one two three R D).2 (t3LoopO n one two three R D).1.1
      = decide (1 ≤ c x + R.countP (wv n x D))) ∧
    ∀ x, optVal n x (t3LoopO n one two three R D).2 (t3LoopO n one two three R D).1.2
      = decide (3 ≤ c x + R.countP (wv n x D))
  | [], one, two, three, D, c, h1, _, h3, _, hv1, _, hv3 =>
    ⟨Ext.refl n D, h1, h3, by simp [t3LoopO], fun x => hv1 x, fun x => hv3 x⟩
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
    obtain ⟨e3, l3, v3⟩ := emit_spec n .or (u := one) (v := b)
      (D := (stepAO n (if R.isEmpty then none else some one) two b (stepAO n two three b D).2).2)
      (e12.lt h1) (e12.lt hb)
    have e123 := e12.trans e3
    have ih := t3LoopO_spec n R _ _ _ _ (fun x => c x + (if wv n x D b then 1 else 0)) l3
      (fun w hw => e3.lt (l2 w hw)) (fun w hw => e3.lt (e2.lt (l1 w hw))) (fun a ha => e123.lt (hR' a ha))
      (by
        intro x
        rw [v3 x, e12.keep x one h1, e12.keep x b hb, hv1 x]
        exact lemA _ _)
      (by
        intro hl x
        have hs : (if R.isEmpty then none else some one) = some one := by
          cases R with
          | nil => simp at hl
          | cons _ _ => rfl
        rw [e3.optVal x l2, v2 x, e1.optVal x h2, hv2 (by simp) x, hs]
        show (_ || (wv n x _ one && _)) = _
        rw [e1.keep x one h1, e1.keep x b hb, hv1 x]
        exact lemB _ _)
      (by
        intro x
        rw [(e2.trans e3).optVal x l1, v1 x, hv2 (by simp) x, hv3 x]
        exact lemC _ _)
    obtain ⟨e4, l4, lw4, s4, vo4, v4⟩ := ih
    have key : ∀ x, c x + (if wv n x D b = true then 1 else 0) + R.countP (wv n x D)
        = c x + (b :: R).countP (wv n x D) := by
      intro x; rw [List.countP_cons]; omega
    refine ⟨(e123.trans e4).cast ?_, l4, lw4, ?_, ?_, ?_⟩
    · rw [i1, i2]
      cases two <;> cases three <;> cases R <;> simp [tcostO] <;> omega
    · show (t3LoopO n _ _ _ R _).1.2.isSome = _
      rw [s4, i1, i2]
      cases two <;> cases three <;> cases R <;> simp
    · intro x
      have e := vo4 x
      rw [e123.countP x hR', key x] at e
      exact e
    · intro x
      have e := v4 x
      rw [e123.countP x hR', key x] at e
      exact e

/-- threshold-3 and OR of a nonempty wire list `Z`: `((or wire, threshold-3 wire if 3 ≤ |Z|), gates)`. -/
def t3O (n : Nat) (Z : List Nat) (D : List Gt) : (Nat × Option Nat) × List Gt :=
  match Z with
  | [] => ((0, none), D)
  | a :: R => t3LoopO n a none none R D

theorem tcost_ff (L : Nat) : tcost false false L = 5 * (L + 1) - 13 := by
  by_cases h : 2 ≤ L
  · exact tcost_init L h
  · have : L = 0 ∨ L = 1 := by omega
    rcases this with rfl | rfl <;> rfl

theorem t3O_spec (n : Nat) (Z : List Nat) (D : List Gt) (hne : Z ≠ []) (hZ : ∀ z ∈ Z, z < n + D.length) :
    Ext n D (t3O n Z D).2 (5 * Z.length - 13 + min (Z.length - 1) 2) ∧
    (t3O n Z D).1.1 < n + (t3O n Z D).2.length ∧
    (∀ w, (t3O n Z D).1.2 = some w → w < n + (t3O n Z D).2.length) ∧
    ((t3O n Z D).1.2.isSome = decide (3 ≤ Z.length)) ∧
    (∀ x, wv n x (t3O n Z D).2 (t3O n Z D).1.1 = decide (1 ≤ Z.countP (wv n x D))) ∧
    ∀ x, optVal n x (t3O n Z D).2 (t3O n Z D).1.2 = decide (3 ≤ Z.countP (wv n x D)) := by
  cases Z with
  | nil => exact absurd rfl hne
  | cons a R =>
    obtain ⟨e, l, lw, s, vo, v⟩ := t3LoopO_spec n R a none none D (fun x => if wv n x D a then 1 else 0)
      (hZ a List.mem_cons_self) (fun w hw => (by cases hw)) (fun w hw => (by cases hw))
      (fun b hb => hZ b (List.mem_cons_of_mem _ hb))
      (fun x => by cases h : wv n x D a <;> simp)
      (fun _ x => by cases h : wv n x D a <;> simp [optVal])
      (fun x => by cases h : wv n x D a <;> simp [optVal])
    have cnt : ∀ x, (if wv n x D a = true then 1 else 0) + R.countP (wv n x D) = (a :: R).countP (wv n x D) := by
      intro x; rw [List.countP_cons]; omega
    refine ⟨e.cast ?_, l, lw, ?_, fun x => ?_, fun x => ?_⟩
    · show tcostO false false R.length = _
      rw [tcostO_eq, tcost_ff]; simp
    · show (t3LoopO n a none none R D).1.2.isSome = _
      rw [s]; simp
    · rw [← cnt x]; exact vo x
    · rw [← cnt x]; exact v x

/-! ### a solver on each of a list of wire lists -/
def mapR (n : Nat) (rec : List Nat → List Gt → SRes) : List (List Nat) → List Gt → (List Nat × List Nat) × List Gt
  | [], D => (([], []), D)
  | Y :: Ys, D =>
    (((rec Y D).1.1.toList ++ (mapR n rec Ys (rec Y D).2).1.1,
      (rec Y D).1.2.toList ++ (mapR n rec Ys (rec Y D).2).1.2),
      (mapR n rec Ys (rec Y D).2).2)

theorem mapR_spec (n : Nat) (rec : List Nat → List Gt → SRes) (cst : Nat → Nat)
    (hrec : ∀ X D, X ≠ [] → (∀ b ∈ X, b < n + D.length) → SPost n true X D (rec X D) (cst X.length)) :
    ∀ (Ys : List (List Nat)) (D : List Gt),
    (∀ Y ∈ Ys, Y ≠ [] ∧ ∀ b ∈ Y, b < n + D.length) →
    Ext n D (mapR n rec Ys D).2 ((Ys.map (fun Y => cst Y.length)).sum) ∧
    (∀ z ∈ (mapR n rec Ys D).1.1, z < n + (mapR n rec Ys D).2.length) ∧
    (∀ w ∈ (mapR n rec Ys D).1.2, w < n + (mapR n rec Ys D).2.length) ∧
    (mapR n rec Ys D).1.1.length = Ys.length ∧
    (mapR n rec Ys D).1.2.length = Ys.countP (fun Y => decide (2 ≤ Y.length)) ∧
    ∀ x, (mapR n rec Ys D).1.1.map (wv n x (mapR n rec Ys D).2) = Ys.map (fun Y => decide (1 ≤ Y.countP (wv n x D))) ∧
      (mapR n rec Ys D).1.2.any (wv n x (mapR n rec Ys D).2) = Ys.any (fun Y => decide (2 ≤ Y.countP (wv n x D)))
  | [], D, _ => ⟨Ext.refl n D, by simp [mapR], by simp [mapR], rfl, rfl, fun x => ⟨rfl, rfl⟩⟩
  | Y :: Ys, D, h => by
    obtain ⟨hne, hY⟩ := h Y List.mem_cons_self
    obtain ⟨e1, lw, sw, vw, vz⟩ := hrec Y D hne hY
    obtain ⟨z, hz, lz, vz⟩ := vz rfl
    have h' : ∀ M ∈ Ys, M ≠ [] ∧ ∀ b ∈ M, b < n + (rec Y D).2.length := fun M hM =>
      ⟨(h M (List.mem_cons_of_mem _ hM)).1, fun b hb => e1.lt ((h M (List.mem_cons_of_mem _ hM)).2 b hb)⟩
    obtain ⟨e2, lz2, lw2, nz2, nw2, v2⟩ := mapR_spec n rec cst hrec Ys (rec Y D).2 h'
    have cz : ∀ x, Ys.map (fun Y' => decide (1 ≤ Y'.countP (wv n x (rec Y D).2)))
        = Ys.map (fun Y' => decide (1 ≤ Y'.countP (wv n x D))) := fun x =>
      List.map_congr_left (fun M hM => by rw [e1.countP x (h M (List.mem_cons_of_mem _ hM)).2])
    have cw : ∀ x, Ys.any (fun Y' => decide (2 ≤ Y'.countP (wv n x (rec Y D).2)))
        = Ys.any (fun Y' => decide (2 ≤ Y'.countP (wv n x D))) := fun x =>
      any_congr' (fun M hM => by rw [e1.countP x (h M (List.mem_cons_of_mem _ hM)).2])
    simp only [mapR, hz, Option.toList_some]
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
      cases (rec Y D).1.2 <;> simp <;> omega
    · rw [List.map_append, (v2 x).1, cz x]
      simp only [List.map_cons, List.map_nil, List.singleton_append]
      rw [e2.keep x z lz, vz x]
    · rw [List.any_append, (v2 x).2, cw x, List.any_cons, ← vw x]
      congr 1
      cases hw : (rec Y D).1.2 with
      | none => simp [optVal]
      | some w =>
        simp only [Option.toList_some, List.any_cons, List.any_nil, Bool.or_false, optVal]
        exact e2.keep x w (lw w hw)

end T2Build
