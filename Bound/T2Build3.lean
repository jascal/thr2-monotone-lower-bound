import Bound.T2Build2
/-! Part 3: the grid step of S (m ≥ 9) and S itself, with exact cost `scost`. -/
namespace T2Build
open Thr2 Thr2Bound

def isqrt : Nat → Nat
  | 0 => 0
  | m + 1 => if (isqrt m + 1) * (isqrt m + 1) ≤ m + 1 then isqrt m + 1 else isqrt m

theorem isqrt_spec : ∀ m, isqrt m * isqrt m ≤ m ∧ m < (isqrt m + 1) * (isqrt m + 1)
  | 0 => by simp [isqrt]
  | m + 1 => by
    have ih := isqrt_spec m
    simp only [isqrt]
    split
    · rename_i h
      refine ⟨h, ?_⟩
      have e : (isqrt m + 1 + 1) * (isqrt m + 1 + 1) = (isqrt m + 1) * (isqrt m + 1) + 2 * isqrt m + 3 := by
        simp only [Nat.add_mul, Nat.mul_add]; omega
      omega
    · rename_i h; exact ⟨by omega, by omega⟩

/-- columns b = 1 + isqrt (m - 1), rows a = ceil (m / b) -/
def dimB (m : Nat) : Nat := isqrt (m - 1) + 1
def dimA (m : Nat) : Nat := (m + dimB m - 1) / dimB m

theorem dims_spec (m : Nat) (h : 9 ≤ m) :
    2 ≤ dimA m ∧ dimA m < m ∧ 2 ≤ dimB m ∧ dimB m < m ∧ m ≤ dimB m * dimA m ∧ dimB m * (dimA m - 1) < m := by
  obtain ⟨h1, h2⟩ := isqrt_spec (m - 1)
  unfold dimA dimB
  generalize isqrt (m - 1) = s at *
  have hs : 2 ≤ s := by
    apply Classical.byContradiction
    intro hc
    have h3 : s + 1 ≤ 2 := by omega
    have := Nat.mul_le_mul h3 h3
    omega
  have hss : 2 * s ≤ s * s := Nat.mul_le_mul_right s hs
  have d := Nat.div_add_mod (m + (s + 1) - 1) (s + 1)
  have r := Nat.mod_lt (m + (s + 1) - 1) (show 0 < s + 1 by omega)
  generalize (m + (s + 1) - 1) / (s + 1) = a at *
  generalize (m + (s + 1) - 1) % (s + 1) = q at *
  have e : (s + 1) * (a - 1) = (s + 1) * a - (s + 1) := Nat.mul_sub_one _ _
  have ha : 2 ≤ a := by
    apply Classical.byContradiction
    intro hc
    have h3 : a ≤ 1 := by omega
    have := Nat.mul_le_mul_left (s + 1) h3
    omega
  have ha' : a - 1 < s + 1 := Nat.lt_of_mul_lt_mul_left (a := s + 1) (by omega)
  refine ⟨ha, by omega, by omega, by omega, by omega, by omega⟩

/-! ### grouping the positions of a list by a key -/
theorem group_any (m : Nat) (κ : Nat → Nat) (g : Nat → Bool) (i : Nat) :
    ((List.range m).filter (fun t => κ t == i)).any g = true ↔ ∃ t, t < m ∧ κ t = i ∧ g t = true := by
  simp [List.any_eq_true]

theorem grid_or (m a : Nat) (κ : Nat → Nat) (g : Nat → Bool) (hκ : ∀ t, t < m → κ t < a) :
    orAll a (fun i => ((List.range m).filter (fun t => κ t == i)).any g) ↔ orAll m g := by
  constructor
  · rintro ⟨i, _, hi⟩
    obtain ⟨t, ht, _, hg⟩ := (group_any m κ g i).mp hi
    exact ⟨t, ht, hg⟩
  · rintro ⟨t, ht, hg⟩
    exact ⟨κ t, hκ t ht, (group_any m κ g _).mpr ⟨t, ht, rfl, hg⟩⟩

theorem grid_thr2 (m a b : Nat) (κ κ' : Nat → Nat) (g : Nat → Bool) (hκ : ∀ t, t < m → κ t < a)
    (hκ' : ∀ t, t < m → κ' t < b)
    (hinj : ∀ t t', t < m → t' < m → κ t = κ t' → κ' t = κ' t' → t = t') :
    thr2P a (fun i => ((List.range m).filter (fun t => κ t == i)).any g) ∨
    thr2P b (fun i => ((List.range m).filter (fun t => κ' t == i)).any g) ↔ thr2P m g := by
  constructor
  · rintro (⟨i, j, _, _, hij, hi, hj⟩ | ⟨i, j, _, _, hij, hi, hj⟩)
    · obtain ⟨t, ht, e1, hg⟩ := (group_any m κ g i).mp hi
      obtain ⟨t', ht', e2, hg'⟩ := (group_any m κ g j).mp hj
      exact ⟨t, t', ht, ht', fun e => hij (by rw [← e1, ← e2, e]), hg, hg'⟩
    · obtain ⟨t, ht, e1, hg⟩ := (group_any m κ' g i).mp hi
      obtain ⟨t', ht', e2, hg'⟩ := (group_any m κ' g j).mp hj
      exact ⟨t, t', ht, ht', fun e => hij (by rw [← e1, ← e2, e]), hg, hg'⟩
  · rintro ⟨t, t', ht, ht', hne, hg, hg'⟩
    by_cases h1 : κ t = κ t'
    · by_cases h2 : κ' t = κ' t'
      · exact absurd (hinj t t' ht ht' h1 h2) hne
      · exact Or.inr ⟨κ' t, κ' t', hκ' t ht, hκ' t' ht', h2,
          (group_any m κ' g _).mpr ⟨t, ht, rfl, hg⟩, (group_any m κ' g _).mpr ⟨t', ht', rfl, hg'⟩⟩
    · exact Or.inl ⟨κ t, κ t', hκ t ht, hκ t' ht', h1,
        (group_any m κ g _).mpr ⟨t, ht, rfl, hg⟩, (group_any m κ g _).mpr ⟨t', ht', rfl, hg'⟩⟩

theorem countP_split (κ : Nat → Nat) (a : Nat) : ∀ E : List Nat,
    E.countP (fun t => decide (κ t < a + 1)) = E.countP (fun t => decide (κ t < a)) + E.countP (fun t => κ t == a)
  | [] => rfl
  | t :: E => by
    rw [List.countP_cons, List.countP_cons, List.countP_cons, countP_split κ a E]
    by_cases h1 : κ t < a
    · have h2 : κ t < a + 1 := by omega
      have h3 : ¬ κ t = a := by omega
      simp [h1, h2, h3]; omega
    · by_cases h3 : κ t = a
      · simp [h3]; omega
      · have h2 : ¬ κ t < a + 1 := by omega
        simp [h1, h2, h3]

theorem sum_countP_lt (κ : Nat → Nat) (E : List Nat) : ∀ a,
    ((List.range a).map (fun i => E.countP (fun t => κ t == i))).sum = E.countP (fun t => decide (κ t < a))
  | 0 => by simp
  | a + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, sum_countP_lt κ E a, countP_split]
    simp

theorem sum_pred (c : Nat → Nat) : ∀ a, (∀ i, i < a → 1 ≤ c i) →
    ((List.range a).map (fun i => c i - 1)).sum + a = ((List.range a).map c).sum
  | 0, _ => by simp
  | a + 1, h => by
    have ih := sum_pred c a (fun i hi => h i (by omega))
    have := h a (by omega)
    rw [List.range_succ, List.map_append, List.sum_append, List.map_append, List.sum_append]
    simp; omega

def groupsOf (X : List Nat) (κ : Nat → Nat) (a : Nat) : List (List Nat) :=
  (List.range a).map fun i => ((List.range X.length).filter (fun t => κ t == i)).map (fun t => X.getD t 0)

theorem jcost_groups (X : List Nat) (κ : Nat → Nat) (a : Nat) (hκ : ∀ t, t < X.length → κ t < a)
    (hne : ∀ i, i < a → ∃ t, t < X.length ∧ κ t = i) : jcost (groupsOf X κ a) + a = X.length := by
  have e : jcost (groupsOf X κ a) =
      ((List.range a).map (fun i => (List.range X.length).countP (fun t => κ t == i) - 1)).sum := by
    simp [jcost, groupsOf, Function.comp_def, List.countP_eq_length_filter]
  rw [e, sum_pred _ a, sum_countP_lt]
  · have : (List.range X.length).countP (fun t => decide (κ t < a)) = (List.range X.length).length :=
      List.countP_eq_length.mpr (fun t ht => by simpa using hκ t (List.mem_range.mp ht))
    simpa using this
  · intro i hi
    obtain ⟨t, ht, e⟩ := hne i hi
    exact List.countP_pos_iff.mpr ⟨t, List.mem_range.mpr ht, by simp [e]⟩

theorem groups_ok {n : Nat} {D : List Gt} (X : List Nat) (κ : Nat → Nat) (a : Nat)
    (hne : ∀ i, i < a → ∃ t, t < X.length ∧ κ t = i) (hX : ∀ b ∈ X, b < n + D.length) :
    ∀ L ∈ groupsOf X κ a, L ≠ [] ∧ ∀ b ∈ L, b < n + D.length := by
  intro L hL
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hL
  obtain ⟨t, ht, e⟩ := hne i (List.mem_range.mp hi)
  constructor
  · apply List.ne_nil_of_mem (a := X.getD t 0)
    exact List.mem_map.mpr ⟨t, List.mem_filter.mpr ⟨List.mem_range.mpr ht, by simp [e]⟩, rfl⟩
  · intro b hb
    obtain ⟨t', ht', rfl⟩ := List.mem_map.mp hb
    exact hX _ (getD_mem X t' (List.mem_range.mp (List.mem_filter.mp ht').1))

theorem groups_count {n : Nat} {x : Nat → Bool} {D D' : List Gt} {X : List Nat} {κ : Nat → Nat} {a : Nat}
    {rs : List Nat} (hmap : rs.map (wv n x D') = (groupsOf X κ a).map (fun L => L.any (wv n x D))) :
    rs.countP (wv n x D') = (List.range a).countP
      (fun i => ((List.range X.length).filter (fun t => κ t == i)).any (fun t => wv n x D (X.getD t 0))) := by
  rw [countP_of_map_eq hmap]
  simp [groupsOf, List.countP_map, Function.comp_def, List.any_map]

abbrev SRes := (Option Nat × Option Nat) × List Gt

def combine (n : Nat) (z u v : Option Nat) (D : List Gt) : SRes :=
  match u, v with
  | some u, some v => ((z, some (n + D.length)), ⟨.or, u, v⟩ :: D)
  | _, _ => ((z, none), D)

/-- one grid level: row ORs, column ORs, S on rows (keeping f), S on columns, final OR -/
def gridStep (n : Nat) (rec : Bool → List Nat → List Gt → SRes) (f : Bool) (X : List Nat) (D : List Gt) : SRes :=
  combine n
    (rec f (mapJ n (groupsOf X (fun t => t / dimB X.length) (dimA X.length)) D).1
      (mapJ n (groupsOf X (fun t => t % dimB X.length) (dimB X.length))
        (mapJ n (groupsOf X (fun t => t / dimB X.length) (dimA X.length)) D).2).2).1.1
    (rec f (mapJ n (groupsOf X (fun t => t / dimB X.length) (dimA X.length)) D).1
      (mapJ n (groupsOf X (fun t => t % dimB X.length) (dimB X.length))
        (mapJ n (groupsOf X (fun t => t / dimB X.length) (dimA X.length)) D).2).2).1.2
    (rec false (mapJ n (groupsOf X (fun t => t % dimB X.length) (dimB X.length))
        (mapJ n (groupsOf X (fun t => t / dimB X.length) (dimA X.length)) D).2).1
      (rec f (mapJ n (groupsOf X (fun t => t / dimB X.length) (dimA X.length)) D).1
        (mapJ n (groupsOf X (fun t => t % dimB X.length) (dimB X.length))
          (mapJ n (groupsOf X (fun t => t / dimB X.length) (dimA X.length)) D).2).2).2).1.2
    (rec false (mapJ n (groupsOf X (fun t => t % dimB X.length) (dimB X.length))
        (mapJ n (groupsOf X (fun t => t / dimB X.length) (dimA X.length)) D).2).1
      (rec f (mapJ n (groupsOf X (fun t => t / dimB X.length) (dimA X.length)) D).1
        (mapJ n (groupsOf X (fun t => t % dimB X.length) (dimB X.length))
          (mapJ n (groupsOf X (fun t => t / dimB X.length) (dimA X.length)) D).2).2).2).2

theorem gridStep_spec (n : Nat) (rec : Bool → List Nat → List Gt → SRes) (cst : Nat → Bool → Nat)
    (hrec : ∀ f X D, X ≠ [] → (∀ b ∈ X, b < n + D.length) → SPost n f X D (rec f X D) (cst X.length f))
    (f : Bool) (X : List Nat) (D : List Gt) (hm : 9 ≤ X.length) (hX : ∀ b ∈ X, b < n + D.length) :
    SPost n f X D (gridStep n rec f X D)
      ((X.length - dimA X.length) + (X.length - dimB X.length) + cst (dimA X.length) f
        + cst (dimB X.length) false + 1) := by
  obtain ⟨ha2, ham, hb2, hbm, hba, hba'⟩ := dims_spec X.length hm
  have hκ1 : ∀ t, t < X.length → t / dimB X.length < dimA X.length :=
    fun t ht => Nat.div_lt_of_lt_mul (by omega)
  have hne1 : ∀ i, i < dimA X.length → ∃ t, t < X.length ∧ t / dimB X.length = i := fun i hi => by
    have := Nat.mul_le_mul_left (dimB X.length) (show i ≤ dimA X.length - 1 by omega)
    exact ⟨dimB X.length * i, by omega, Nat.mul_div_cancel_left i (by omega)⟩
  have hκ2 : ∀ t, t < X.length → t % dimB X.length < dimB X.length := fun t _ => Nat.mod_lt _ (by omega)
  have hne2 : ∀ j, j < dimB X.length → ∃ t, t < X.length ∧ t % dimB X.length = j :=
    fun j hj => ⟨j, by omega, Nat.mod_eq_of_lt hj⟩
  have c1 := jcost_groups X _ _ hκ1 hne1
  have c2 := jcost_groups X _ _ hκ2 hne2
  obtain ⟨e1, lt1, len1, v1⟩ := mapJ_spec n _ D (groups_ok X _ _ hne1 hX)
  obtain ⟨e2, lt2, len2, v2⟩ := mapJ_spec n (groupsOf X (fun t => t % dimB X.length) (dimB X.length)) _
    (fun L hL => ⟨(groups_ok X _ _ hne2 hX L hL).1, fun c hc => e1.lt ((groups_ok X _ _ hne2 hX L hL).2 c hc)⟩)
  have gl1 : (groupsOf X (fun t => t / dimB X.length) (dimA X.length)).length = dimA X.length := by simp [groupsOf]
  have gl2 : (groupsOf X (fun t => t % dimB X.length) (dimB X.length)).length = dimB X.length := by simp [groupsOf]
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
  have cnt : ∀ x, (decide (2 ≤ (mapJ n (groupsOf X (fun t => t / dimB X.length) (dimA X.length)) D).1.countP
        (wv n x (mapJ n (groupsOf X (fun t => t % dimB X.length) (dimB X.length))
        (mapJ n (groupsOf X (fun t => t / dimB X.length) (dimA X.length)) D).2).2)) ||
      decide (2 ≤ (mapJ n (groupsOf X (fun t => t % dimB X.length) (dimB X.length))
        (mapJ n (groupsOf X (fun t => t / dimB X.length) (dimA X.length)) D).2).1.countP
        (wv n x (mapJ n (groupsOf X (fun t => t % dimB X.length) (dimB X.length))
        (mapJ n (groupsOf X (fun t => t / dimB X.length) (dimA X.length)) D).2).2)))
      = decide (2 ≤ X.countP (wv n x D)) := by
    intro x
    have v2' := (v2 x).trans (List.map_congr_left (fun L hL => e1.any x (groups_ok X _ _ hne2 hX L hL).2))
    rw [e2.countP x lt1, groups_count (v1 x), groups_count v2', Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    rw [cnt2, cnt2, countP_getD, cnt2]
    exact grid_thr2 _ _ _ _ _ _ hκ1 hκ2 (fun t t' _ _ h1 h2 => by
      rw [← Nat.div_add_mod t (dimB X.length), ← Nat.div_add_mod t' (dimB X.length), h1, h2])
  have cnt1' : ∀ x, decide (1 ≤ (mapJ n (groupsOf X (fun t => t / dimB X.length) (dimA X.length)) D).1.countP
        (wv n x (mapJ n (groupsOf X (fun t => t % dimB X.length) (dimB X.length))
        (mapJ n (groupsOf X (fun t => t / dimB X.length) (dimA X.length)) D).2).2))
      = decide (1 ≤ X.countP (wv n x D)) := by
    intro x
    rw [e2.countP x lt1, groups_count (v1 x), Bool.eq_iff_iff]
    simp only [decide_eq_true_eq]
    rw [cnt1, countP_getD, cnt1]
    exact grid_or _ _ _ _ hκ1
  unfold gridStep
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

/-- exact number of gates of S on m wires (fuel-indexed mirror of the recursion) -/
def scost : Nat → Nat → Bool → Nat
  | 0, m, f => if m ≤ 1 then 0 else 3 * m - 5 + f.toNat
  | fuel + 1, m, f => if m ≤ 1 then 0 else if m ≤ 8 then 3 * m - 5 + f.toNat else
      (m - dimA m) + (m - dimB m) + scost fuel (dimA m) f + scost fuel (dimB m) false + 1

def S (n : Nat) : Nat → Bool → List Nat → List Gt → SRes
  | _, _, [], D => ((none, none), D)
  | _, _, [a], D => ((some a, none), D)
  | 0, f, a :: b :: R, D => sBase n f a (b :: R) D
  | fuel + 1, f, a :: b :: R, D =>
    if (a :: b :: R).length ≤ 8 then sBase n f a (b :: R) D else gridStep n (S n fuel) f (a :: b :: R) D

theorem S_single (n : Nat) (f : Bool) (a : Nat) (D : List Gt) (ha : a < n + D.length) :
    SPost n f [a] D ((some a, none), D) 0 := by
  unfold SPost
  refine ⟨Ext.refl n D, fun w h => (by cases h), (by simp), fun x => ?_, fun _ => ⟨a, rfl, ha, fun x => ?_⟩⟩
  · cases h : wv n x D a <;> simp [optVal, h]
  · cases h : wv n x D a <;> simp [h]

theorem S_spec (n : Nat) : ∀ (fuel : Nat) (f : Bool) (X : List Nat) (D : List Gt), X ≠ [] →
    (∀ b ∈ X, b < n + D.length) → SPost n f X D (S n fuel f X D) (scost fuel X.length f)
  | _, _, [], _, h, _ => absurd rfl h
  | 0, f, [a], D, _, hX => by
    have := S_single n f a D (hX a List.mem_cons_self)
    simpa [S, scost] using this
  | fuel + 1, f, [a], D, _, hX => by
    have := S_single n f a D (hX a List.mem_cons_self)
    simpa [S, scost] using this
  | 0, f, a :: b :: R, D, _, hX => by
    have := sBase_spec n f a b R D hX
    have e : scost 0 (a :: b :: R).length f = 3 * (a :: b :: R).length - 5 + f.toNat := by simp [scost]
    rw [e]; exact this
  | fuel + 1, f, a :: b :: R, D, _, hX => by
    by_cases h : (a :: b :: R).length ≤ 8
    · have := sBase_spec n f a b R D hX
      have e : scost (fuel + 1) (a :: b :: R).length f = 3 * (a :: b :: R).length - 5 + f.toNat := by
        have : ¬ (a :: b :: R).length ≤ 1 := by simp
        rw [scost, ite_eq_right this, ite_eq_left h]
      rw [e, S, ite_eq_left h]; exact this
    · have := gridStep_spec n (S n fuel) (scost fuel) (S_spec n fuel) f (a :: b :: R) D (by omega) hX
      have e : scost (fuel + 1) (a :: b :: R).length f = ((a :: b :: R).length - dimA (a :: b :: R).length + ((a :: b :: R).length - dimB (a :: b :: R).length) +
          scost fuel (dimA (a :: b :: R).length) f + scost fuel (dimB (a :: b :: R).length) false + 1) := by
        have h1 : ¬ (a :: b :: R).length ≤ 1 := by simp
        rw [scost, ite_eq_right h1, ite_eq_right h]
      rw [e, S, ite_eq_right h]; exact this

end T2Build
