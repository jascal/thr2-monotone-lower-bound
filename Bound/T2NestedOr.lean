import Bound.T2Nested3
/-! Nested threshold-2 gate lists with a cheaper OR output for a multipartite block with at least three live parts.
    In the multipartite block every wire is an edge between two different live parts, so a true wire lights at least
    two part ORs (`two_vlists`), and the OR of all wires equals the OR of all part ORs except the last one.
    The threshold-3 counter already holds the OR of all part ORs but the last two, so that OR costs ONE gate on
    top of the block without OR output (`t3P`, `multiP_spec`), where `t3O` / `multiT` (`T2Nested1`, `T2Nested2`)
    spend two. `multiStepO` uses this for three or more live parts and `multiStep` otherwise; the rest of the file
    repeats the emitter and the count of `T2Nested3` with this step
    (`stepNO`, `NBO`, `NcO`, `NcO_step`, `t2_nestedO_exact`, `t2_nestedO`). Core Lean only. -/
namespace T2Build
open Thr2 Thr2Bound

/-- a true wire lights at least two live parts -/
theorem two_vlists (n : Nat) (Q : List Nat) (hcap : n ≤ cap Q) (x : Nat → Bool) (h : orAll n x) :
    2 ≤ ((vlists n Q).map (fun Ls => Ls.countP (fun L => L.any x))).countP (fun c => decide (1 ≤ c)) := by
  obtain ⟨hE, _⟩ := ends_spec n Q hcap
  rw [live_count, cnt2]
  obtain ⟨t, ht, hx⟩ := h
  obtain ⟨o1, o2, o3, o4⟩ := hE t ht
  have a1 : 1 ≤ ckE n (fun k => Q.getD k 0) (ends Q) x (ends Q t).1 :=
    (ck_one n _ (ends Q) x _).mpr ⟨_, t, o3, ht, (incE_iff _ t _ _).mpr (Or.inl ⟨rfl, rfl⟩), hx⟩
  have a2 : 1 ≤ ckE n (fun k => Q.getD k 0) (ends Q) x (ends Q t).2.2.1 :=
    (ck_one n _ (ends Q) x _).mpr ⟨_, t, o4, ht, (incE_iff _ t _ _).mpr (Or.inr ⟨rfl, rfl⟩), hx⟩
  exact ⟨(ends Q t).1, (ends Q t).2.2.1, by omega, o2, by omega, by simpa using a1, by simpa using a2⟩

theorem any_dropLast_of_two (p : Nat → Bool) : ∀ L : List Nat, 2 ≤ L.countP p → L.dropLast.any p = true
  | [], h => by simp at h
  | [a], h => by
    rw [List.countP_cons, List.countP_nil] at h
    split at h <;> omega
  | a :: b :: R, h => by
    show (a :: (b :: R).dropLast).any p = true
    rw [List.any_cons]
    cases hp : p a with
    | true => rfl
    | false =>
      have h' : 2 ≤ (b :: R).countP p := by
        rw [List.countP_cons, hp] at h
        simpa using h
      rw [any_dropLast_of_two p (b :: R) h']
      rfl

theorem mem_of_mem_dropLast' : ∀ (L : List Nat) (a : Nat), a ∈ L.dropLast → a ∈ L
  | [], a, h => by simp at h
  | [b], a, h => by simp at h
  | b :: c :: R, a, h => by
    have h' : a ∈ b :: (c :: R).dropLast := h
    rcases List.mem_cons.mp h' with e | e
    · subst e; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_of_mem_dropLast' (c :: R) a e)

theorem countP_of_any_dropLast (p : Nat → Bool) (L : List Nat) (h : L.dropLast.any p = true) : 1 ≤ L.countP p := by
  obtain ⟨a, ha, hp⟩ := List.any_eq_true.mp h
  exact List.countP_pos_iff.mpr ⟨a, mem_of_mem_dropLast' L a ha, hp⟩

theorem dropLast_count_of_two (p : Nat → Bool) (L : List Nat) (h : 2 ≤ L.countP p) : 1 ≤ L.dropLast.countP p :=
  List.countP_pos_iff.mpr (List.any_eq_true.mp (any_dropLast_of_two p L h))

theorem count_of_dropLast_count (p : Nat → Bool) (L : List Nat) (h : 1 ≤ L.dropLast.countP p) : 1 ≤ L.countP p := by
  obtain ⟨a, ha, hp⟩ := List.countP_pos_iff.mp h
  exact List.countP_pos_iff.mpr ⟨a, mem_of_mem_dropLast' L a ha, hp⟩

/-! ### the threshold-3 counter with the OR of all inputs but the last -/
def t3LoopP (n : Nat) : Nat → Option Nat → Option Nat → List Nat → List Gt → (Nat × Option Nat) × List Gt
  | one, _, three, [], D => ((one, three), D)
  | one, two, three, [b], D => ((one, (stepAO n two three b D).1), (stepAO n two three b D).2)
  | one, two, three, b :: b' :: R, D =>
    t3LoopP n
      (emit n .or one b (stepAO n (some one) two b (stepAO n two three b D).2).2).1
      (stepAO n (some one) two b (stepAO n two three b D).2).1
      (stepAO n two three b D).1
      (b' :: R)
      (emit n .or one b (stepAO n (some one) two b (stepAO n two three b D).2).2).2

def tcostP : Bool → Bool → Nat → Nat
  | _, _, 0 => 0
  | t2, t3, 1 => if t2 then 1 + t3.toNat else 0
  | t2, t3, L + 2 => (if t2 then 1 + t3.toNat else 0) + (1 + t2.toNat) + 1 + tcostP true (t3 || t2) (L + 1)

theorem tcostP_add : ∀ (L : Nat) (t2 t3 : Bool), tcostP t2 t3 L + (if L = 0 then 0 else 1) = tcostO t2 t3 L
  | 0, _, _ => rfl
  | 1, t2, t3 => by cases t2 <;> cases t3 <;> rfl
  | L + 2, t2, t3 => by
    have ih := tcostP_add (L + 1) true (t3 || t2)
    rw [tcostP, tcostO]
    simp at ih ⊢
    omega

theorem t3LoopP_spec (n : Nat) : ∀ (R : List Nat) (one : Nat) (two three : Option Nat) (D : List Gt)
    (c : (Nat → Bool) → Nat), one < n + D.length → (∀ w, two = some w → w < n + D.length) →
    (∀ w, three = some w → w < n + D.length) → (∀ b ∈ R, b < n + D.length) →
    (∀ x, wv n x D one = decide (1 ≤ c x)) →
    (1 ≤ R.length → ∀ x, optVal n x D two = decide (2 ≤ c x)) →
    (∀ x, optVal n x D three = decide (3 ≤ c x)) →
    Ext n D (t3LoopP n one two three R D).2 (tcostP two.isSome three.isSome R.length) ∧
    (t3LoopP n one two three R D).1.1 < n + (t3LoopP n one two three R D).2.length ∧
    (∀ w, (t3LoopP n one two three R D).1.2 = some w → w < n + (t3LoopP n one two three R D).2.length) ∧
    ((t3LoopP n one two three R D).1.2.isSome
      = (three.isSome || (two.isSome && !R.isEmpty) || decide (2 ≤ R.length))) ∧
    (∀ x, wv n x (t3LoopP n one two three R D).2 (t3LoopP n one two three R D).1.1
      = decide (1 ≤ c x + R.dropLast.countP (wv n x D))) ∧
    ∀ x, optVal n x (t3LoopP n one two three R D).2 (t3LoopP n one two three R D).1.2
      = decide (3 ≤ c x + R.countP (wv n x D))
  | [], one, two, three, D, c, h1, _, h3, _, hv1, _, hv3 =>
    ⟨Ext.refl n D, h1, h3, by simp [t3LoopP], fun x => by simpa [t3LoopP] using hv1 x, fun x => hv3 x⟩
  | [b], one, two, three, D, c, h1, h2, h3, hR, hv1, hv2, hv3 => by
    have hb := hR b List.mem_cons_self
    obtain ⟨e1, l1, i1, v1⟩ := stepAO_spec n (src := two) (acc := three) (b := b) (D := D) h2 h3 hb
    refine ⟨e1.cast ?_, e1.lt h1, l1, ?_, fun x => ?_, fun x => ?_⟩
    · cases two <;> cases three <;> rfl
    · show (stepAO n two three b D).1.isSome = _
      rw [i1]
      cases two <;> cases three <;> simp
    · show wv n x (stepAO n two three b D).2 one = _
      rw [e1.keep x one h1, hv1 x]
      simp
    · show optVal n x (stepAO n two three b D).2 (stepAO n two three b D).1 = _
      rw [v1 x, hv2 (by simp) x, hv3 x, List.countP_cons, List.countP_nil, Nat.zero_add]
      exact lemC _ _
  | b :: b' :: R, one, two, three, D, c, h1, h2, h3, hR, hv1, hv2, hv3 => by
    have hb := hR b List.mem_cons_self
    have hR' : ∀ a ∈ b' :: R, a < n + D.length := fun a ha => hR a (List.mem_cons_of_mem _ ha)
    obtain ⟨e1, l1, i1, v1⟩ := stepAO_spec n (src := two) (acc := three) (b := b) (D := D) h2 h3 hb
    have hsrc : ∀ d, some one = some d → d < n + (stepAO n two three b D).2.length := by
      intro d hd
      cases hd; exact e1.lt h1
    obtain ⟨e2, l2, i2, v2⟩ := stepAO_spec n (src := some one) (acc := two) (b := b)
      (D := (stepAO n two three b D).2) hsrc (fun w hw => e1.lt (h2 w hw)) (e1.lt hb)
    have e12 := e1.trans e2
    obtain ⟨e3, l3, v3⟩ := emit_spec n .or (u := one) (v := b)
      (D := (stepAO n (some one) two b (stepAO n two three b D).2).2)
      (e12.lt h1) (e12.lt hb)
    have e123 := e12.trans e3
    have ih := t3LoopP_spec n (b' :: R) _ _ _ _ (fun x => c x + (if wv n x D b then 1 else 0)) l3
      (fun w hw => e3.lt (l2 w hw)) (fun w hw => e3.lt (e2.lt (l1 w hw))) (fun a ha => e123.lt (hR' a ha))
      (by
        intro x
        rw [v3 x, e12.keep x one h1, e12.keep x b hb, hv1 x]
        exact lemA _ _)
      (by
        intro hl x
        rw [e3.optVal x l2, v2 x, e1.optVal x h2, hv2 (by simp) x]
        show (_ || (wv n x _ one && _)) = _
        rw [e1.keep x one h1, e1.keep x b hb, hv1 x]
        exact lemB _ _)
      (by
        intro x
        rw [(e2.trans e3).optVal x l1, v1 x, hv2 (by simp) x, hv3 x]
        exact lemC _ _)
    obtain ⟨e4, l4, lw4, s4, vo4, v4⟩ := ih
    have key : ∀ x, c x + (if wv n x D b = true then 1 else 0) + (b' :: R).countP (wv n x D)
        = c x + (b :: b' :: R).countP (wv n x D) := by
      intro x; rw [List.countP_cons (a := b)]; omega
    have key2 : ∀ x, c x + (if wv n x D b = true then 1 else 0) + (b' :: R).dropLast.countP (wv n x D)
        = c x + (b :: b' :: R).dropLast.countP (wv n x D) := by
      intro x
      show _ = c x + (b :: (b' :: R).dropLast).countP (wv n x D)
      rw [List.countP_cons (a := b)]; omega
    refine ⟨(e123.trans e4).cast ?_, l4, lw4, ?_, ?_, ?_⟩
    · rw [i1, i2]
      show _ = tcostP two.isSome three.isSome (R.length + 2)
      rw [tcostP]
      cases two <;> cases three <;> simp <;> omega
    · show (t3LoopP n _ _ _ (b' :: R) _).1.2.isSome = _
      rw [s4, i1, i2]
      cases two <;> cases three <;> simp
    · intro x
      have e := vo4 x
      rw [e123.countP x (fun a ha => hR' a (mem_of_mem_dropLast' _ a ha)), key2 x] at e
      exact e
    · intro x
      have e := v4 x
      rw [e123.countP x hR', key x] at e
      exact e

/-- threshold-3 of a wire list `Z` and the OR of all its wires but the last -/
def t3P (n : Nat) (Z : List Nat) (D : List Gt) : (Nat × Option Nat) × List Gt :=
  match Z with
  | [] => ((0, none), D)
  | a :: R => t3LoopP n a none none R D

theorem t3P_spec (n : Nat) (Z : List Nat) (D : List Gt) (h3 : 3 ≤ Z.length) (hZ : ∀ z ∈ Z, z < n + D.length) :
    Ext n D (t3P n Z D).2 (5 * Z.length - 13 + 1) ∧
    (t3P n Z D).1.1 < n + (t3P n Z D).2.length ∧
    (∀ w, (t3P n Z D).1.2 = some w → w < n + (t3P n Z D).2.length) ∧
    ((t3P n Z D).1.2.isSome = decide (3 ≤ Z.length)) ∧
    (∀ x, wv n x (t3P n Z D).2 (t3P n Z D).1.1 = decide (1 ≤ Z.dropLast.countP (wv n x D))) ∧
    ∀ x, optVal n x (t3P n Z D).2 (t3P n Z D).1.2 = decide (3 ≤ Z.countP (wv n x D)) := by
  cases Z with
  | nil => simp at h3
  | cons a R =>
    cases R with
    | nil => simp at h3
    | cons b R =>
      obtain ⟨e, l, lw, s, vo, v⟩ := t3LoopP_spec n (b :: R) a none none D (fun x => if wv n x D a then 1 else 0)
        (hZ a List.mem_cons_self) (fun w hw => (by cases hw)) (fun w hw => (by cases hw))
        (fun c hc => hZ c (List.mem_cons_of_mem _ hc))
        (fun x => by cases h : wv n x D a <;> simp)
        (fun _ x => by cases h : wv n x D a <;> simp [optVal])
        (fun x => by cases h : wv n x D a <;> simp [optVal])
      have cnt : ∀ x, (if wv n x D a = true then 1 else 0) + (b :: R).countP (wv n x D)
          = (a :: b :: R).countP (wv n x D) := by
        intro x; rw [List.countP_cons (a := a)]; omega
      have cnt2' : ∀ x, (if wv n x D a = true then 1 else 0) + (b :: R).dropLast.countP (wv n x D)
          = (a :: b :: R).dropLast.countP (wv n x D) := by
        intro x
        show _ = (a :: (b :: R).dropLast).countP (wv n x D)
        rw [List.countP_cons (a := a)]; omega
      refine ⟨e.cast ?_, l, lw, ?_, fun x => ?_, fun x => ?_⟩
      · show tcostP false false (b :: R).length = _
        have hc := tcostP_add (b :: R).length false false
        rw [tcostO_eq, tcost_ff] at hc
        simp at h3 hc ⊢
        omega
      · show (t3LoopP n a none none (b :: R) D).1.2.isSome = _
        rw [s]; simp
      · rw [← cnt2' x]; exact vo x
      · rw [← cnt x]; exact v x

/-- the multipartite block with OR output taken from the counter: the OR of all part ORs except the last one -/
def multiP (n : Nat) (rec : List Nat → List Gt → SRes) (Q : List Nat) (X : List Nat) (D : List Gt) : SRes :=
  ((some (t3P n (mapR n rec (mapJJ n (wl X Q) D).1 (mapJJ n (wl X Q) D).2).1.1
        (mapR n rec (mapJJ n (wl X Q) D).1 (mapJJ n (wl X Q) D).2).2).1.1,
    some (join n ((mapR n rec (mapJJ n (wl X Q) D).1 (mapJJ n (wl X Q) D).2).1.2 ++
      (t3P n (mapR n rec (mapJJ n (wl X Q) D).1 (mapJJ n (wl X Q) D).2).1.1
        (mapR n rec (mapJJ n (wl X Q) D).1 (mapJJ n (wl X Q) D).2).2).1.2.toList)
      (t3P n (mapR n rec (mapJJ n (wl X Q) D).1 (mapJJ n (wl X Q) D).2).1.1
        (mapR n rec (mapJJ n (wl X Q) D).1 (mapJJ n (wl X Q) D).2).2).2).1),
   (join n ((mapR n rec (mapJJ n (wl X Q) D).1 (mapJJ n (wl X Q) D).2).1.2 ++
      (t3P n (mapR n rec (mapJJ n (wl X Q) D).1 (mapJJ n (wl X Q) D).2).1.1
        (mapR n rec (mapJJ n (wl X Q) D).1 (mapJJ n (wl X Q) D).2).2).1.2.toList)
      (t3P n (mapR n rec (mapJJ n (wl X Q) D).1 (mapJJ n (wl X Q) D).2).1.1
        (mapR n rec (mapJJ n (wl X Q) D).1 (mapJJ n (wl X Q) D).2).2).2).2)

theorem multiP_spec (n : Nat) (rec : List Nat → List Gt → SRes) (cst : Nat → Nat)
    (hrec : ∀ X D, X ≠ [] → (∀ b ∈ X, b < n + D.length) → SPost n true X D (rec X D) (cst X.length))
    (Q : List Nat) (X : List Nat) (D : List Gt) (hm : 2 ≤ X.length) (hcap : X.length ≤ cap Q)
    (hX : ∀ b ∈ X, b < n + D.length) (hr : 3 ≤ (vlists X.length Q).length) :
    SPost n true X D (multiP n rec Q X D) (mcost cst X.length Q false + 1) := by
  obtain ⟨e2, lz2, lw2, nz2, nw2, v2⟩ := multi_pre n rec cst hrec Q X D hX
  have orw : ∀ x, decide (1 ≤ (mapR n rec (mapJJ n (wl X Q) D).1 (mapJJ n (wl X Q) D).2).1.1.dropLast.countP
      (wv n x (mapR n rec (mapJJ n (wl X Q) D).1 (mapJJ n (wl X Q) D).2).2))
      = decide (1 ≤ X.countP (wv n x D)) := by
    intro x
    rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
    constructor
    · intro h
      have h1 := count_of_dropLast_count _ _ h
      rw [(v2 x).1] at h1
      have h2 := (or_vlists X.length Q hcap (fun t => wv n x D (X.getD t 0))).mp h1
      rw [countP_getD, cnt1]; exact h2
    · intro h
      rw [countP_getD, cnt1] at h
      have h2 := two_vlists X.length Q hcap _ h
      rw [← (v2 x).1] at h2
      exact dropLast_count_of_two _ _ h2
  obtain ⟨e3, lo3, l3, s3, vo3, v3⟩ := t3P_spec n _ _ (by rw [nz2]; exact hr) lz2
  rw [nz2] at s3 e3
  have lh : ∀ h ∈ (mapR n rec (mapJJ n (wl X Q) D).1 (mapJJ n (wl X Q) D).2).1.2 ++
      (t3P n (mapR n rec (mapJJ n (wl X Q) D).1 (mapJJ n (wl X Q) D).2).1.1
        (mapR n rec (mapJJ n (wl X Q) D).1 (mapJJ n (wl X Q) D).2).2).1.2.toList,
      h < n + (t3P n (mapR n rec (mapJJ n (wl X Q) D).1 (mapJJ n (wl X Q) D).2).1.1
        (mapR n rec (mapJJ n (wl X Q) D).1 (mapJJ n (wl X Q) D).2).2).2.length := by
    intro h hh
    rcases List.mem_append.mp hh with h1 | h1
    · exact e3.lt (lw2 h h1)
    · exact l3 h (by simpa using h1)
  have vh : ∀ x, ((mapR n rec (mapJJ n (wl X Q) D).1 (mapJJ n (wl X Q) D).2).1.2 ++
      (t3P n (mapR n rec (mapJJ n (wl X Q) D).1 (mapJJ n (wl X Q) D).2).1.1
        (mapR n rec (mapJJ n (wl X Q) D).1 (mapJJ n (wl X Q) D).2).2).1.2.toList).any
      (wv n x (t3P n (mapR n rec (mapJJ n (wl X Q) D).1 (mapJJ n (wl X Q) D).2).1.1
        (mapR n rec (mapJJ n (wl X Q) D).1 (mapJJ n (wl X Q) D).2).2).2)
      = decide (2 ≤ X.countP (wv n x D)) := by
    intro x
    have a1 : ∀ (o : Option Nat) (E : List Gt), o.toList.any (wv n x E) = optVal n x E o := by
      intro o E; cases o <;> simp [optVal]
    rw [List.any_append, a1, v3 x, e3.any x lw2, (v2 x).1, (v2 x).2, ← sem_wires n x D X Q hcap]
    rfl
  have nh : ((mapR n rec (mapJJ n (wl X Q) D).1 (mapJJ n (wl X Q) D).2).1.2 ++
      (t3P n (mapR n rec (mapJJ n (wl X Q) D).1 (mapJJ n (wl X Q) D).2).1.1
        (mapR n rec (mapJJ n (wl X Q) D).1 (mapJJ n (wl X Q) D).2).2).1.2.toList).length
      = (vlists X.length Q).countP (fun Ls => decide (2 ≤ Ls.length))
        + (if 3 ≤ (vlists X.length Q).length then 1 else 0) := by
    rw [List.length_append, nw2]
    congr 1
    cases h : (t3P n (mapR n rec (mapJJ n (wl X Q) D).1 (mapJJ n (wl X Q) D).2).1.1
        (mapR n rec (mapJJ n (wl X Q) D).1 (mapJJ n (wl X Q) D).2).2).1.2 with
    | none => rw [h] at s3; simp at s3 ⊢; omega
    | some w => rw [h] at s3; simp at s3 ⊢; omega
  have hne : (mapR n rec (mapJJ n (wl X Q) D).1 (mapJJ n (wl X Q) D).2).1.2 ++
      (t3P n (mapR n rec (mapJJ n (wl X Q) D).1 (mapJJ n (wl X Q) D).2).1.1
        (mapR n rec (mapJJ n (wl X Q) D).1 (mapJJ n (wl X Q) D).2).2).1.2.toList ≠ [] := by
    intro h0
    have h1 := vh (fun _ => true)
    have hall : X.countP (wv n (fun _ => true) D) = X.length :=
      List.countP_eq_length.mpr (fun a _ => wv_true n D a)
    rw [h0] at h1
    simp at h1
    omega
  obtain ⟨ej, lj, vj⟩ := join_spec n hne lh
  rw [nh] at ej
  unfold multiP
  refine ⟨((e2.trans e3).trans ej).cast (by simp [mcost]; omega), ?_, by simp; omega, fun x => ?_,
    fun _ => ⟨_, rfl, ej.lt lo3, fun x => ?_⟩⟩
  · intro w hw; cases hw; exact lj
  · show wv n x _ _ = _
    rw [vj x, vh x]
  · rw [ej.keep x _ lo3, vo3 x, orw x]

/-- gates of the multipartite block: as `mcost`, except with OR output and at least three live parts,
    where the OR costs one gate instead of two -/
def mcostO (cst : Nat → Nat) (m : Nat) (Q : List Nat) (f : Bool) : Nat :=
  if (f && decide (3 ≤ (vlists m Q).length)) = true then mcost cst m Q false + 1 else mcost cst m Q f

def multiStepO (n : Nat) (rec : List Nat → List Gt → SRes) (Q : List Nat) (f : Bool) (X : List Nat) (D : List Gt) : SRes :=
  if (f && decide (3 ≤ (vlists X.length Q).length)) = true then multiP n rec Q X D else multiStep n rec Q f X D

theorem multiStepO_spec (n : Nat) (rec : List Nat → List Gt → SRes) (cst : Nat → Nat)
    (hrec : ∀ X D, X ≠ [] → (∀ b ∈ X, b < n + D.length) → SPost n true X D (rec X D) (cst X.length))
    (Q : List Nat) (f : Bool) (X : List Nat) (D : List Gt) (hm : 2 ≤ X.length) (hcap : X.length ≤ cap Q)
    (hX : ∀ b ∈ X, b < n + D.length) :
    SPost n f X D (multiStepO n rec Q f X D) (mcostO cst X.length Q f) := by
  unfold multiStepO mcostO
  by_cases h : (f && decide (3 ≤ (vlists X.length Q).length)) = true
  · rw [ite_eq_left h, ite_eq_left h]
    have h' : f = true ∧ 3 ≤ (vlists X.length Q).length := by simpa using h
    obtain ⟨hf, h3⟩ := h'
    subst hf
    exact multiP_spec n rec cst hrec Q X D hm hcap hX h3
  · rw [ite_eq_right h, ite_eq_right h]
    exact multiStep_spec n rec cst hrec Q f X D hm hcap hX

/-- the count in the form of the paper: with OR output and `r ≥ 3` live parts the block costs
    `2m - V + sum of part costs + (5r - 13) + 1 + h` (`h` parts with at least two used vertices) -/
theorem mcostO_arith (cst : Nat → Nat) (m : Nat) (Q : List Nat) (hcap : m ≤ cap Q) (hr : 3 ≤ (vlists m Q).length) :
    mcostO cst m Q true = 2 * m - ((vlists m Q).map List.length).sum + ((vlists m Q).map (fun Ls => cst Ls.length)).sum
      + (5 * (vlists m Q).length - 13) + 1 + (vlists m Q).countP (fun Ls => decide (2 ≤ Ls.length)) := by
  have h := mcost_arith cst m Q false hcap
  unfold mcostO
  rw [ite_eq_left (by simpa using hr), h]
  have e1 : (if false = true then min ((vlists m Q).length - 1) 2 else 0) = 0 := rfl
  have e2 : (if 3 ≤ (vlists m Q).length then 1 else 0) = 1 := by rw [ite_eq_left hr]
  rw [e1, e2]
  omega

def stepNO (n : Nat) (rec : Bool → List Nat → List Gt → SRes) (c : Choice) (f : Bool) (a b : Nat) (R : List Nat)
    (D : List Gt) : SRes :=
  match c with
  | .chain => sBase n f a (b :: R) D
  | .peel => peelStep n (rec true) f a (b :: R) D
  | .grid k => if gOK (a :: b :: R).length k then
      gridG n rec (((a :: b :: R).length + k - 1) / k) k f (a :: b :: R) D else sBase n f a (b :: R) D
  | .multi Q => if mOK (a :: b :: R).length Q then multiStepO n (rec true) Q f (a :: b :: R) D
      else sBase n f a (b :: R) D

/-- the number of gates of one level on `m ≥ 2` wires, sub-blocks at cost `cst` -/
def stepCostO (cst : Nat → Bool → Nat) (c : Choice) (m : Nat) (f : Bool) : Nat :=
  match c with
  | .chain => 3 * m - 5 + f.toNat
  | .peel => cst (m - 1) true + 1 + (decide (2 ≤ m - 1)).toNat + f.toNat
  | .grid k => if gOK m k then (m - (m + k - 1) / k) + (m - k) + cst ((m + k - 1) / k) f + cst k false + 1
      else 3 * m - 5 + f.toNat
  | .multi Q => if mOK m Q then mcostO (fun j => cst j true) m Q f else 3 * m - 5 + f.toNat

theorem stepNO_spec (n : Nat) (rec : Bool → List Nat → List Gt → SRes) (cst : Nat → Bool → Nat)
    (hrec : ∀ f X D, X ≠ [] → (∀ b ∈ X, b < n + D.length) → SPost n f X D (rec f X D) (cst X.length f))
    (c : Choice) (f : Bool) (a b : Nat) (R : List Nat) (D : List Gt) (hX : ∀ w ∈ a :: b :: R, w < n + D.length) :
    SPost n f (a :: b :: R) D (stepNO n rec c f a b R D) (stepCostO cst c (a :: b :: R).length f) := by
  have hbase := sBase_spec n f a b R D hX
  cases c with
  | chain => exact hbase
  | peel =>
    have h := peelStep_spec n (rec true) (cst (b :: R).length true) f a (b :: R) D (by simp)
      (hrec true (b :: R) D (by simp) (fun w hw => hX w (List.mem_cons_of_mem _ hw))) hX
    exact h
  | grid k =>
    simp only [stepNO, stepCostO]
    by_cases hg : gOK (a :: b :: R).length k = true
    · rw [ite_eq_left hg, ite_eq_left hg]
      have hg' : 2 ≤ k ∧ k < (a :: b :: R).length := by simpa [gOK] using hg
      obtain ⟨h1, _, h3, h4⟩ := ceil_facts (a :: b :: R).length k hg'.1 hg'.2
      exact gridG_spec n rec cst hrec _ k f (a :: b :: R) D h1 hg'.1 h3 h4 hX
    · rw [ite_eq_right hg, ite_eq_right hg]; exact hbase
  | multi Q =>
    simp only [stepNO, stepCostO]
    by_cases hg : mOK (a :: b :: R).length Q = true
    · rw [ite_eq_left hg, ite_eq_left hg]
      have hg' : (a :: b :: R).length ≤ cap Q := (mOK_spec hg).1
      exact multiStepO_spec n (rec true) (fun j => cst j true) (hrec true) Q f (a :: b :: R) D (by simp) hg' hX
    · rw [ite_eq_right hg, ite_eq_right hg]; exact hbase

/-- the nested emitter: block on a wire list, with fuel -/
def NBO (n : Nat) (ch : Nat → Bool → Choice) : Nat → Bool → List Nat → List Gt → SRes
  | _, _, [], D => ((none, none), D)
  | _, _, [a], D => ((some a, none), D)
  | 0, f, a :: b :: R, D => sBase n f a (b :: R) D
  | fuel + 1, f, a :: b :: R, D => stepNO n (NBO n ch fuel) (ch (a :: b :: R).length f) f a b R D

/-- exact number of gates of `NBO` on `m` wires -/
def ncostO (ch : Nat → Bool → Choice) : Nat → Nat → Bool → Nat
  | 0, m, f => if m ≤ 1 then 0 else 3 * m - 5 + f.toNat
  | fuel + 1, m, f => if m ≤ 1 then 0 else stepCostO (ncostO ch fuel) (ch m f) m f

theorem NBO_spec (n : Nat) (ch : Nat → Bool → Choice) : ∀ (fuel : Nat) (f : Bool) (X : List Nat) (D : List Gt),
    X ≠ [] → (∀ b ∈ X, b < n + D.length) → SPost n f X D (NBO n ch fuel f X D) (ncostO ch fuel X.length f)
  | _, _, [], _, h, _ => absurd rfl h
  | 0, f, [a], D, _, hX => by
    have := S_single n f a D (hX a List.mem_cons_self)
    simpa [NBO, ncostO] using this
  | fuel + 1, f, [a], D, _, hX => by
    have := S_single n f a D (hX a List.mem_cons_self)
    simpa [NBO, ncostO] using this
  | 0, f, a :: b :: R, D, _, hX => by
    have := sBase_spec n f a b R D hX
    have e : ncostO ch 0 (a :: b :: R).length f = 3 * (a :: b :: R).length - 5 + f.toNat := by simp [ncostO]
    rw [e]; exact this
  | fuel + 1, f, a :: b :: R, D, _, hX => by
    have := stepNO_spec n (NBO n ch fuel) (ncostO ch fuel) (NBO_spec n ch fuel) (ch (a :: b :: R).length f) f a b R D hX
    have e : ncostO ch (fuel + 1) (a :: b :: R).length f
        = stepCostO (ncostO ch fuel) (ch (a :: b :: R).length f) (a :: b :: R).length f := by
      have h1 : ¬ (a :: b :: R).length ≤ 1 := by simp
      rw [ncostO, ite_eq_right h1]
    rw [e]; exact this

/-! ### the count does not depend on the fuel -/
theorem stepCostO_congr (cst cst' : Nat → Bool → Nat) (c : Choice) (m : Nat) (f : Bool)
    (h : ∀ j g, j < m → cst j g = cst' j g) (hm : 2 ≤ m) : stepCostO cst c m f = stepCostO cst' c m f := by
  cases c with
  | chain => rfl
  | peel => simp only [stepCostO]; rw [h (m - 1) true (by omega)]
  | grid k =>
    simp only [stepCostO]
    by_cases hg : gOK m k = true
    · rw [ite_eq_left hg, ite_eq_left hg]
      have hg' : 2 ≤ k ∧ k < m := by simpa [gOK] using hg
      obtain ⟨_, h2, _, _⟩ := ceil_facts m k hg'.1 hg'.2
      rw [h _ f h2, h k false hg'.2]
    · rw [ite_eq_right hg, ite_eq_right hg]
  | multi Q =>
    simp only [stepCostO]
    by_cases hg : mOK m Q = true
    · rw [ite_eq_left hg, ite_eq_left hg]
      have hall : ∀ Ls ∈ vlists m Q, Ls.length < m := (mOK_spec hg).2
      have e : (vlists m Q).map (fun Ls => cst Ls.length true) = (vlists m Q).map (fun Ls => cst' Ls.length true) :=
        List.map_congr_left (fun Ls hLs => h _ true (hall Ls hLs))
      unfold mcostO mcost
      rw [e]
    · rw [ite_eq_right hg, ite_eq_right hg]

theorem ncostO_fuel (ch : Nat → Bool → Choice) : ∀ (fuel fuel' m : Nat) (f : Bool), m ≤ fuel → m ≤ fuel' →
    ncostO ch fuel m f = ncostO ch fuel' m f
  | 0, fuel', m, f, h, _ => by
    have : m = 0 := by omega
    subst this
    cases fuel' <;> simp [ncostO]
  | fuel + 1, 0, m, f, _, h => by
    have : m = 0 := by omega
    subst this
    simp [ncostO]
  | fuel + 1, fuel' + 1, m, f, h, h' => by
    unfold ncostO
    by_cases h1 : m ≤ 1
    · rw [ite_eq_left h1, ite_eq_left h1]
    · rw [ite_eq_right h1, ite_eq_right h1]
      exact stepCostO_congr _ _ _ m f
        (fun j g hj => ncostO_fuel ch fuel fuel' j g (by omega) (by omega)) (by omega)

/-- gates of the nested block on `m` wires under the table `ch` (`f`: with OR output) -/
def NcO (ch : Nat → Bool → Choice) (m : Nat) (f : Bool) : Nat := ncostO ch m m f

theorem NcO_le_one (ch : Nat → Bool → Choice) (m : Nat) (f : Bool) (h : m ≤ 1) : NcO ch m f = 0 := by
  unfold NcO
  cases m with
  | zero => simp [ncostO]
  | succ k => rw [ncostO, ite_eq_left h]

/-- the cost recursion of the nested family -/
theorem NcO_step (ch : Nat → Bool → Choice) (m : Nat) (f : Bool) (h : 2 ≤ m) :
    NcO ch m f = stepCostO (NcO ch) (ch m f) m f := by
  unfold NcO
  cases m with
  | zero => omega
  | succ k =>
    have h1 : ¬ k + 1 ≤ 1 := by omega
    rw [ncostO, ite_eq_right h1]
    exact stepCostO_congr _ _ _ _ f (fun j g hj => ncostO_fuel ch k j j g (by omega) (Nat.le_refl _)) h


/-- **Nested upper bound for threshold-2, exact count.** For every choice table `ch` and every `n ≥ 2` the
    nested emitter gives a monotone circuit (no constants, inputs `< n`) computing threshold-2 with exactly
    `NcO ch n false` gates. -/
theorem t2_nestedO_exact (ch : Nat → Bool → Choice) (n : Nat) (hn : 2 ≤ n) :
    ∃ C : Circ, C.Computes (thr2P n) ∧ C.ZF ∧ C.InLt n ∧ C.size = NcO ch n false := by
  have hne : List.range n ≠ [] := by
    intro h
    have := congrArg List.length h
    simp at this
    omega
  obtain ⟨e, lw, s, vw, _⟩ := NBO_spec n ch n false (List.range n) [] hne (by intro b hb; simpa using hb)
  rw [List.length_range] at s e
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (s.trans (by simpa using hn))
  obtain ⟨c1, c2, c3, c4⟩ := toCirc_spec (out := w) (e.sc trivial) (lw w hw)
  refine ⟨_, ?_, c2, c3, ?_⟩
  · have hP : (fun x => wv n x (NBO n ch n false (List.range n) []).2 w = true) = thr2P n := by
      funext x
      apply propext
      have := vw x
      rw [hw] at this
      have this' : wv n x (NBO n ch n false (List.range n) []).2 w
          = decide (2 ≤ List.countP (wv n x []) (List.range n)) := this
      rw [this', wv_nil, decide_eq_true_eq, cnt2]
    rw [hP] at c1
    exact c1
  · rw [c4, e.len]; simp [NcO]

theorem t2_nestedO (ch : Nat → Bool → Choice) (n : Nat) (hn : 3 ≤ n) : Feasible n (NcO ch n false) := by
  obtain ⟨C, h1, h2, h3, h4⟩ := t2_nestedO_exact ch n (by omega)
  exact ⟨C, h1, h2, h3, by omega⟩

end T2Build
