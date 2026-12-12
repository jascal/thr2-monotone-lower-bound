import Bound.Amo

namespace Amo
namespace Multipartite

private def Bounded (m : Nat) (f : CNF) : Prop :=
  ∀ c ∈ f, ∀ l ∈ c, l.v < m

private theorem bounded_append {m : Nat} {f g : CNF} :
    Bounded m (f ++ g) ↔ Bounded m f ∧ Bounded m g := by
  simp [Bounded, or_imp, forall_and]

private theorem eval_append {a : Nat → Bool} {f g : CNF} :
    CNF.eval a (f ++ g) = true ↔ CNF.eval a f = true ∧ CNF.eval a g = true := by
  simp [CNF.eval, List.all_append]

private def links (k : Nat) (s t : Nat → Nat) : CNF :=
  (List.range k).map fun i => [⟨s i, false⟩, ⟨t i, true⟩]

private theorem links_eval {k s t a} :
    CNF.eval a (links k s t) = true ↔ ∀ i, i < k → a (s i) = true → a (t i) = true := by
  simp only [CNF.eval, links, List.all_eq_true, List.forall_mem_map, List.mem_range]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro _
  cases hs : a (s i) <;> simp [Clause.eval, Lit.eval, hs]

private theorem links_bound {m k s t} :
    Bounded m (links k s t) ↔ ∀ i, i < k → s i < m ∧ t i < m := by
  simp [Bounded, links]

private theorem shift_bound {m M b : Nat} {f : CNF}
    (hf : Bounded m f) (hb : b + m ≤ M) :
    Bounded M (CNF.rename (b + ·) f) := by
  simp only [Bounded, CNF.rename, List.forall_mem_map]
  intro c hc l hl
  have := hf c hc l hl
  omega

private theorem eval_transfer {m : Nat} {a b : Nat → Bool} {f : CNF}
    (hf : Bounded m f) (agree : ∀ i, i < m → a i = b i)
    (h : CNF.eval a f = true) : CNF.eval b f = true := by
  simp only [CNF.eval, List.all_eq_true, Clause.eval, List.any_eq_true] at h ⊢
  intro c hc
  obtain ⟨l, hl, ht⟩ := h c hc
  refine ⟨l, hl, ?_⟩
  unfold Lit.eval at ht ⊢
  rw [← agree l.v (hf c hc l hl)]
  exact ht

/-! A two-sided counter. A true input in [0,i] forces the left flag for
middle position i+1. A true input in [i+2,p) forces its right flag.
The test forbids both flags together with a true middle input. -/

def AtMost2 (p : Nat) (z : Nat → Bool) : Prop :=
  ∀ i j k, i < j → j < k → k < p → z i = true → z j = true → z k = true → False

private def left (p i : Nat) := p + i
private def right (p i : Nat) := p + (p-2) + i

private def tests (p : Nat) : CNF :=
  (List.range (p-2)).map fun i =>
    [⟨left p i, false⟩, ⟨i+1, false⟩, ⟨right p i, false⟩]

def counter (p : Nat) : CNF :=
  links (p-2) id (left p) ++
  links (p-2) (· + 2) (right p) ++
  links (p-3) (left p) (fun i => left p (i+1)) ++
  links (p-3) (fun i => right p (i+1)) (right p) ++ tests p

theorem counter_len (p : Nat) :
    (counter p).length = 3 * (p-2) + 2 * (p-3) := by
  simp [counter, links, tests]
  omega

private theorem counter_bound (p : Nat) :
    Bounded (p + 2 * (p-2)) (counter p) := by
  simp only [counter, bounded_append, links_bound, id_eq, left, right]
  refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  all_goals try exact fun i hi => by omega
  simp [Bounded, tests, left, right]
  intro i hi
  omega

private theorem tests_eval {p a} :
    CNF.eval a (tests p) = true ↔
    ∀ i, i < p-2 → a (left p i) = true → a (i+1) = true → a (right p i) = true → False := by
  simp only [CNF.eval, tests, List.all_eq_true, List.forall_mem_map, List.mem_range]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro _
  cases h : a (left p i) <;> cases g : a (i+1) <;> simp [Clause.eval, Lit.eval, h, g]

private theorem counter_eval {p z y} :
    CNF.eval (comb p z y) (counter p) = true ↔
    ((((∀ i, i < p-2 → z i = true → y (left p i) = true) ∧
       (∀ i, i < p-2 → z (i+2) = true → y (right p i) = true)) ∧
       (∀ i, i < p-3 → y (left p i) = true → y (left p (i+1)) = true)) ∧
       (∀ i, i < p-3 → y (right p (i+1)) = true → y (right p i) = true)) ∧
       (∀ i, i < p-2 → y (left p i) = true → z (i+1) = true → y (right p i) = true → False) := by
  have hl (i) : comb p z y (left p i) = y (left p i) :=
    ite_eq_right (by unfold left; omega)
  have hr (i) : comb p z y (right p i) = y (right p i) :=
    ite_eq_right (by unfold right; omega)
  simp only [counter, eval_append, links_eval, tests_eval, id_eq, hl, hr]
  unfold comb
  simp (config := { contextual := true }) (disch := omega) only [ite_eq_left]

private theorem counter_sound {p z y} (h : CNF.eval (comb p z y) (counter p) = true) :
    AtMost2 p z := by
  obtain ⟨⟨⟨⟨sl, sr⟩, pl⟩, pr⟩, test⟩ := counter_eval.mp h
  have prefixFlag (b : Nat) (hb : b < p-2) (i : Nat) (hi : i ≤ b) (zi : z i = true) :
      y (left p b) = true := by
    induction b with
    | zero => exact sl 0 hb (by rwa [show 0 = i by omega])
    | succ b ih =>
      by_cases he : i = b+1
      · exact sl _ hb (he ▸ zi)
      exact pl b (by omega) (ih (by omega) (by omega))
  have suffixFlag (k : Nat) (hk : k < p) (zk : z k = true) :
      ∀ b, b+2 ≤ k → y (right p b) = true := by
    have go (d b : Nat) (hd : b+2+d = k) : y (right p b) = true := by
      induction d generalizing b with
      | zero => exact sr b (by omega) (by rwa [show b+2 = k by omega])
      | succ d ih => exact pr b (by omega) (ih (b+1) (by omega))
    exact fun b hb => go (k-(b+2)) b (by omega)
  intro i j k hij hjk hk zi zj zk
  cases j with
  | zero => omega
  | succ b =>
    exact test b (by omega) (prefixFlag b (by omega) i (by omega) zi) zj
      (suffixFlag k hk zk b (by omega))

private theorem counter_complete {p z} (h : AtMost2 p z) :
    ∃ y, CNF.eval (comb p z y) (counter p) = true := by
  let y := fun v =>
    if v < p + (p-2) then (List.range (v-p+1)).any z
    else (List.range p).any fun k => decide (v-(p+(p-2))+2 ≤ k) && z k
  have l (i : Nat) (hi : i < p-2) :
      y (left p i) = true ↔ ∃ k, k ≤ i ∧ z k = true := by
    simp [y, left, hi, Nat.lt_succ_iff]
  have r (i : Nat) :
      y (right p i) = true ↔ ∃ k, k < p ∧ i+2 ≤ k ∧ z k = true := by
    simp [y, right, show ¬ p + (p-2) + i < p + (p-2) by omega]
  refine ⟨y, counter_eval.mpr ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩⟩
  · intro i hi zi
    exact (l i hi).mpr ⟨i, Nat.le_refl _, zi⟩
  · intro i hi zi
    exact (r i).mpr ⟨i+2, by omega, Nat.le_refl _, zi⟩
  · intro i hi hl
    obtain ⟨k, hk, zk⟩ := (l i (by omega)).mp hl
    exact (l (i+1) (by omega)).mpr ⟨k, by omega, zk⟩
  · intro i _ hr
    obtain ⟨k, hk, hle, zk⟩ := (r (i+1)).mp hr
    exact (r i).mpr ⟨k, hk, by omega, zk⟩
  · intro i hi hl zi hr
    obtain ⟨j, hj, zj⟩ := (l i hi).mp hl
    obtain ⟨k, hk, hle, zk⟩ := (r i).mp hr
    exact h j (i+1) k (by omega) (by omega) hk zj zi zk

theorem counter_iff (p : Nat) (z : Nat → Bool) :
    AtMost2 p z ↔ ∃ y, CNF.eval (comb p z y) (counter p) = true :=
  ⟨counter_complete, fun ⟨_, h⟩ => counter_sound h⟩

/-! Number part pairs by increasing larger endpoint, then by increasing
smaller endpoint. The two vertex coordinates are the low base-q digits. -/

private def tri (p : Nat) := p * (p-1) / 2

private theorem tri_succ (p : Nat) : tri (p+1) = tri p + p := by
  cases p with
  | zero => rfl
  | succ m =>
    unfold tri
    rw [Nat.succ_sub_one, Nat.succ_sub_one, Nat.succ_mul (m+1) (m+1), Nat.mul_succ (m+1) m]
    omega

private def pairAt : Nat → Nat → Nat × Nat
  | 0, _ => (0, 0)
  | p+1, t => if t < tri p then pairAt p t else (t - tri p, p)

private theorem pair_spec {p t : Nat} (ht : t < tri p) :
    (pairAt p t).1 < (pairAt p t).2 ∧ (pairAt p t).2 < p ∧
      tri (pairAt p t).2 + (pairAt p t).1 = t := by
  induction p with
  | zero => simp [tri] at ht
  | succ p ih =>
    rw [tri_succ] at ht
    rw [pairAt]
    split
    · next h =>
      obtain ⟨hl, hu, hr⟩ := ih h
      exact ⟨hl, by omega, hr⟩
    · simp only
      omega

private structure Edge where
  k : Nat
  l : Nat
  a : Nat
  b : Nat

private def Edge.Valid (e : Edge) (p q : Nat) :=
  e.k < e.l ∧ e.l < p ∧ e.a < q ∧ e.b < q

private def Edge.rank (e : Edge) (q : Nat) :=
  q * (q * (tri e.l + e.k) + e.a) + e.b

private def edge (p q i : Nat) : Edge :=
  let kl := pairAt p (i / q / q)
  ⟨kl.1, kl.2, (i / q) % q, i % q⟩

private theorem edge_spec {p q i : Nat} (hq : 1 ≤ q) (hi : i < tri p * (q*q)) :
    (edge p q i).Valid p q ∧ (edge p q i).rank q = i := by
  have ht : i / q / q < tri p := by
    rw [Nat.div_lt_iff_lt_mul hq, Nat.div_lt_iff_lt_mul hq, Nat.mul_assoc]
    exact hi
  obtain ⟨hkl, hl, hr⟩ := pair_spec ht
  refine ⟨⟨hkl, hl, Nat.mod_lt _ hq, Nat.mod_lt _ hq⟩, ?_⟩
  simp only [Edge.rank, edge, hr, Nat.div_add_mod]

/-! The graph argument, independent of the CNF layout. -/

private def Edge.Selected (e : Edge) (v : Nat → Nat → Bool) :=
  v e.k e.a = true ∧ v e.l e.b = true

private def Parts (p q : Nat) (v : Nat → Nat → Bool) (z : Nat → Bool) :=
  ∀ k, k < p → (∀ a, a < q → v k a = true → z k = true) ∧ AMO q (v k)

private theorem same_parts {p z} (h : AtMost2 p z) {i j k l : Nat}
    (hij : i < j) (hj : j < p) (hkl : k < l) (hl : l < p)
    (zi : z i = true) (zj : z j = true) (zk : z k = true) (zl : z l = true) :
    i = k ∧ j = l := by
  have hik : i = k := by
    rcases Nat.lt_trichotomy i k with lt | eq | gt
    · exact False.elim (h i k l lt hkl hl zi zk zl)
    · exact eq
    · exact False.elim (h k i j gt hij hj zk zi zj)
  subst k
  refine ⟨rfl, ?_⟩
  rcases Nat.lt_trichotomy j l with lt | eq | gt
  · exact False.elim (h i j l hij lt hl zi zj zl)
  · exact eq
  · exact False.elim (h i l j hkl gt hj zi zl zj)

private theorem same_edge {p q v z} (parts : Parts p q v z) (hz : AtMost2 p z)
    {e f : Edge} (he : e.Valid p q) (hf : f.Valid p q)
    (se : e.Selected v) (sf : f.Selected v) : e = f := by
  obtain ⟨i,j,a,b⟩ := e
  obtain ⟨k,l,c,d⟩ := f
  simp only [Edge.Valid, Edge.Selected] at he hf se sf
  obtain ⟨hij,hj,ha,hb⟩ := he
  obtain ⟨hkl,hl,hc,hd⟩ := hf
  have hi := Nat.lt_trans hij hj
  have hk := Nat.lt_trans hkl hl
  obtain ⟨rfl,rfl⟩ := same_parts hz hij hj hkl hl
    ((parts i hi).1 a ha se.1) ((parts j hj).1 b hb se.2)
    ((parts k hk).1 c hc sf.1) ((parts l hl).1 d hd sf.2)
  rw [(parts i hi).2 a c ha hc se.1 sf.1, (parts j hj).2 b d hb hd se.2 sf.2]

private def Graph (n p q : Nat) (x : Nat → Bool) (v : Nat → Nat → Bool) (z : Nat → Bool) :=
  (∀ i, i < n → x i = true → (edge p q i).Selected v) ∧ Parts p q v z ∧ AtMost2 p z

private theorem graph_sound {n p q x v z} (hq : 1 ≤ q) (hn : n ≤ tri p * (q*q))
    (h : Graph n p q x v z) : AMO n x := by
  intro i j hi hj xi xj
  obtain ⟨ei,ri⟩ := edge_spec hq (Nat.lt_of_lt_of_le hi hn)
  obtain ⟨ej,rj⟩ := edge_spec hq (Nat.lt_of_lt_of_le hj hn)
  rw [← ri, ← rj, same_edge h.2.1 h.2.2 ei ej (h.1 i hi xi) (h.1 j hj xj)]

private theorem graph_complete {n p q x} (hq : 1 ≤ q) (hn : n ≤ tri p * (q*q))
    (h : AMO n x) : ∃ v z, Graph n p q x v z := by
  by_cases hex : ∃ i, i < n ∧ x i = true
  · obtain ⟨i, hi, xi⟩ := hex
    let e := edge p q i
    have hkl : e.k < e.l := (edge_spec hq (Nat.lt_of_lt_of_le hi hn)).1.1
    let v := fun k a => decide ((k = e.k ∧ a = e.a) ∨ (k = e.l ∧ a = e.b))
    let z := fun k => decide (k = e.k ∨ k = e.l)
    refine ⟨v, z, ?_, ?_, ?_⟩
    · intro j hj xj
      rw [h j i hj hi xj xi]
      change e.Selected v
      simp [Edge.Selected, v]
    · intro k _
      constructor
      · intro a _ va
        simp only [v, z, decide_eq_true_eq] at va ⊢
        omega
      · intro a b _ _ va vb
        simp only [v, decide_eq_true_eq] at va vb
        omega
    · intro a b c hab hbc _ za zb zc
      simp only [z, decide_eq_true_eq] at za zb zc
      omega
  · refine ⟨fun _ _ => false, fun _ => false, ?_, ?_, ?_⟩
    · exact fun i hi xi => False.elim (hex ⟨i, hi, xi⟩)
    · simp [Parts, AMO]
    · simp [AtMost2]

/-! The n inputs are followed by p part indicators, the two arrays of counter flags, then one contiguous
block per part containing its vertices followed by its Chen auxiliaries. -/

private def base (n p : Nat) := n + (p + 2 * (p-2))

private def start {q : Nat} (n p : Nat) (e : Enc q) (k : Nat) :=
  base n p + k * (q + e.aux)

private def vertex {q : Nat} (n p : Nat) (e : Enc q) (k a : Nat) :=
  start n p e k + a

private def part {q : Nat} (n p : Nat) (e : Enc q) (k : Nat) : CNF :=
  links q (vertex n p e k) (fun _ => n+k) ++ CNF.rename (vertex n p e k) e.cls

private def formula {q : Nat} (n p : Nat) (e : Enc q) : CNF :=
  links n id (fun i => let d := edge p q i; vertex n p e d.k d.a) ++
  links n id (fun i => let d := edge p q i; vertex n p e d.l d.b) ++
  (List.range p).flatMap (part n p e) ++
  CNF.rename (n + ·) (counter p)

private theorem formula_len {q : Nat} (n p : Nat) (e : Enc q) :
    (formula n p e).length =
      2 * n + p * (q + e.cls.length) + (3 * (p-2) + 2 * (p-3)) := by
  have size (m : Nat) : ((List.range m).flatMap (part n p e)).length =
      m * (q + e.cls.length) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.flatMap_append, List.length_append, ih, Nat.succ_mul]
      simp [part, links, CNF.rename]
  unfold formula
  simp only [List.length_append, size, Nat.two_mul n]
  simp [links, CNF.rename, counter_len]

private def aux {q : Nat} (p : Nat) (e : Enc q) := p * (q + e.aux + 1) + 2 * (p-2)

private theorem end_eq {q : Nat} (n p : Nat) (e : Enc q) :
    n + aux p e = base n p + p * (q + e.aux) := by
  unfold aux base
  rw [Nat.mul_succ]
  omega

private theorem block_le {q n p k : Nat} (e : Enc q) (hk : k < p) :
    start n p e k + (q + e.aux) ≤ n + aux p e := by
  rw [end_eq, start, Nat.add_assoc, ← Nat.succ_mul]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hk) _

private theorem formula_bound {n p q : Nat} (hq : 1 ≤ q) (hn : n ≤ tri p * (q*q))
    (e : Enc q) : Bounded (n + aux p e) (formula n p e) := by
  have bv (k a : Nat) (hk : k < p) (ha : a < q) : vertex n p e k a < n + aux p e := by
    have := block_le (n := n) e hk
    unfold vertex
    omega
  have bc : n + (p + 2 * (p-2)) ≤ n + aux p e := by
    rw [end_eq]
    exact Nat.le_add_right _ _
  simp only [formula, bounded_append, links_bound, id_eq]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, shift_bound (counter_bound p) bc⟩
  · intro i hi
    obtain ⟨hkl, hl, ha, _⟩ := (edge_spec hq (Nat.lt_of_lt_of_le hi hn)).1
    exact ⟨by omega, bv _ _ (Nat.lt_trans hkl hl) ha⟩
  · intro i hi
    obtain ⟨_, hl, _, hb⟩ := (edge_spec hq (Nat.lt_of_lt_of_le hi hn)).1
    exact ⟨by omega, bv _ _ hl hb⟩
  · simp only [Bounded, List.forall_mem_flatMap, List.mem_range]
    intro k hk
    apply bounded_append.mpr
    exact ⟨links_bound.mpr fun a ha => ⟨bv k a hk ha, by omega⟩,
      shift_bound e.ok_vars (block_le e hk)⟩

private theorem parts_eval {n p q : Nat} {e : Enc q} {a : Nat → Bool} :
    CNF.eval a ((List.range p).flatMap (part n p e)) = true ↔
    ∀ k, k < p → CNF.eval a (part n p e k) = true := by
  simp only [CNF.eval, List.all_eq_true, List.forall_mem_flatMap, List.mem_range]

private theorem formula_eval {n p q : Nat} {e : Enc q} {a : Nat → Bool} :
    CNF.eval a (formula n p e) = true ↔
      (∀ i, i < n → a i = true → (edge p q i).Selected (fun k => a ∘ vertex n p e k)) ∧
      (∀ k, k < p →
        (∀ b, b < q → a (vertex n p e k b) = true → a (n+k) = true) ∧
        CNF.eval (a ∘ vertex n p e k) e.cls = true) ∧
      CNF.eval (a ∘ (n + ·)) (counter p) = true := by
  simp only [formula, eval_append, parts_eval, part, links_eval, id_eq, CNF.eval_rename,
    Edge.Selected, Function.comp_apply]
  constructor
  · rintro ⟨⟨⟨hl,hr⟩,parts⟩,cnt⟩
    exact ⟨fun i hi ai => ⟨hl i hi ai, hr i hi ai⟩, parts, cnt⟩
  · rintro ⟨ends,parts,cnt⟩
    exact ⟨⟨⟨fun i hi ai => (ends i hi ai).1, fun i hi ai => (ends i hi ai).2⟩, parts⟩, cnt⟩

private theorem comb_self (m : Nat) (a : Nat → Bool) : comb m a a = a := by
  funext i
  simp [comb]

private theorem formula_sound {n p q : Nat} (hq : 1 ≤ q) (hn : n ≤ tri p * (q*q))
    (e : Enc q) (x y : Nat → Bool) (h : CNF.eval (comb n x y) (formula n p e) = true) :
    AMO n x := by
  let a := comb n x y
  obtain ⟨ends, parts, cnt⟩ := formula_eval.mp h
  apply graph_sound (v := fun k => a ∘ vertex n p e k) (z := a ∘ (n + ·)) hq hn
  refine ⟨fun i hi xi => ends i hi (by simp [comb, hi, xi]), ?_, ?_⟩
  · intro k hk
    refine ⟨(parts k hk).1, e.sound _ (a ∘ vertex n p e k) ?_⟩
    rw [comb_self]
    exact (parts k hk).2
  · apply counter_sound (y := a ∘ (n + ·))
    rw [comb_self]
    exact cnt

/-- Pack an assignment for the indicators and counter together with one
assignment per part. Quotient and remainder address each part's block. -/
private def pack {q : Nat} (n p : Nat) (e : Enc q) (c : Nat → Bool)
    (rows : Nat → Nat → Bool) (t : Nat) :=
  if t < base n p then c (t-n)
  else rows ((t - base n p) / (q + e.aux)) ((t - base n p) % (q + e.aux))

private theorem pack_counter {n p q : Nat} {e : Enc q} {x c rows} (i : Nat)
    (hi : i < p + 2 * (p-2)) :
    comb n x (pack n p e c rows) (n+i) = c i := by
  have ht : n+i < base n p := Nat.add_lt_add_left hi n
  simp only [comb, pack, ite_eq_right (show ¬ n+i < n by omega), ite_eq_left ht,
    Nat.add_sub_cancel_left]

private theorem pack_row {n p q : Nat} {e : Enc q} {x c rows} (k i : Nat)
    (hi : i < q + e.aux) :
    comb n x (pack n p e c rows) (vertex n p e k i) = rows k i := by
  have hb : ¬ vertex n p e k i < base n p := by unfold vertex start; omega
  have hn : ¬ vertex n p e k i < n := by unfold base at hb; omega
  have hd : vertex n p e k i - base n p = i + k * (q + e.aux) := by
    unfold vertex start
    omega
  simp only [comb, pack, ite_eq_right hn, ite_eq_right hb, hd,
    Nat.add_mul_div_right i k (show 0 < q + e.aux by omega), Nat.add_mul_mod_self_right,
    Nat.div_eq_of_lt hi, Nat.zero_add, Nat.mod_eq_of_lt hi]

private theorem formula_complete {n p q : Nat} (hq : 1 ≤ q) (hn : n ≤ tri p * (q*q))
    (e : Enc q) (x : Nat → Bool) (h : AMO n x) :
    ∃ y, CNF.eval (comb n x y) (formula n p e) = true := by
  obtain ⟨v,z,ends,parts,hz⟩ := graph_complete hq hn h
  obtain ⟨w,hw⟩ := counter_complete hz
  have existsRow (k : Nat) : ∃ u, k < p → CNF.eval (comb q (v k) u) e.cls = true := by
    by_cases hk : k < p
    · obtain ⟨u,hu⟩ := e.complete _ (parts k hk).2
      exact ⟨u, fun _ => hu⟩
    · exact ⟨v k, fun hk' => False.elim (hk hk')⟩
  let rows := fun k => comb q (v k) (Classical.choose (existsRow k))
  let y := pack n p e (comb p z w) rows
  have readV (k b : Nat) (hb : b < q) :
      comb n x y (vertex n p e k b) = v k b := by
    unfold y
    rw [pack_row _ _ (by omega)]
    simp [rows, comb, hb]
  have readZ (k : Nat) (hk : k < p) : comb n x y (n+k) = z k := by
    unfold y
    rw [pack_counter _ (by omega)]
    simp [comb, hk]
  refine ⟨y, formula_eval.mpr ⟨?_, ?_, ?_⟩⟩
  · intro i hi ai
    obtain ⟨_, _, ha, hb⟩ := (edge_spec hq (Nat.lt_of_lt_of_le hi hn)).1
    simp only [Edge.Selected, Function.comp_apply, readV _ _ ha, readV _ _ hb]
    exact ends i hi (by simpa [comb, hi] using ai)
  · intro k hk
    constructor
    · intro b hb vb
      rw [readZ _ hk]
      rw [readV _ _ hb] at vb
      exact (parts k hk).1 b hb vb
    · apply eval_transfer (a := rows k) e.ok_vars
      · exact fun i hi => (pack_row k i hi).symm
      · exact Classical.choose_spec (existsRow k) hk
  · exact eval_transfer (counter_bound p) (fun i hi => (pack_counter i hi).symm) hw

/-- Full p-partite graph layout, retaining all q vertices even in unused parts. -/
def encoding (n p q : Nat) (hq : 1 ≤ q) (hn : n ≤ p * (p - 1) / 2 * (q * q)) : Enc n where
  aux := aux p (chen q)
  cls := formula n p (chen q)
  ok_vars := formula_bound hq hn (chen q)
  sound := formula_sound hq hn (chen q)
  complete := formula_complete hq hn (chen q)

theorem exact_counts (n p q : Nat) (hq : 1 ≤ q) (hn : n ≤ p * (p - 1) / 2 * (q * q)) :
    (encoding n p q hq hn).aux = p * (q + (chen q).aux + 1) + 2 * (p-2) ∧
    (encoding n p q hq hn).cls.length =
      2 * n + p * (q + (chen q).cls.length) + (3 * (p-2) + 2 * (p-3)) :=
  ⟨rfl, formula_len n p (chen q)⟩

end Multipartite

/-- The multipartite encoding of arXiv 2603.28954 Theorem 1 with p parts of q vertices each (any p >= 2, q >= 1 with
    enough edges): input i is mapped to a distinct edge of the complete p-partite graph; clauses x_i -> endpoint u,
    x_i -> endpoint w (2n); every vertex v of part k implies a part indicator z_k and the vertices of a part are at
    most one (Chen's encoding on q variables); at most two of the p indicators are true (a counter encoding). -/
theorem multipartite_amo (n p q : Nat) (hp : 2 ≤ p) (hq : 1 ≤ q) (hn : n ≤ p * (p - 1) / 2 * (q * q)) :
    ∃ e : Enc n, e.aux ≤ p * (q + (chen q).aux + 1) + 2 * p ∧
      e.cls.length ≤ 2 * n + p * (q + (chen q).cls.length) + 7 * p := by
  obtain ⟨ha, hc⟩ := Multipartite.exact_counts n p q hq hn
  refine ⟨Multipartite.encoding n p q hq hn, ?_, ?_⟩
  · rw [ha]
    omega
  · rw [hc]
    omega

#print axioms Multipartite.counter_len
#print axioms Multipartite.counter_iff
#print axioms Multipartite.exact_counts
#print axioms multipartite_amo

end Amo
