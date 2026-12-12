import Bound.T2Build4
/-! Part 5: the multipartite edge placement, the whole builder, its gate count `Gs`, and the reduction of
    its correctness to a statement `sem` about the vertex lists. -/
namespace T2Build
open Thr2 Thr2Bound

/-- part pairs (k, l), k < l < p, coded as c = k * p + l, in lexicographic order -/
def pairs (p : Nat) : List Nat := (List.range (p * p)).filter (fun c => decide (c / p < c % p))

/-- the block (pair code) containing input x and its two vertex indices -/
def locate (Q : List Nat) (p : Nat) : List Nat → Nat → Option (Nat × Nat × Nat)
  | [], _ => none
  | c :: B, x =>
    if x < Q.getD (c / p) 0 * Q.getD (c % p) 0 then some (c, x / Q.getD (c % p) 0, x % Q.getD (c % p) 0)
    else locate Q p B (x - Q.getD (c / p) 0 * Q.getD (c % p) 0)

def capL (Q : List Nat) (p : Nat) (B : List Nat) : Nat :=
  (B.map fun c => Q.getD (c / p) 0 * Q.getD (c % p) 0).sum

/-- number of edges of the complete multipartite graph with part sizes Q -/
def cap (Q : List Nat) : Nat := capL Q Q.length (pairs Q.length)

/-- endpoints (k, i, l, j) of input x: vertex i of part k and vertex j of part l -/
def ends (Q : List Nat) (x : Nat) : Nat × Nat × Nat × Nat :=
  match locate Q Q.length (pairs Q.length) x with
  | some (c, i, j) => (c / Q.length, i, c % Q.length, j)
  | none => (0, 0, 0, 0)

def incE (E : Nat → Nat × Nat × Nat × Nat) (t k i : Nat) : Bool :=
  ((E t).1 == k && (E t).2.1 == i) || ((E t).2.2.1 == k && (E t).2.2.2 == i)

/-- the nonempty incident-input lists of part k, by vertex -/
def part (n : Nat) (Q : List Nat) (k : Nat) : List (List Nat) :=
  ((List.range (Q.getD k 0)).map fun i => (List.range n).filter (fun x => incE (ends Q) x k i)).filter
    (fun L => !L.isEmpty)

/-- live parts -/
def vlists (n : Nat) (Q : List Nat) : List (List (List Nat)) :=
  ((List.range Q.length).map (part n Q)).filter (fun Ls => !Ls.isEmpty)

/-- the whole emitter: (output wire, gate list newest first) -/
def build (n : Nat) (Q : List Nat) : Nat × List Gt :=
  let r1 := mapJJ n (vlists n Q) []
  let r2 := mapS n r1.1 r1.2
  let r3 := t3 n r2.1.1 r2.2
  join n (r2.1.2 ++ r3.1.toList) r3.2

/-- gate count: vertex ORs + S per live part + T3 + final OR chain -/
def Gs (n : Nat) (Q : List Nat) : Nat :=
  ((vlists n Q).map jcost).sum + ((vlists n Q).map (fun Ls => scost Ls.length Ls.length true)).sum
    + (5 * (vlists n Q).length - 13)
    + ((vlists n Q).countP (fun Ls => decide (2 ≤ Ls.length)) + (if 3 ≤ (vlists n Q).length then 1 else 0) - 1)

def sem (n : Nat) (Q : List Nat) (x : Nat → Bool) : Bool :=
  ((vlists n Q).map (fun Ls => Ls.countP (fun L => L.any x))).any (fun c => decide (2 ≤ c)) ||
  decide (3 ≤ ((vlists n Q).map (fun Ls => Ls.countP (fun L => L.any x))).countP (fun c => decide (1 ≤ c)))

theorem wv_nil (n : Nat) (x : Nat → Bool) : wv n x [] = x := funext fun _ => rfl

theorem vlists_ok (n : Nat) (Q : List Nat) :
    ∀ Ls ∈ vlists n Q, Ls ≠ [] ∧ ∀ L ∈ Ls, L ≠ [] ∧ ∀ b ∈ L, b < n + ([] : List Gt).length := by
  intro Ls hLs
  obtain ⟨h1, h2⟩ := List.mem_filter.mp hLs
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp h1
  refine ⟨by intro e; rw [e] at h2; simp at h2, ?_⟩
  intro L hL
  obtain ⟨h3, h4⟩ := List.mem_filter.mp hL
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp h3
  refine ⟨by intro e; rw [e] at h4; simp at h4, ?_⟩
  intro b hb
  simpa using (List.mem_filter.mp hb).1

theorem build_hits (n : Nat) (Q : List Nat) :
    let r1 := mapJJ n (vlists n Q) []
    let r2 := mapS n r1.1 r1.2
    let r3 := t3 n r2.1.1 r2.2
    Ext n [] r3.2 (((vlists n Q).map jcost).sum + ((vlists n Q).map (fun Ls => scost Ls.length Ls.length true)).sum
      + (5 * (vlists n Q).length - 13)) ∧
    (∀ h ∈ r2.1.2 ++ r3.1.toList, h < n + r3.2.length) ∧
    (r2.1.2 ++ r3.1.toList).length = (vlists n Q).countP (fun Ls => decide (2 ≤ Ls.length))
      + (if 3 ≤ (vlists n Q).length then 1 else 0) ∧
    ∀ x, (r2.1.2 ++ r3.1.toList).any (wv n x r3.2) = sem n Q x := by
  intro r1 r2 r3
  have ok := vlists_ok n Q
  obtain ⟨e1, lt1, len1, v1⟩ := mapJJ_spec n (vlists n Q) [] (fun Ls hLs => (ok Ls hLs).2)
  have ne1 : ∀ Y ∈ r1.1, Y ≠ [] := by
    intro Y hY e
    have h1 : Y.length ∈ r1.1.map List.length := List.mem_map.mpr ⟨Y, hY, rfl⟩
    rw [len1] at h1
    obtain ⟨Ls, hLs, hl⟩ := List.mem_map.mp h1
    rw [e] at hl
    exact (ok Ls hLs).1 (List.length_eq_zero_iff.mp hl)
  obtain ⟨e2, lz2, lw2, nz2, nw2, v2⟩ := mapS_spec n r1.1 r1.2 (fun Y hY => ⟨ne1 Y hY, lt1 Y hY⟩)
  obtain ⟨e3, l3, s3, v3⟩ := t3_spec n r2.1.1 r2.2 lz2
  have lenY : r1.1.length = (vlists n Q).length := by
    have := congrArg List.length len1
    simpa using this
  have cs : (r1.1.map (fun Y => scost Y.length Y.length true)).sum
      = ((vlists n Q).map (fun Ls => scost Ls.length Ls.length true)).sum := by
    have := congrArg (fun l => (l.map (fun m => scost m m true)).sum) len1
    simpa [List.map_map, Function.comp_def] using this
  have cw : r1.1.countP (fun Y => decide (2 ≤ Y.length))
      = (vlists n Q).countP (fun Ls => decide (2 ≤ Ls.length)) := by
    have := congrArg (fun l => l.countP (fun m => decide (2 ≤ m))) len1
    simpa [List.countP_map, Function.comp_def] using this
  rw [nz2, lenY] at s3 e3
  rw [cs] at e2
  refine ⟨(e1.trans (e2.trans e3)).cast (by omega), ?_, ?_, ?_⟩
  · intro h hh
    rcases List.mem_append.mp hh with h1 | h1
    · exact e3.lt (lw2 h h1)
    · exact l3 h (by simpa using h1)
  · rw [List.length_append, nw2, cw]
    congr 1
    cases h : r3.1 with
    | none => rw [h] at s3; simp at s3 ⊢; omega
    | some w => rw [h] at s3; simp at s3 ⊢; omega
  · intro x
    have a1 : r3.1.toList.any (wv n x r3.2) = optVal n x r3.2 r3.1 := by
      cases r3.1 <;> simp [optVal]
    have a2 : r2.1.1.countP (wv n x r2.2) = ((vlists n Q).map (fun Ls => Ls.countP (fun L => L.any x))).countP
        (fun c => decide (1 ≤ c)) := by
      rw [countP_of_map_eq (g := fun (Y : List Nat) => decide (1 ≤ Y.countP (wv n x r1.2))) (v2 x).1]
      have := congrArg (fun l => l.countP (fun c => decide (1 ≤ c))) (v1 x)
      simpa [List.countP_map, Function.comp_def, wv_nil] using this
    have a3 : r2.1.2.any (wv n x r2.2) = ((vlists n Q).map (fun Ls => Ls.countP (fun L => L.any x))).any
        (fun c => decide (2 ≤ c)) := by
      rw [(v2 x).2]
      have := congrArg (fun l => l.any (fun c => decide (2 ≤ c))) (v1 x)
      simpa [List.any_map, Function.comp_def, wv_nil] using this
    rw [List.any_append, a1, v3 x, e3.any x lw2, a2, a3]
    rfl

/-- Reduction: if the vertex-list predicate `sem` is threshold-2, the emitted gate list is a circuit of
    exactly `Gs n Q` gates for threshold-2. -/
theorem build_spec (n : Nat) (Q : List Nat) (hn : 2 ≤ n) (hsem : ∀ x, sem n Q x = true ↔ thr2P n x) :
    (toCirc n (build n Q).2 (build n Q).1).Computes (thr2P n) ∧ (toCirc n (build n Q).2 (build n Q).1).ZF ∧
    (toCirc n (build n Q).2 (build n Q).1).InLt n ∧ (toCirc n (build n Q).2 (build n Q).1).size = Gs n Q := by
  obtain ⟨e, lh, nh, vh⟩ := build_hits n Q
  have hne : (mapS n (mapJJ n (vlists n Q) []).1 (mapJJ n (vlists n Q) []).2).1.2 ++
      (t3 n (mapS n (mapJJ n (vlists n Q) []).1 (mapJJ n (vlists n Q) []).2).1.1
        (mapS n (mapJJ n (vlists n Q) []).1 (mapJJ n (vlists n Q) []).2).2).1.toList ≠ [] := by
    intro h0
    have h1 := vh (fun _ => true)
    rw [h0] at h1
    have h2 : sem n Q (fun _ => true) = true := (hsem _).mpr ⟨0, 1, by omega, by omega, by omega, rfl, rfl⟩
    rw [h2] at h1
    simp at h1
  obtain ⟨ej, lj, vj⟩ := join_spec n hne lh
  have hb : build n Q = join n _ _ := rfl
  rw [hb]
  obtain ⟨c1, c2, c3, c4⟩ := toCirc_spec ((e.trans ej).sc trivial) lj
  have hP : (fun x => wv n x (join n _ _).2 (join n _ _).1 = true) = thr2P n :=
    funext fun x => propext (by rw [vj x, vh x]; exact hsem x)
  rw [hP] at c1
  refine ⟨c1, c2, c3, ?_⟩
  rw [c4, (e.trans ej).len, nh]
  simp [Gs]

end T2Build
