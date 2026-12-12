import Bound.Amo
namespace Amo

deriving instance DecidableEq for Lit

abbrev Val := Nat → Bool
def neg (i : Nat) : Lit := ⟨i, false⟩
def opp (l : Lit) : Lit := ⟨l.v, !l.pos⟩
def Holds (a : Val) (l : Lit) : Prop := a l.v = l.pos
def Hit (a : Val) (c : Clause) : Prop := ∃ l ∈ c, Holds a l
def Sat (a : Val) (f : CNF) : Prop := ∀ c ∈ f, Hit a c

@[simp] theorem holds_neg {a i} : Holds a (neg i) ↔ a i = false := Iff.rfl
@[simp] theorem holds_opp {a l} : Holds a (opp l) ↔ ¬ Holds a l := by
  unfold Holds opp
  cases l.pos <;> cases a l.v <;> simp

theorem sat_iff {a f} : Sat a f ↔ CNF.eval a f = true := by
  simp only [CNF.eval, Clause.eval, List.all_eq_true, List.any_eq_true, Sat, Hit]
  have h (l : Lit) : Holds a l ↔ Lit.eval a l = true := by
    cases l with | mk v p => cases p <;> simp [Holds, Lit.eval]
  simp only [h]

/-- Inputs are a list of distinct variable numbers. Other numbers are auxiliary. -/
structure PEncoding (X : List Nat) (f : CNF) : Prop where
  nd : X.Nodup
  one : ∀ i ∈ X, ∃ a, Sat a f ∧ a i = true
  amo : ∀ a, Sat a f → ∀ i ∈ X, ∀ j ∈ X, a i = true → a j = true → i = j

def Minimum (X : List Nat) (f : CNF) : Prop :=
  ∀ g, PEncoding X g → f.length ≤ g.length

def Prime (X : List Nat) (f : CNF) : Prop :=
  ∀ (s t : CNF) (u w : Clause) (l : Lit), f = s ++ (u ++ l :: w) :: t →
    ¬ PEncoding X (s ++ (u ++ w) :: t)

def Q (f : CNF) (i : Nat) := f.filter fun c => decide (neg i ∈ c)
@[simp] theorem mem_Q {c f i} : c ∈ Q f i ↔ c ∈ f ∧ neg i ∈ c := by simp [Q]

def other (i : Nat) (c : Clause) : Lit :=
  match c with
  | [a,b] => if a = neg i then b else a
  | _ => neg i

def L (f : CNF) (i : Nat) := (Q f i).map (other i)
def BinaryAt (i : Nat) (c : Clause) (l : Lit) :=
  c = [neg i,l] ∨ c = [l,neg i]

theorem BinaryAt.mem {i c l} (h : BinaryAt i c l) {r : Lit} : r ∈ c ↔ r = neg i ∨ r = l := by
  rcases h with rfl | rfl <;> simp [or_comm]

structure Regular (X : List Nat) (f : CNF) : Prop where
  two : ∀ i ∈ X, (Q f i).length = 2
  aux : ∀ i ∈ X, ∀ c ∈ Q f i, ∃ l, BinaryAt i c l ∧ l.v ∉ X

theorem enc_p {n} (e : Enc n) : PEncoding (List.range n) e.cls := by
  refine ⟨List.nodup_range, ?_, ?_⟩
  · intro i hi
    let x := fun j => decide (j = i)
    have hx : AMO n x := by
      intro j k _ _ hj hk
      exact (of_decide_eq_true hj).trans (of_decide_eq_true hk).symm
    obtain ⟨y, hy⟩ := e.complete x hx
    exact ⟨_, sat_iff.mpr hy, by simp [comb, List.mem_range.mp hi, x]⟩
  · intro a h i hi j hj ai aj
    have hc : comb n a a = a := by funext k; simp [comb]
    exact e.sound a a (by rw [hc]; exact sat_iff.mp h) i j (List.mem_range.mp hi) (List.mem_range.mp hj) ai aj

theorem least_cost {α : Type} (cost : α → Nat) (P : α → Prop) (x : α) (hx : P x) :
    ∃ y, P y ∧ ∀ z, P z → cost y ≤ cost z := by
  suffices ∀ n, ∀ u, P u → cost u = n → ∃ y, P y ∧ ∀ z, P z → cost y ≤ cost z from
    this _ x hx rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro u hu eq
    by_cases h : ∃ z, P z ∧ cost z < n
    · obtain ⟨z,hz,lt⟩ := h
      exact ih _ lt z hz rfl
    exact ⟨u, hu, fun z hz => eq ▸ Nat.le_of_not_gt fun lt => h ⟨z,hz,lt⟩⟩

def weight (f : CNF) := (f.map List.length).sum

theorem minimum_prime {X f} (p : PEncoding X f) :
    ∃ g, PEncoding X g ∧ Minimum X g ∧ Prime X g ∧ g.length ≤ f.length := by
  obtain ⟨g,pg,mg⟩ := least_cost List.length (PEncoding X) f p
  obtain ⟨d,⟨pd,md⟩,hd⟩ := least_cost weight (fun h => PEncoding X h ∧ Minimum X h)
    g ⟨pg,mg⟩
  refine ⟨d,pd,md,?_,md f p⟩
  intro s t u w l he pp
  subst d
  have hm : Minimum X (s ++ (u ++ w) :: t) := by
    intro z hz
    simpa using md z hz
  have := hd _ ⟨pp,hm⟩
  simp [weight] at this
  omega

theorem trim_cnf (f : CNF) :
    ∃ g : CNF, g.Nodup ∧ g.length ≤ f.length ∧ ∀ c, c ∈ g ↔ c ∈ f := by
  induction f with
  | nil => exact ⟨[],by simp⟩
  | cons c f ih =>
    obtain ⟨g,nd,le,hg⟩ := ih
    by_cases hc : c ∈ g
    · refine ⟨g,nd,by simp; omega,?_⟩
      intro d
      rw [List.mem_cons, ← hg]
      exact ⟨Or.inr, fun h => h.elim (fun e => e.symm ▸ hc) id⟩
    exact ⟨c::g,List.nodup_cons.mpr ⟨hc,nd⟩,by simpa,fun d => by simp [hg]⟩

theorem enc_nodup {n} (e : Enc n) :
    ∃ f, PEncoding (List.range n) f ∧ f.Nodup ∧ f.length ≤ e.cls.length := by
  obtain ⟨f,nd,le,h⟩ := trim_cnf e.cls
  have p := enc_p e
  refine ⟨f,⟨p.nd,?_,?_⟩,nd,le⟩
  · simpa only [Sat,h] using p.one
  · simpa only [Sat,h] using p.amo

#print axioms enc_p
#print axioms enc_nodup
#print axioms minimum_prime
end Amo
