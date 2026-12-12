import Circuits.Defs
namespace Thr2

/-! Part 2: fixing input i to 0 and relabelling the remaining inputs. -/
def tau (i m : Nat) : Nat := if m < i then m else m - 1

def W.relabel (o : W) (i : Nat) : W :=
  match o with
  | .inp m => if m = i then .zero else .inp (tau i m)
  | o => o

def Gate.relabel (g : Gate) (i : Nat) : Gate := { g with l := g.l.relabel i, r := g.r.relabel i }

def Circ.restrict (C : Circ) (i : Nat) : Circ :=
  { ids := C.ids, defn := fun m => (C.defn m).relabel i, out := C.out.relabel i }

def ext (i : Nat) (y : Nat → Bool) : Nat → Bool := fun m => if m = i then false else y (tau i m)

theorem evalW_relabel (y v : Nat → Bool) (i : Nat) (o : W) :
    evalW y v (o.relabel i) = evalW (ext i y) v o := by
  cases o with
  | inp m => by_cases h : m = i <;> simp [W.relabel, evalW, ext, h]
  | gate k => simp [W.relabel, evalW]
  | zero => simp [W.relabel, evalW]

theorem evalG_relabel (y v : Nat → Bool) (i : Nat) (g : Gate) :
    evalG y v (g.relabel i) = evalG (ext i y) v g := by
  unfold evalG Gate.relabel
  simp only [evalW_relabel]

theorem relabel_eq_gate (o : W) (i m : Nat) : o.relabel i = .gate m ↔ o = .gate m := by
  cases o with
  | inp m' => by_cases hm : m' = i <;> simp [W.relabel, hm]
  | gate k => simp [W.relabel]
  | zero => simp [W.relabel]

theorem relabel_reads_gate (g : Gate) (i m : Nat) : (g.relabel i).reads (.gate m) ↔ g.reads (.gate m) := by
  simp [Gate.reads, Gate.relabel, relabel_eq_gate]

def sig (i a : Nat) : Nat := if a < i then a else a + 1

theorem tau_lt (i a n : Nat) (ha : a < n + 1) (hai : a ≠ i) (hi : i < n + 1) : tau i a < n := by
  unfold tau; split <;> omega

theorem tau_inj (i a b : Nat) (hai : a ≠ i) (hbi : b ≠ i) (hab : a ≠ b) : tau i a ≠ tau i b := by
  unfold tau; split <;> split <;> omega

theorem sig_lt (i a n : Nat) (ha : a < n) (hi : i < n + 1) : sig i a < n + 1 := by
  unfold sig; split <;> omega

theorem sig_ne (i a : Nat) : sig i a ≠ i := by
  unfold sig; split <;> omega

theorem tau_sig (i a : Nat) : tau i (sig i a) = a := by
  by_cases h : a < i
  · simp [tau, sig, h]
  · have : ¬ (a + 1 < i) := by omega
    simp [tau, sig, h, this]

theorem sig_inj (i a b : Nat) (hab : a ≠ b) : sig i a ≠ sig i b := by
  unfold sig; split <;> split <;> omega

theorem thr2P_ext (n i : Nat) (hi : i < n + 1) (y : Nat → Bool) : thr2P (n + 1) (ext i y) ↔ thr2P n y := by
  unfold thr2P
  constructor
  · rintro ⟨a, b, ha, hb, hab, hxa, hxb⟩
    have hai : a ≠ i := by intro h; subst h; simp [ext] at hxa
    have hbi : b ≠ i := by intro h; subst h; simp [ext] at hxb
    exact ⟨tau i a, tau i b, tau_lt i a n ha hai hi, tau_lt i b n hb hbi hi, tau_inj i a b hai hbi hab,
      by simpa [ext, hai] using hxa, by simpa [ext, hbi] using hxb⟩
  · rintro ⟨a, b, ha, hb, hab, hya, hyb⟩
    refine ⟨sig i a, sig i b, sig_lt i a n ha hi, sig_lt i b n hb hi, sig_inj i a b hab, ?_, ?_⟩
    · simp [ext, sig_ne, tau_sig, hya]
    · simp [ext, sig_ne, tau_sig, hyb]

theorem restrict_computes (C : Circ) (n i : Nat) (hi : i < n + 1) (hC : C.Computes (thr2P (n + 1))) :
    (C.restrict i).Computes (thr2P n) := by
  obtain ⟨⟨hnd, rk, hrk, hout⟩, hx⟩ := hC
  have hsat : ∀ y v, (C.restrict i).Sat y v ↔ C.Sat (ext i y) v := by
    intro y v
    unfold Circ.Sat Circ.restrict
    simp only [evalG_relabel]
  refine ⟨⟨hnd, rk, ?_, ?_⟩, ?_⟩
  · intro id hid m hm
    exact hrk id hid m ((relabel_reads_gate _ i m).mp hm)
  · intro m hm
    exact hout m ((relabel_eq_gate C.out i m).mp hm)
  · intro y
    obtain ⟨⟨v, hv⟩, hu⟩ := hx (ext i y)
    refine ⟨⟨v, (hsat y v).mpr hv⟩, ?_⟩
    intro v' hv'
    have := hu v' ((hsat y v').mp hv')
    show evalW y v' (C.out.relabel i) = true ↔ thr2P n y
    rw [evalW_relabel, this, thr2P_ext n i hi y]
end Thr2
