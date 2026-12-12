import Circuits.Upper2
namespace Thr2

def mkCirc (defn : Nat → Gate) (k t : Nat) : Circ := { ids := List.range k, defn := defn, out := .gate t }

/-- Dropping the last (exposed-but-unused) gate o = k gives a plain circuit for thr2 of size k. -/
theorem feasible_of_good_drop {N k : Nat} {defn : Nat → Gate} {t o : Nat} (hg : GoodK N (k + 1) defn t o)
    (hok : o = k) (htk : t < k) : Feasible N k := by
  have hsat : ∀ x v, (mkCirc defn k t).Sat x v ↔ SatK defn k x v := by
    intro x v
    unfold Circ.Sat SatK mkCirc
    simp [List.mem_range]
  have hsat1 : ∀ x v, SatK defn (k + 1) x v → SatK defn k x v := fun x v h m hm => h m (by omega)
  refine ⟨mkCirc defn k t, ⟨⟨List.nodup_range, fun m => m, ?_, ?_⟩, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro id hid m hm
    have hid' : id < k := by simpa [mkCirc, List.mem_range] using hid
    have := hg.topo id (by omega) m hm
    exact ⟨by simp [mkCirc, List.mem_range]; omega, this⟩
  · intro m hm
    simp [mkCirc] at hm
    simp [mkCirc, List.mem_range]; omega
  · intro x
    obtain ⟨⟨v, hv⟩, hu⟩ := hg.sem x
    constructor
    · exact ⟨v, (hsat x v).mpr (hsat1 x v hv)⟩
    · intro v' hv'
      have hv'' := (hsat x v').mp hv'
      let v2 : Nat → Bool := fun m => if m = k then evalG x v' (defn k) else v' m
      have hv2old : ∀ m, m < k → v2 m = v' m := by
        intro m hm
        have : m ≠ k := by omega
        simp [v2, this]
      have hS : SatK defn (k + 1) x v2 := by
        intro m hm
        by_cases hmk : m < k
        · rw [hv2old m hmk, hv'' m hmk]
          apply evalG_congr
          intro j hj
          have := hg.topo m (by omega) j hj
          rw [hv2old j (by omega)]
        · have : m = k := by omega
          subst this
          simp only [v2, ite_true]
          apply evalG_congr
          intro j hj
          have := hg.topo m (by omega) j hj
          have h2 : j ≠ m := by omega
          simp [v2, h2]
      have := (hu v2 hS).1
      have h3 : v2 t = v' t := hv2old t htk
      show evalW x v' (mkCirc defn k t).out = true ↔ thr2P N x
      simp only [mkCirc, evalW]
      rw [← h3]; exact this
  · intro m hm
    have hm' : m < k := by simpa [mkCirc, List.mem_range] using hm
    exact hg.zf m (by omega)
  · intro h
    simp [mkCirc] at h
  · intro m hm i hi
    have hm' : m < k := by simpa [mkCirc, List.mem_range] using hm
    exact hg.inl m (by omega) i hi
  · intro m hm
    simp [mkCirc] at hm
  · simp [Circ.size, mkCirc]
end Thr2
