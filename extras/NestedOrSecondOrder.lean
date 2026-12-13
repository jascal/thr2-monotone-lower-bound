import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Bound.T2Build10
import Bound.T2Build11
import Bound.T2NestedOrBounds
import Bound.T2Nested6
/-! Three terms of the gate count of the nested family, with and without the one-gate OR step (needs Mathlib).

    `NcO ch n f` (`Bound/T2NestedOr.lean`) is the exact gate count of the nested threshold-2 circuit for the
    choice table `ch` on `n` inputs with the one-gate OR step (`f`: with OR output); `Nc` (`Bound/T2Nested3.lean`)
    is the count without that step, and `NcO ch n f ≤ Nc ch n f` (`NcO_le_Nc`).  Write x = n/2.

    Floors, for EVERY choice table, every n and both flags:
      `nestedO_floor`   : 2n + sqrt(2n) + 3 x^(1/3) - 13 + [f]  ≤  NcO ch n f
      `nestedO_floor3s` : 2n + sqrt(2n) + 3 x^(1/3) + 3 x^(5/18) - 24 x^(2/9) - 112 x^(1/6) - 50434 + [f]  ≤  NcO ch n f
    Tables:
      `nested_sharp`  (n ≥ 1458, the two-level table of `Bound/T2Nested5.lean`):
          Nc ch n false ≤ 2n + sqrt(2n) + 3 x^(1/3) + 372 x^(5/18)
      `nested_sharp3` (n ≥ 1458000000, the three-level table of `Bound/T2Nested6.lean`):
          Nc ch n false ≤ 2n + sqrt(2n) + 3 x^(1/3) + 3 x^(5/18) + 1192 x^(7/27)
    `nestedO_second_order`, `nestedO_three_terms`: both sides together, for both counts.  So the minimum over all
    choice tables of either count is
        2n + sqrt(2n) + 3 (n/2)^(1/3) + 3 (n/2)^(5/18) + O(n^(7/27)),
    where 3 (n/2)^(1/3) = 2.381 n^(1/3), against 3 n^(1/3) for the paper's gate lists `G n Q` (`FamilyFloor.lean`,
    `SharpUpper.lean`).  The one-gate OR step changes none of these three terms.  The term of order n^(7/27) is
    bounded above only (from below the error is -24 x^(2/9) - 112 x^(1/6) - 50434).

    These are statements about the count of this construction, not about circuits in general.

    Floor, in words.  Every block of the family is a threshold-2 circuit, also with OR output
    (`t2_nestedO_flag`), so it has at least 2l + sqrt(2l + 9/4) - 11/2 gates (`thr2_feasible_sq`); this is used
    for the parts.  A multipartite step on m wires with used part sizes l_1..l_r (m ≤ sum over pairs of l_i l_j)
    then costs at least 2m + sum l_i + sum sqrt(2 l_i) - 13 + [f], and the analytic core `nested_core` gives
    sum l_i + sum sqrt(2 l_i) ≥ sqrt(2m) + 3 (m/2)^(1/3).  A grid step is the case of two parts, a peel step
    adds 3 to the block below it (with its OR), a chain has 3m - 5 gates.  For the next term the parts are also
    charged the floor just proved (`gx`), and `nested_core3s` bounds the surplus by a tangent argument at part
    size 2d, d = sum l_i - sqrt(2m), with the polynomial inequality `theta_poly`.

    Parts copied from other files of this folder (the Mathlib build writes no olean, so nothing here can be
    imported): `pointwise`, `filter_sum`, `lsum`, `tri`, `cap_used`, `cast_*` from `FamilyFloor.lean`;
    `isqrt_real`, `bracket_le`, `choice_gen`, `inner_choice` from `NestedSeparation.lean`. -/
namespace T2OrSecond
open T2Build Thr2 Thr2Bound

/-! ### Part 1: analytic core -/

theorem pointwise (c m : ℝ) (hc : 0 ≤ c) (hm : 0 ≤ m) :
    3 * c * m - c ^ 3 * m ^ 2 ≤ 2 * Real.sqrt m := by
  have hu : 0 ≤ Real.sqrt m := Real.sqrt_nonneg m
  have hsq : Real.sqrt m ^ 2 = m := Real.sq_sqrt hm
  generalize Real.sqrt m = u at hu hsq
  subst hsq
  have h : 0 ≤ u * ((c * u - 1) ^ 2 * (c * u + 2)) :=
    mul_nonneg hu (mul_nonneg (sq_nonneg _) (by positivity))
  nlinarith [h]

theorem sqrt_two_mul (m : ℝ) : Real.sqrt (2 * m) = 2 * Real.sqrt (m / 2) := by
  have e : 2 * m = 2 ^ 2 * (m / 2) := by ring
  rw [e, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]

theorem pointwise2 (c m : ℝ) (hc : 0 ≤ c) (hm : 0 ≤ m) :
    3 / 2 * c * m - c ^ 3 / 4 * m ^ 2 ≤ Real.sqrt (2 * m) := by
  have h := pointwise c (m / 2) hc (by linarith)
  rw [sqrt_two_mul m]
  have e : 3 * c * (m / 2) - c ^ 3 * (m / 2) ^ 2 = 3 / 2 * c * m - c ^ 3 / 4 * m ^ 2 := by ring
  linarith

theorem sum_pointwise2 (c : ℝ) (hc : 0 ≤ c) : ∀ ms : List ℝ, (∀ m ∈ ms, 0 ≤ m) →
    3 / 2 * c * ms.sum - c ^ 3 / 4 * (ms.map (fun m => m ^ 2)).sum
      ≤ (ms.map (fun m => Real.sqrt (2 * m))).sum
  | [], _ => by simp
  | a :: l, h => by
    have ih := sum_pointwise2 c hc l (fun m hm => h m (List.mem_cons_of_mem _ hm))
    have ha := pointwise2 c a hc (h a List.mem_cons_self)
    simp only [List.sum_cons, List.map_cons]
    nlinarith [ih, ha]

theorem sum_sqrt_nonneg : ∀ ms : List ℝ, 0 ≤ (ms.map (fun m => Real.sqrt (2 * m))).sum
  | [] => by simp
  | a :: l => by
    have := sum_sqrt_nonneg l
    have := Real.sqrt_nonneg (2 * a)
    simp only [List.sum_cons, List.map_cons]
    linarith

theorem list_sum_nonneg : ∀ ms : List ℝ, (∀ m ∈ ms, 0 ≤ m) → 0 ≤ ms.sum
  | [], _ => by simp
  | a :: l, h => by
    have := list_sum_nonneg l (fun m hm => h m (List.mem_cons_of_mem _ hm))
    have := h a List.mem_cons_self
    simp only [List.sum_cons]
    linarith

/-- **Analytic core.** If nonnegative reals m_1..m_r satisfy 2n + sum m_k² ≤ (sum m_k)² (n ≤ sum over pairs of
    m_k m_l), then sum m_k + sum sqrt(2 m_k) ≥ sqrt(2n) + 3 (n/2)^(1/3). -/
theorem nested_core (n : ℝ) (hn : 0 < n) (ms : List ℝ) (hpos : ∀ m ∈ ms, 0 ≤ m)
    (hcap : 2 * n + (ms.map (fun m => m ^ 2)).sum ≤ ms.sum ^ 2) :
    Real.sqrt (2 * n) + 3 * (n / 2) ^ (1 / 3 : ℝ) ≤ ms.sum + (ms.map (fun m => Real.sqrt (2 * m))).sum := by
  have hN0 : 0 < Real.sqrt (2 * n) := Real.sqrt_pos.mpr (by linarith)
  have hN2 : Real.sqrt (2 * n) ^ 2 = 2 * n := Real.sq_sqrt (by linarith)
  have hn2 : (0 : ℝ) < n / 2 := by linarith
  have ht0 : 0 < (n / 2) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hn2 _
  have ht3 : ((n / 2) ^ (1 / 3 : ℝ)) ^ 3 = n / 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn2.le]; norm_num
  generalize Real.sqrt (2 * n) = N at hN0 hN2 ⊢
  generalize (n / 2) ^ (1 / 3 : ℝ) = t at ht0 ht3 ⊢
  have hV0 := list_sum_nonneg ms hpos
  have hT0 := sum_sqrt_nonneg ms
  have hS0 : 0 ≤ (ms.map (fun m => m ^ 2)).sum := by
    have : ∀ l : List ℝ, 0 ≤ (l.map (fun m => m ^ 2)).sum := by
      intro l
      induction l with
      | nil => simp
      | cons a l ih => simp only [List.sum_cons, List.map_cons]; nlinarith [sq_nonneg a]
    exact this ms
  -- c = 2 t / N:  c N = 2 t,  c^3 N = 2
  obtain ⟨c, hc0, hcN, hc3⟩ : ∃ c : ℝ, 0 < c ∧ c * N = 2 * t ∧ c ^ 3 * N = 2 := by
    refine ⟨2 * t / N, div_pos (by linarith) hN0, by field_simp, ?_⟩
    have hNne : N ≠ 0 := ne_of_gt hN0
    field_simp
    nlinarith [ht3, hN2]
  have hsum := sum_pointwise2 c hc0.le ms hpos
  generalize ms.sum = V at hV0 hcap hsum ⊢
  generalize (ms.map (fun m => Real.sqrt (2 * m))).sum = T at hT0 hsum ⊢
  generalize (ms.map (fun m => m ^ 2)).sum = S at hS0 hcap hsum
  have hVN : N ≤ V := by
    by_contra hlt
    have hlt' : V < N := lt_of_not_ge hlt
    nlinarith
  have hc3pos : 0 < c ^ 3 := by positivity
  have hT : 3 / 2 * c * V - c ^ 3 / 4 * (V ^ 2 - N ^ 2) ≤ T := by nlinarith
  have h3t : 3 * t = 3 / 2 * (c * N) := by rw [hcN]; ring
  rw [h3t]
  by_cases hcase : c ^ 2 * (V - N) ≤ 6
  · have h1 : 0 ≤ c * (V - N) / 4 * (6 - c ^ 2 * (V - N)) :=
      mul_nonneg (div_nonneg (mul_nonneg hc0.le (by linarith)) (by norm_num)) (by linarith)
    have e : 3 / 2 * c * V - c ^ 3 / 4 * (V ^ 2 - N ^ 2) - 3 / 2 * (c * N) + (V - N) * (c ^ 3 * N / 2)
        = c * (V - N) / 4 * (6 - c ^ 2 * (V - N)) := by ring
    rw [hc3] at e
    linarith
  · have hgt : 6 < c ^ 2 * (V - N) := lt_of_not_ge hcase
    have h32 : c ^ 2 * (3 / 2 * (c * N)) = 3 := by
      have : c ^ 2 * (3 / 2 * (c * N)) = 3 / 2 * (c ^ 3 * N) := by ring
      rw [this, hc3]; ring
    have hc2 : 0 < c ^ 2 := by positivity
    have : 3 / 2 * (c * N) ≤ V - N := by
      by_contra hh
      have hh' : V - N < 3 / 2 * (c * N) := lt_of_not_ge hh
      have := mul_lt_mul_of_pos_left hh' hc2
      linarith
    linarith

/-! ### Part 2: links to the count -/

theorem cast_sum : ∀ F : List ℕ, (F.map (fun m : ℕ => (m : ℝ))).sum = ((F.sum : ℕ) : ℝ)
  | [] => by simp
  | a :: l => by simp only [List.sum_cons, List.map_cons]; rw [cast_sum l]; push_cast; ring

theorem cast_sq_sum : ∀ F : List ℕ,
    ((F.map (fun m : ℕ => (m : ℝ))).map (fun m => m ^ 2)).sum = (((F.map (fun m => m ^ 2)).sum : ℕ) : ℝ)
  | [] => by simp
  | a :: l => by simp only [List.sum_cons, List.map_cons]; rw [cast_sq_sum l]; push_cast; ring

theorem cast_nonneg' (F : List ℕ) : ∀ m ∈ F.map (fun m : ℕ => (m : ℝ)), 0 ≤ m := by
  intro m hm
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hm
  exact Nat.cast_nonneg a

theorem filter_sum (g : ℕ → ℕ) (hg : g 0 = 0) : ∀ l : List ℕ,
    ((l.filter (fun m => decide (0 < m))).map g).sum = (l.map g).sum
  | [] => rfl
  | a :: l => by
    have ih := filter_sum g hg l
    by_cases h : 0 < a
    · rw [List.filter_cons_of_pos (by simpa using h)]
      simp only [List.map_cons, List.sum_cons, ih]
    · have h0 : a = 0 := by omega
      subst h0
      rw [List.filter_cons_of_neg (by simp)]
      simp only [List.map_cons, List.sum_cons, ih, hg]; omega

theorem lsum (u g : ℕ → ℕ) : ∀ p, (((List.range p).map u).map g).sum = ∑ k ∈ Finset.range p, g (u k)
  | 0 => by simp
  | p + 1 => by
    rw [List.range_succ, List.map_append, List.map_append, List.sum_append, Finset.sum_range_succ, lsum u g p]
    simp

theorem tri (u : ℕ → ℕ) : ∀ p, 2 * (∑ l ∈ Finset.range p, ∑ k ∈ Finset.range l, u k * u l)
      + ∑ k ∈ Finset.range p, u k ^ 2 = (∑ k ∈ Finset.range p, u k) ^ 2
  | 0 => by simp
  | p + 1 => by
    have ih := tri u p
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ← Finset.sum_mul]
    nlinarith [ih]

/-- the n inputs are distinct edges between used vertices of distinct parts -/
theorem cap_used (n : ℕ) (Q : List ℕ) (hcap : n ≤ cap Q) :
    2 * n + ∑ k ∈ Finset.range Q.length, usedK n Q k ^ 2 ≤ (∑ k ∈ Finset.range Q.length, usedK n Q k) ^ 2 := by
  rw [← tri]
  have hinj : n ≤ ∑ l ∈ Finset.range Q.length, ∑ k ∈ Finset.range l, usedK n Q k * usedK n Q l := by
    have hc : ((Finset.range Q.length).sigma (fun l => (Finset.range l).sigma
        (fun k => Finset.range (usedK n Q k) ×ˢ Finset.range (usedK n Q l)))).card
        = ∑ l ∈ Finset.range Q.length, ∑ k ∈ Finset.range l, usedK n Q k * usedK n Q l := by
      simp [Finset.card_sigma, Finset.card_product]
    rw [← hc]
    have hspec := ends_spec n Q hcap
    have key : (Finset.range n).card ≤ _ := Finset.card_le_card_of_injOn
      (t := (Finset.range Q.length).sigma (fun l => (Finset.range l).sigma
        (fun k => Finset.range (usedK n Q k) ×ˢ Finset.range (usedK n Q l))))
      (fun t => (⟨(ends Q t).2.2.1, ⟨(ends Q t).1, ((ends Q t).2.1, (ends Q t).2.2.2)⟩⟩ :
        (_ : ℕ) × (_ : ℕ) × (ℕ × ℕ))) ?_ ?_
    · simpa using key
    · intro t ht
      have ht' : t < n := by simpa using ht
      obtain ⟨h1, h2, _, _⟩ := hspec.1 t ht'
      have hi : (ends Q t).2.1 < usedK n Q (ends Q t).1 :=
        (used_iff n Q hcap _ _).mp ⟨t, ht', (incE_iff _ _ _ _).mpr (Or.inl ⟨rfl, rfl⟩)⟩
      have hj : (ends Q t).2.2.2 < usedK n Q (ends Q t).2.2.1 :=
        (used_iff n Q hcap _ _).mp ⟨t, ht', (incE_iff _ _ _ _).mpr (Or.inr ⟨rfl, rfl⟩)⟩
      apply Finset.mem_coe.mpr
      exact Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr h2, Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr h1,
        Finset.mem_product.mpr ⟨Finset.mem_range.mpr hi, Finset.mem_range.mpr hj⟩⟩⟩
    · intro t ht t' ht' e
      have h1 : t < n := by simpa using ht
      have h2 : t' < n := by simpa using ht'
      simp only [Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq] at e
      obtain ⟨e1, e2, e3, e4⟩ := e
      exact hspec.2 t t' h1 h2 e2 e3 e1 e4
  omega

/-- the used part sizes of a multipartite step satisfy the hypothesis of the analytic core -/
theorem cap_lengths (m : ℕ) (Q : List ℕ) (hcap : m ≤ cap Q) :
    2 * m + (((vlists m Q).map List.length).map (fun l => l ^ 2)).sum
      ≤ ((vlists m Q).map List.length).sum ^ 2 := by
  rw [vlists_lengths m Q hcap]
  have hsum : ((usedList m Q).filter (fun l => decide (0 < l))).sum
      = ∑ k ∈ Finset.range Q.length, usedK m Q k := by
    have := filter_sum id rfl (usedList m Q)
    simp only [List.map_id] at this
    rw [this]
    have := lsum (usedK m Q) id Q.length
    simpa [usedList] using this
  have hsq : (((usedList m Q).filter (fun l => decide (0 < l))).map (fun l => l ^ 2)).sum
      = ∑ k ∈ Finset.range Q.length, usedK m Q k ^ 2 := by
    rw [filter_sum (fun l => l ^ 2) rfl (usedList m Q)]
    exact lsum (usedK m Q) (fun l => l ^ 2) Q.length
  rw [hsum, hsq]
  exact cap_used m Q hcap

/-- every block is a threshold-2 circuit: the general lower bound, for either flag -/
theorem part_floor (ch : ℕ → Bool → Choice) (l : ℕ) (g : Bool) :
    2 * (l : ℝ) + Real.sqrt (2 * (l : ℝ))
      ≤ (NcO ch l g : ℝ) + 5 + (((if 2 ≤ l then 1 else 0 : ℕ) : ℕ) : ℝ) := by
  have hN : (0 : ℝ) ≤ (NcO ch l g : ℝ) := Nat.cast_nonneg _
  rcases Nat.lt_or_ge l 3 with h | h
  · have hl : l = 0 ∨ l = 1 ∨ l = 2 := by omega
    rcases hl with rfl | rfl | rfl
    · simp; linarith
    · have : Real.sqrt (2 * ((1 : ℕ) : ℝ)) ≤ 2 := by
        rw [Real.sqrt_le_iff]; norm_num
      simp only [show ¬ (2 ≤ 1) by omega, ite_false]
      push_cast at this ⊢
      linarith
    · have : Real.sqrt (2 * ((2 : ℕ) : ℝ)) ≤ 2 := by
        rw [Real.sqrt_le_iff]; norm_num
      simp only [show (2 ≤ 2) by omega, ite_true]
      push_cast at this ⊢
      linarith
  · obtain ⟨h1, h2⟩ := NcO_lower_sq ch l g h
    generalize NcO ch l g = s at h1 h2 hN ⊢
    have hD : ((2 * s + 11 - 4 * l : ℕ) : ℝ) = 2 * (s : ℝ) + 11 - 4 * (l : ℝ) := by
      rw [Nat.cast_sub h1]; push_cast; ring
    have h2' : (8 * (l : ℝ) + 9) ≤ (2 * (s : ℝ) + 11 - 4 * (l : ℝ)) ^ 2 := by
      have := (Nat.cast_le (α := ℝ)).mpr h2
      rw [Nat.cast_mul, hD] at this
      push_cast at this
      nlinarith [this]
    have h1' : (0 : ℝ) ≤ 2 * (s : ℝ) + 11 - 4 * (l : ℝ) := by
      rw [← hD]; exact Nat.cast_nonneg _
    have hs : Real.sqrt (2 * (l : ℝ)) ≤ (2 * (s : ℝ) + 11 - 4 * (l : ℝ)) / 2 := by
      rw [Real.sqrt_le_iff]
      refine ⟨by linarith, ?_⟩
      nlinarith [h2']
    simp only [show (2 ≤ l) by omega, ite_true]
    push_cast
    linarith

theorem part_floor6 (ch : ℕ → Bool → Choice) (l : ℕ) (g : Bool) :
    2 * (l : ℝ) + Real.sqrt (2 * (l : ℝ)) ≤ (NcO ch l g : ℝ) + 6 := by
  have h := part_floor ch l g
  have : (((if 2 ≤ l then 1 else 0 : ℕ) : ℕ) : ℝ) ≤ 1 := by
    split <;> norm_num
  linarith

theorem sum_part (ch : ℕ → Bool → Choice) : ∀ F : List ℕ,
    2 * ((F.sum : ℕ) : ℝ) + ((F.map (fun m : ℕ => (m : ℝ))).map (fun m => Real.sqrt (2 * m))).sum
      ≤ (((F.map (fun l => NcO ch l true)).sum : ℕ) : ℝ) + 5 * (F.length : ℝ)
        + ((F.countP (fun l => decide (2 ≤ l)) : ℕ) : ℝ)
  | [] => by simp
  | a :: l => by
    have ih := sum_part ch l
    have ha := part_floor ch a true
    rw [List.countP_cons]
    simp only [List.sum_cons, List.map_cons, List.length_cons, Nat.cast_add, Nat.cast_one, decide_eq_true_eq]
    linarith

/-- the multipartite step in natural numbers -/
theorem multi_nat (cst : ℕ → ℕ) (m : ℕ) (Q : List ℕ) (f : Bool) (hcap : m ≤ cap Q) :
    2 * m + ((vlists m Q).map (fun Ls => cst Ls.length)).sum + 5 * (vlists m Q).length
      + (vlists m Q).countP (fun Ls => decide (2 ≤ Ls.length)) + f.toNat
      ≤ mcostO cst m Q f + ((vlists m Q).map List.length).sum + 13 := by
  have hJ := jcost_total m Q hcap
  have hc := List.countP_le_length (p := fun Ls : List (List ℕ) => decide (2 ≤ Ls.length)) (l := vlists m Q)
  have hA := mcost_arith cst m Q false hcap
  have hB := mcost_arith cst m Q true hcap
  have e1 : (if false = true then min ((vlists m Q).length - 1) 2 else 0) = 0 := rfl
  have e2 : (if true = true then min ((vlists m Q).length - 1) 2 else 0) = min ((vlists m Q).length - 1) 2 := rfl
  rw [e1] at hA
  rw [e2] at hB
  unfold mcostO
  by_cases h3 : 3 ≤ (vlists m Q).length
  · rw [ite_eq_left h3] at hA hB
    cases f
    · rw [ite_eq_right (by simp)]
      simp only [Bool.toNat_false]
      omega
    · rw [ite_eq_left (by simpa using h3)]
      simp only [Bool.toNat_true]
      omega
  · rw [ite_eq_right h3] at hA hB
    rw [ite_eq_right (by simp [h3])]
    cases f
    · simp only [Bool.toNat_false]
      omega
    · simp only [Bool.toNat_true]
      omega

/-! ### Part 3: the floor for every choice table -/

/-- the floor -/
noncomputable def Fl (m : ℕ) : ℝ :=
  2 * (m : ℝ) + Real.sqrt (2 * (m : ℝ)) + 3 * ((m : ℝ) / 2) ^ (1 / 3 : ℝ) - 13

theorem cbrt_le (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ≤ b ^ 3) : a ^ (1 / 3 : ℝ) ≤ b := by
  have h0 : 0 ≤ a ^ (1 / 3 : ℝ) := Real.rpow_nonneg ha _
  have h3 : (a ^ (1 / 3 : ℝ)) ^ 3 = a := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha]; norm_num
  by_contra hc
  have hlt : b < a ^ (1 / 3 : ℝ) := lt_of_not_ge hc
  have := pow_lt_pow_left₀ hlt hb (by norm_num : (3 : ℕ) ≠ 0)
  linarith

/-- sqrt(2x) ≤ x/2 + 1 and 3 (x/2)^(1/3) ≤ x/2 + 2 -/
theorem root_bounds (x : ℝ) (hx : 0 ≤ x) :
    Real.sqrt (2 * x) ≤ x / 2 + 1 ∧ 3 * (x / 2) ^ (1 / 3 : ℝ) ≤ x / 2 + 2 := by
  constructor
  · rw [Real.sqrt_le_iff]
    refine ⟨by linarith, ?_⟩
    nlinarith [sq_nonneg (x / 2 - 1)]
  · have hx2 : (0 : ℝ) ≤ x / 2 := by linarith
    have h0 : 0 ≤ (x / 2) ^ (1 / 3 : ℝ) := Real.rpow_nonneg hx2 _
    have h3 : ((x / 2) ^ (1 / 3 : ℝ)) ^ 3 = x / 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx2]; norm_num
    generalize (x / 2) ^ (1 / 3 : ℝ) = u at h0 h3
    rw [← h3]
    nlinarith [mul_nonneg (sq_nonneg (u - 1)) (by linarith : (0 : ℝ) ≤ u + 2)]

theorem Fl_small (m : ℕ) (hm : m ≤ 2) : Fl m + 1 ≤ 0 := by
  have hmR : (m : ℝ) ≤ 2 := by exact_mod_cast hm
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  obtain ⟨h1, h2⟩ := root_bounds (m : ℝ) hm0
  unfold Fl
  linarith

/-- a chain (3m - 5 + [f] gates) is above the floor -/
theorem chain_floor (m : ℕ) (f : Bool) (hm : 2 ≤ m) : Fl m + (f.toNat : ℝ) ≤ ((3 * m - 5 + f.toNat : ℕ) : ℝ) := by
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  obtain ⟨h1, h2⟩ := root_bounds (m : ℝ) hm0
  have e : ((3 * m - 5 + f.toNat : ℕ) : ℝ) = 3 * (m : ℝ) - 5 + (f.toNat : ℝ) := by
    rw [Nat.cast_add, Nat.cast_sub (by omega)]; push_cast; ring
  rw [e]
  unfold Fl
  linarith

/-- the floor grows by at most 3 per wire from 3 wires on -/
theorem Fl_step (m : ℕ) (hm : 3 ≤ m) : Fl m ≤ Fl (m - 1) + 3 := by
  have hmR : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have e : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  unfold Fl
  rw [e]
  generalize (m : ℝ) = x at hmR
  -- square roots
  have hs0 : 0 ≤ Real.sqrt (2 * (x - 1)) := Real.sqrt_nonneg _
  have hs2 : Real.sqrt (2 * (x - 1)) ^ 2 = 2 * (x - 1) := Real.sq_sqrt (by linarith)
  have hsq : Real.sqrt (2 * x) ≤ Real.sqrt (2 * (x - 1)) + 1 / 2 := by
    generalize Real.sqrt (2 * (x - 1)) = s at hs0 hs2
    have hs : 2 ≤ s := by
      by_contra hc
      have : s < 2 := lt_of_not_ge hc
      nlinarith
    rw [Real.sqrt_le_iff]
    refine ⟨by linarith, ?_⟩
    nlinarith
  -- cube roots
  have hb : (0 : ℝ) ≤ (x - 1) / 2 := by linarith
  have hu0 : 0 ≤ ((x - 1) / 2) ^ (1 / 3 : ℝ) := Real.rpow_nonneg hb _
  have hu3 : (((x - 1) / 2) ^ (1 / 3 : ℝ)) ^ 3 = (x - 1) / 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hb]; norm_num
  have hcb : (x / 2) ^ (1 / 3 : ℝ) ≤ ((x - 1) / 2) ^ (1 / 3 : ℝ) + 1 / 6 := by
    generalize ((x - 1) / 2) ^ (1 / 3 : ℝ) = u at hu0 hu3
    have hu : 1 ≤ u := by
      by_contra hc
      have h1 : u < 1 := lt_of_not_ge hc
      have : u ^ 3 < 1 := by nlinarith [mul_nonneg hu0 hu0]
      linarith
    apply cbrt_le _ _ (by linarith) (by linarith)
    nlinarith
  linarith

/-- **Floor for the nested family with the one-gate OR step.** For every choice table, every size and both
    flags the gate count is at least 2m + sqrt(2m) + 3 (m/2)^(1/3) - 13 + [f]. -/
theorem nestedO_floor (ch : ℕ → Bool → Choice) : ∀ (m : ℕ) (f : Bool), Fl m + (f.toNat : ℝ) ≤ (NcO ch m f : ℝ) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro f
    have hf1 : (f.toNat : ℝ) ≤ 1 := by cases f <;> simp
    have hN0 : (0 : ℝ) ≤ (NcO ch m f : ℝ) := Nat.cast_nonneg _
    by_cases h2 : m ≤ 2
    · have := Fl_small m h2
      linarith
    · have hm3 : 3 ≤ m := by omega
      have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      rw [NcO_step ch m f (by omega)]
      cases hch : ch m f with
      | chain => exact chain_floor m f (by omega)
      | peel =>
        simp only [stepCostO]
        have h1 := ih (m - 1) (by omega) true
        have h2' := Fl_step m hm3
        have hd : (decide (2 ≤ m - 1)).toNat = 1 := by simp; omega
        rw [hd]
        push_cast
        simp only [Bool.toNat_true, Nat.cast_one] at h1
        linarith
      | grid k =>
        simp only [stepCostO]
        by_cases hg : gOK m k = true
        · rw [ite_eq_left hg]
          have hg' : 2 ≤ k ∧ k < m := by simpa [gOK] using hg
          obtain ⟨ha2, ham, hmk, _⟩ := ceil_facts m k hg'.1 hg'.2
          generalize (m + k - 1) / k = a at ha2 ham hmk ⊢
          have wa := part_floor6 ch a f
          have wk := part_floor6 ch k false
          have hmkR : (m : ℝ) ≤ (k : ℝ) * (a : ℝ) := by exact_mod_cast hmk
          have hcore := nested_core (m : ℝ) hmR [(a : ℝ), (k : ℝ)]
            (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> exact Nat.cast_nonneg _)
            (by simp; nlinarith)
          simp only [List.sum_cons, List.sum_nil, List.map_cons, List.map_nil, add_zero] at hcore
          have e : ((m - a + (m - k) + NcO ch a f + NcO ch k false + 1 : ℕ) : ℝ)
              = (m : ℝ) - a + ((m : ℝ) - k) + (NcO ch a f : ℝ) + (NcO ch k false : ℝ) + 1 := by
            rw [Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_sub (by omega),
              Nat.cast_sub (by omega)]
            push_cast; ring
          rw [e]
          unfold Fl
          linarith
        · rw [ite_eq_right hg]
          exact chain_floor m f (by omega)
      | multi Q =>
        simp only [stepCostO]
        by_cases hg : mOK m Q = true
        · rw [ite_eq_left hg]
          have hcap : m ≤ cap Q := (mOK_spec hg).1
          have hnat := multi_nat (fun j => NcO ch j true) m Q f hcap
          have hcl := cap_lengths m Q hcap
          have e1 : (vlists m Q).map (fun Ls => NcO ch Ls.length true)
              = ((vlists m Q).map List.length).map (fun l => NcO ch l true) := by
            rw [List.map_map]; rfl
          have e2 : (vlists m Q).countP (fun Ls => decide (2 ≤ Ls.length))
              = ((vlists m Q).map List.length).countP (fun l => decide (2 ≤ l)) := by
            rw [List.countP_map]; rfl
          have e3 : (vlists m Q).length = ((vlists m Q).map List.length).length := by simp
          rw [e1, e2, e3] at hnat
          generalize mcostO (fun j => NcO ch j true) m Q f = cost at hnat ⊢
          generalize (vlists m Q).map List.length = F at hnat hcl
          have hsp := sum_part ch F
          have hclR : 2 * (m : ℝ) + (((F.map (fun l => l ^ 2)).sum : ℕ) : ℝ) ≤ ((F.sum : ℕ) : ℝ) ^ 2 := by
            exact_mod_cast hcl
          have hcore := nested_core (m : ℝ) hmR (F.map (fun l : ℕ => (l : ℝ))) (cast_nonneg' F)
            (by rw [cast_sq_sum, cast_sum]; exact hclR)
          rw [cast_sum] at hcore
          have hnatR : 2 * (m : ℝ) + (((F.map (fun l => NcO ch l true)).sum : ℕ) : ℝ) + 5 * (F.length : ℝ)
              + ((F.countP (fun l => decide (2 ≤ l)) : ℕ) : ℝ) + (f.toNat : ℝ)
              ≤ (cost : ℝ) + ((F.sum : ℕ) : ℝ) + 13 := by exact_mod_cast hnat
          unfold Fl
          linarith
        · rw [ite_eq_right hg]
          exact chain_floor m f (by omega)

#print axioms nested_core
#print axioms nestedO_floor

/-! ### Part 4: a table that reaches the floor up to O(n^(5/18)) -/

/-- natural square roots against real bounds -/
theorem isqrt_real (m : ℕ) (b : ℝ) (hb : 0 ≤ b) (h : (m : ℝ) ≤ b ^ 2) : (isqrt m : ℝ) ≤ b := by
  have h1 : isqrt m * isqrt m ≤ m := (isqrt_spec m).1
  have h2 : ((isqrt m : ℕ) : ℝ) * (isqrt m : ℝ) ≤ (m : ℝ) := by exact_mod_cast h1
  by_contra hc
  have hlt : b < (isqrt m : ℝ) := lt_of_not_ge hc
  nlinarith [mul_self_lt_mul_self hb hlt]

/-- the lower-order bracket is at most 72 n^(1/4) for n ≥ 3 -/
theorem bracket_le (N x : ℝ) (hx : 0 < x) (hN : N = 8 * x ^ 6) (h3 : 3 ≤ N) :
    19 * x + 22 + 8 * (x + 2) * Real.sqrt (2 * x + 1) ≤ 72 * N ^ (1 / 4 : ℝ) := by
  have hN0 : 0 ≤ N := by linarith
  have hy0 : 0 ≤ N ^ (1 / 4 : ℝ) := Real.rpow_nonneg hN0 _
  have hy4 : (N ^ (1 / 4 : ℝ)) ^ 4 = N := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN0]
    norm_num
  generalize N ^ (1 / 4 : ℝ) = y at hy0 hy4 ⊢
  have hs0 : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
  have hs2 : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx.le
  generalize Real.sqrt x = s at hs0 hs2
  subst hs2
  -- s ≥ 0.92
  have hs : (0.92 : ℝ) ≤ s := by
    by_contra hc
    have hlt : s < 0.92 := lt_of_not_ge hc
    have h12 : s ^ 12 < (0.92 : ℝ) ^ 12 := pow_lt_pow_left₀ hlt hs0 (by norm_num)
    have e : (s ^ 2) ^ 6 = s ^ 12 := by ring
    norm_num at h12
    nlinarith
  -- y ≥ 1.68 s³
  have hy : 1.68 * s ^ 3 ≤ y := by
    by_contra hc
    have hlt : y < 1.68 * s ^ 3 := lt_of_not_ge hc
    have h4 : y ^ 4 < (1.68 * s ^ 3) ^ 4 := pow_lt_pow_left₀ hlt hy0 (by norm_num)
    have e : (1.68 * s ^ 3) ^ 4 = (1.68 : ℝ) ^ 4 * s ^ 12 := by ring
    have e2 : (s ^ 2) ^ 6 = s ^ 12 := by ring
    have hpos : 0 < s ^ 12 := by positivity
    rw [e, hy4, hN, e2] at h4
    norm_num at h4
    nlinarith
  -- sqrt(2x + 1) ≤ 1.415 s + 1
  have hw : Real.sqrt (2 * s ^ 2 + 1) ≤ 1.415 * s + 1 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    nlinarith [mul_nonneg hs0 hs0]
  have hw0 : 0 ≤ Real.sqrt (2 * s ^ 2 + 1) := Real.sqrt_nonneg _
  generalize Real.sqrt (2 * s ^ 2 + 1) = w at hw hw0 ⊢
  have ht : 0 ≤ s - 0.92 := by linarith
  have m1 : 8 * (s ^ 2 + 2) * w ≤ 8 * (s ^ 2 + 2) * (1.415 * s + 1) :=
    mul_le_mul_of_nonneg_left hw (by positivity)
  nlinarith [m1, hy, mul_nonneg ht ht, mul_nonneg (mul_nonneg ht ht) ht]

/-- the choice of p and q for a target A = sqrt(2 * size) and a real number of parts x -/
theorem choice_gen (A x : ℝ) (hA : 0 ≤ A) (hx : 0 < x) (p q : ℕ) (hp : p = ⌈x⌉₊ + 1)
    (hq : q = ⌈A / Real.sqrt ((p : ℝ) * ((p : ℝ) - 1))⌉₊) :
    A ^ 2 ≤ ((p : ℝ) * p - p) * ((q : ℝ) * q) ∧ (p : ℝ) ≤ x + 2 ∧ x + 1 ≤ (p : ℝ) ∧
    (p : ℝ) * q ≤ A + A / (2 * x) + p ∧ (q : ℝ) ≤ A / x + 1 ∧ A / (x + 2) ≤ (q : ℝ) := by
  have hc1 : x ≤ (⌈x⌉₊ : ℝ) := Nat.le_ceil x
  have hc2 : (⌈x⌉₊ : ℝ) < x + 1 := Nat.ceil_lt_add_one hx.le
  have hP : (p : ℝ) = (⌈x⌉₊ : ℝ) + 1 := by rw [hp]; push_cast; ring
  generalize (p : ℝ) = P at hP hq ⊢
  have hP1 : x + 1 ≤ P := by linarith
  have hP2 : P ≤ x + 2 := by linarith
  have hP0 : 0 ≤ P := by linarith
  have hy : 0 ≤ P * (P - 1) := by nlinarith
  have hr2 : Real.sqrt (P * (P - 1)) ^ 2 = P * (P - 1) := Real.sq_sqrt hy
  have hrx : P - 1 ≤ Real.sqrt (P * (P - 1)) := Real.le_sqrt_of_sq_le (by nlinarith)
  have hrP : Real.sqrt (P * (P - 1)) ≤ P := by
    rw [Real.sqrt_le_iff]
    exact ⟨hP0, by nlinarith⟩
  generalize Real.sqrt (P * (P - 1)) = r at hr2 hrx hrP hq
  have hr : 0 < r := by linarith
  have hAr0 : 0 ≤ A / r := div_nonneg hA hr.le
  have hq1 : A / r ≤ (q : ℝ) := by rw [hq]; exact Nat.le_ceil _
  have hq2 : (q : ℝ) < A / r + 1 := by rw [hq]; exact Nat.ceil_lt_add_one hAr0
  generalize (q : ℝ) = Q at hq1 hq2 ⊢
  have hQ0 : 0 ≤ Q := le_trans hAr0 hq1
  have hdiv : A / r ≤ A / x := div_le_div_of_nonneg_left hA hx (by linarith)
  have hdiv2 : A / (x + 2) ≤ A / r := div_le_div_of_nonneg_left hA hr (by linarith)
  have hAr : A ≤ Q * r := by
    have := (div_le_iff₀ hr).mp hq1
    linarith
  have hkey : 2 * x * P ≤ (2 * x + 1) * r := by
    by_contra hc
    have hlt : (2 * x + 1) * r < 2 * x * P := lt_of_not_ge hc
    have h2 : ((2 * x + 1) * r) ^ 2 < (2 * x * P) ^ 2 :=
      pow_lt_pow_left₀ hlt (by positivity) (by norm_num)
    have e1 : ((2 * x + 1) * r) ^ 2 = (2 * x + 1) ^ 2 * (P * (P - 1)) := by rw [mul_pow, hr2]
    rw [e1] at h2
    nlinarith [mul_nonneg hP0 (mul_nonneg (by linarith : (0 : ℝ) ≤ 4 * x + 1) (by linarith : (0 : ℝ) ≤ P - 1 - x)),
      mul_nonneg hP0 hx.le]
  have hPr : P / r ≤ (2 * x + 1) / (2 * x) := by
    rw [div_le_div_iff₀ hr (by positivity)]
    linarith
  have hPA : P * (A / r) ≤ A + A / (2 * x) := by
    have e1 : P * (A / r) = A * (P / r) := by ring
    have e2 : A + A / (2 * x) = A * ((2 * x + 1) / (2 * x)) := by
      field_simp
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left hPr hA
  refine ⟨?_, hP2, hP1, ?_, by linarith, by linarith⟩
  · have h1 : A ^ 2 ≤ (Q * r) ^ 2 := pow_le_pow_left₀ hA hAr 2
    have e : (P * P - P) * (Q * Q) = (Q * r) ^ 2 := by rw [mul_pow, hr2]; ring
    rw [e]
    exact h1
  · have := mul_le_mul_of_nonneg_left hq2.le hP0
    nlinarith [this, hPA]

/-- inner level: for m ≥ 8 wires there are p', q' with enough pairs, q' < m, and
    innerB p' q' ≤ sqrt(2m) + 3 m^(1/3) + 72 m^(1/4) + 2 -/
theorem inner_choice (m : ℕ) (hm : 8 ≤ m) :
    ∃ p q : ℕ, 2 * m ≤ (p * p - p) * (q * q) ∧ q < m ∧
      (innerB p q : ℝ) ≤ Real.sqrt (2 * (m : ℝ)) + 3 * (m : ℝ) ^ (1 / 3 : ℝ) + 72 * (m : ℝ) ^ (1 / 4 : ℝ) + 2 := by
  have hm8 : (8 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hn0 : (0 : ℝ) < (m : ℝ) / 8 := by linarith
  have hx : 0 < ((m : ℝ) / 8) ^ (1 / 6 : ℝ) := Real.rpow_pos_of_pos hn0 _
  have hx6 : (((m : ℝ) / 8) ^ (1 / 6 : ℝ)) ^ 6 = (m : ℝ) / 8 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
    norm_num
  generalize ((m : ℝ) / 8) ^ (1 / 6 : ℝ) = x at hx hx6
  have hN : (m : ℝ) = 8 * x ^ 6 := by linarith
  have hb := bracket_le (m : ℝ) x hx hN (by linarith)
  have hs : Real.sqrt (2 * (m : ℝ)) = 4 * x ^ 3 := by
    have e : 2 * (m : ℝ) = (4 * x ^ 3) ^ 2 := by rw [hN]; ring
    rw [e, Real.sqrt_sq (by positivity)]
  have ht : (m : ℝ) ^ (1 / 3 : ℝ) = 2 * x ^ 2 := by
    have e : (m : ℝ) = (2 * x ^ 2) ^ (3 : ℕ) := by rw [hN]; ring
    rw [e, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  rw [hs, ht]
  generalize (m : ℝ) ^ (1 / 4 : ℝ) = y4 at hb ⊢
  have hx1 : 1 ≤ x := by
    by_contra hc
    have hlt : x < 1 := lt_of_not_ge hc
    have : x ^ 6 < 1 ^ 6 := pow_lt_pow_left₀ hlt hx.le (by norm_num)
    linarith
  obtain ⟨c1, c2, c3, c4, c5, _⟩ := choice_gen (4 * x ^ 3) x (by positivity) hx (⌈x⌉₊ + 1)
    ⌈4 * x ^ 3 / Real.sqrt (((⌈x⌉₊ + 1 : ℕ) : ℝ) * (((⌈x⌉₊ + 1 : ℕ) : ℝ) - 1))⌉₊ rfl rfl
  generalize ⌈4 * x ^ 3 / Real.sqrt (((⌈x⌉₊ + 1 : ℕ) : ℝ) * (((⌈x⌉₊ + 1 : ℕ) : ℝ) - 1))⌉₊ = q at c1 c4 c5
  generalize ⌈x⌉₊ + 1 = p at c1 c2 c3 c4
  have d1 : 4 * x ^ 3 / (2 * x) = 2 * x ^ 2 := by
    rw [div_eq_iff (by positivity)]; ring
  have d2 : 4 * x ^ 3 / x = 4 * x ^ 2 := by
    rw [div_eq_iff hx.ne']; ring
  rw [d1] at c4
  rw [d2] at c5
  refine ⟨p, q, ?_, ?_, ?_⟩
  · have e : (((p * p - p) * (q * q) : ℕ) : ℝ) = ((p : ℝ) * p - p) * ((q : ℝ) * q) := by
      rw [Nat.cast_mul ((p * p - p)) (q * q), Nat.cast_sub (Nat.le_mul_self p)]
      push_cast
      ring
    have h : ((2 * m : ℕ) : ℝ) ≤ (((p * p - p) * (q * q) : ℕ) : ℝ) := by
      rw [e]
      push_cast
      nlinarith [c1]
    exact_mod_cast h
  · have hx2 : 1 ≤ x ^ 2 := by nlinarith
    have hx4 : 1 ≤ x ^ 4 := by nlinarith
    have hx6' : x ^ 2 ≤ x ^ 6 := by nlinarith [mul_le_mul_of_nonneg_left hx4 (sq_nonneg x)]
    have h : (q : ℝ) < (m : ℝ) := by linarith
    exact_mod_cast h
  · have hq1 : ((q - 1 : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.sub_le q 1
    have hi : (isqrt (q - 1) : ℝ) ≤ 2 * x + 1 :=
      isqrt_real (q - 1) (2 * x + 1) (by positivity) (by nlinarith)
    have hw0 : 0 ≤ Real.sqrt (2 * x + 1) := Real.sqrt_nonneg _
    have hw2 : Real.sqrt (2 * x + 1) ^ 2 = 2 * x + 1 := Real.sq_sqrt (by positivity)
    have hj : (isqrt (isqrt (q - 1)) : ℝ) ≤ Real.sqrt (2 * x + 1) :=
      isqrt_real (isqrt (q - 1)) _ hw0 (by rw [hw2]; exact hi)
    have hI : (innerB p q : ℝ) = (p : ℝ) * q + 2 * ((p : ℝ) * (isqrt (q - 1) : ℝ))
        + 8 * ((p : ℝ) * (isqrt (isqrt (q - 1)) : ℝ)) + 8 * (p : ℝ) + 2 := by
      unfold innerB; push_cast; ring
    rw [hI]
    generalize Real.sqrt (2 * x + 1) = w at hw0 hw2 hj hb
    generalize (isqrt (isqrt (q - 1)) : ℝ) = j at hj
    generalize (isqrt (q - 1) : ℝ) = i at hi
    generalize (p : ℝ) = P at c2 c3 c4
    generalize (q : ℝ) = Q' at c4 c5
    have hP0 : 0 ≤ P := by linarith
    have m1 := mul_le_mul_of_nonneg_left hi hP0
    have m2 := mul_le_mul_of_nonneg_left hj hP0
    have m3 : P * (4 * x + 11 + 8 * w) ≤ (x + 2) * (4 * x + 11 + 8 * w) :=
      mul_le_mul_of_nonneg_right c2 (by positivity)
    nlinarith [m1, m2, m3]


/-- **A two-level table within O(n^(5/18)) of the floor** (count `Nc`, without the OR step). -/
theorem nested_sharp (n : ℕ) (hn : 1458 ≤ n) :
    ∃ ch : ℕ → Bool → Choice,
      (Nc ch n false : ℝ) ≤ 2 * (n : ℝ) + Real.sqrt (2 * (n : ℝ))
        + 3 * ((n : ℝ) / 2) ^ (1 / 3 : ℝ) + 372 * ((n : ℝ) / 2) ^ (5 / 18 : ℝ) := by
  have hnR : (1458 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < (n : ℝ) / 2 := by linarith
  have hz0 : 0 < ((n : ℝ) / 2) ^ (1 / 18 : ℝ) := Real.rpow_pos_of_pos hn0 _
  have hz18 : (((n : ℝ) / 2) ^ (1 / 18 : ℝ)) ^ 18 = (n : ℝ) / 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
  have hz6 : ((n : ℝ) / 2) ^ (1 / 3 : ℝ) = (((n : ℝ) / 2) ^ (1 / 18 : ℝ)) ^ 6 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
  have hz5 : ((n : ℝ) / 2) ^ (5 / 18 : ℝ) = (((n : ℝ) / 2) ^ (1 / 18 : ℝ)) ^ 5 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
  rw [hz6, hz5]
  generalize ((n : ℝ) / 2) ^ (1 / 18 : ℝ) = z at hz0 hz18 ⊢
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = z ^ 3 := ⟨_, rfl⟩
  have hy0 : 0 < y := by rw [hy]; positivity
  have hy6 : y ^ 6 = (n : ℝ) / 2 := by rw [hy, ← hz18]; ring
  have hN : (n : ℝ) = 2 * y ^ 6 := by linarith
  have hy3 : (3 : ℝ) ≤ y := by
    by_contra hc
    have hlt : y < 3 := lt_of_not_ge hc
    have h6 : y ^ 6 < (3 : ℝ) ^ 6 := pow_lt_pow_left₀ hlt hy0.le (by norm_num)
    norm_num at h6
    linarith
  have hz1 : 1 ≤ z := by
    by_contra hc
    have hlt : z < 1 := lt_of_not_ge hc
    have : z ^ 3 < 1 := pow_lt_one₀ hz0.le hlt (by norm_num)
    linarith
  have hy2 : (9 : ℝ) ≤ y ^ 2 := by nlinarith
  have hy4 : (81 : ℝ) ≤ y ^ 4 := by nlinarith
  have hy6' : y ^ 6 = y ^ 2 * y ^ 4 := by ring
  have hs : Real.sqrt (2 * (n : ℝ)) = 2 * y ^ 3 := by
    have e : 2 * (n : ℝ) = (2 * y ^ 3) ^ 2 := by rw [hN]; ring
    rw [e, Real.sqrt_sq (by positivity)]
  rw [hs]
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := choice_gen (2 * y ^ 3) y (by positivity) hy0 (⌈y⌉₊ + 1)
    ⌈2 * y ^ 3 / Real.sqrt (((⌈y⌉₊ + 1 : ℕ) : ℝ) * (((⌈y⌉₊ + 1 : ℕ) : ℝ) - 1))⌉₊ rfl rfl
  generalize ⌈2 * y ^ 3 / Real.sqrt (((⌈y⌉₊ + 1 : ℕ) : ℝ) * (((⌈y⌉₊ + 1 : ℕ) : ℝ) - 1))⌉₊ = q at c1 c4 c5 c6
  generalize ⌈y⌉₊ + 1 = p at c1 c2 c3 c4
  have d1 : 2 * y ^ 3 / (2 * y) = y ^ 2 := by
    rw [div_eq_iff (by positivity)]; ring
  have d2 : 2 * y ^ 3 / y = 2 * y ^ 2 := by
    rw [div_eq_iff hy0.ne']; ring
  rw [d1] at c4
  rw [d2] at c5
  have hq8R : (8 : ℝ) ≤ (q : ℝ) := by
    refine le_trans ?_ c6
    rw [le_div_iff₀ (by linarith)]
    nlinarith
  have hq8 : 8 ≤ q := by exact_mod_cast hq8R
  have hqnR : (q : ℝ) < (n : ℝ) := by
    have : y ^ 2 * 81 ≤ y ^ 2 * y ^ 4 := mul_le_mul_of_nonneg_left hy4 (sq_nonneg y)
    nlinarith
  have hqn : q < n := by exact_mod_cast hqnR
  have hcap : 2 * n ≤ (p * p - p) * (q * q) := by
    have e : (((p * p - p) * (q * q) : ℕ) : ℝ) = ((p : ℝ) * p - p) * ((q : ℝ) * q) := by
      rw [Nat.cast_mul ((p * p - p)) (q * q), Nat.cast_sub (Nat.le_mul_self p)]
      push_cast
      ring
    have h : ((2 * n : ℕ) : ℝ) ≤ (((p * p - p) * (q * q) : ℕ) : ℝ) := by
      rw [e]
      push_cast
      nlinarith [c1]
    exact_mod_cast h
  obtain ⟨p', q', hcap', hq'q, hinner⟩ := inner_choice q hq8
  refine ⟨twoTable n p q p' q', ?_⟩
  have hcore := nested_two_level n p q p' q' (by omega) hqn hq'q hcap hcap'
  have hNc : (Nc (twoTable n p q p' q') n false : ℝ)
      ≤ 2 * (n : ℝ) + (p : ℝ) * q + (p : ℝ) * (innerB p' q' : ℝ) + 6 * (p : ℝ) := by exact_mod_cast hcore
  have hq0 : (0 : ℝ) ≤ (q : ℝ) := by linarith
  have hw0 : 0 ≤ (q : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_nonneg hq0 _
  have hw3 : ((q : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = (q : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq0]
    norm_num
  have h43 : (q : ℝ) ^ (1 / 4 : ℝ) ≤ (q : ℝ) ^ (1 / 3 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hsq : Real.sqrt (2 * (q : ℝ)) ≤ 2 * y + 1 := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity, by nlinarith⟩
  generalize (q : ℝ) ^ (1 / 4 : ℝ) = w4 at h43 hinner
  generalize (q : ℝ) ^ (1 / 3 : ℝ) = w at hw0 hw3 h43 hinner
  generalize Real.sqrt (2 * (q : ℝ)) = sq at hsq hinner
  have hw : w ≤ 3 / 2 * z ^ 2 := by
    by_contra hc
    have hlt : 3 / 2 * z ^ 2 < w := lt_of_not_ge hc
    have h3 : (3 / 2 * z ^ 2) ^ 3 < w ^ 3 := pow_lt_pow_left₀ hlt (by positivity) (by norm_num)
    have e : (3 / 2 * z ^ 2) ^ 3 = 27 / 8 * y ^ 2 := by rw [hy]; ring
    rw [e, hw3] at h3
    linarith
  have hI : (innerB p' q' : ℝ) ≤ 2 * y + 3 + 75 * w := by linarith
  generalize (innerB p' q' : ℝ) = I at hI hNc
  generalize (Nc (twoTable n p q p' q') n false : ℝ) = g at hNc ⊢
  generalize (p : ℝ) = P at c2 c3 c4 hNc
  generalize (q : ℝ) = Q' at c4 c5 hNc
  have hP0 : 0 ≤ P := by linarith
  have t1 := mul_le_mul_of_nonneg_left hI hP0
  have t2 : P * (2 * y + 3 + 75 * w) ≤ (y + 2) * (2 * y + 3 + 75 * w) :=
    mul_le_mul_of_nonneg_right c2 (by positivity)
  have t3 : (y + 2) * (75 * w) ≤ (y + 2) * (75 * (3 / 2 * z ^ 2)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have p0 : 1 ≤ z ^ 5 := one_le_pow₀ hz1
  have p2 : z ^ 2 ≤ z ^ 5 := pow_le_pow_right₀ hz1 (by norm_num)
  have p3 : z ^ 3 ≤ z ^ 5 := pow_le_pow_right₀ hz1 (by norm_num)
  subst hy
  linarith [t1, t2, t3, c4, hNc, p0, p2, p3]

/-- the same table under the count with the one-gate OR step -/
theorem nestedO_sharp (n : ℕ) (hn : 1458 ≤ n) :
    ∃ ch : ℕ → Bool → Choice,
      (NcO ch n false : ℝ) ≤ 2 * (n : ℝ) + Real.sqrt (2 * (n : ℝ))
        + 3 * ((n : ℝ) / 2) ^ (1 / 3 : ℝ) + 372 * ((n : ℝ) / 2) ^ (5 / 18 : ℝ) := by
  obtain ⟨ch, h⟩ := nested_sharp n hn
  refine ⟨ch, le_trans ?_ h⟩
  exact_mod_cast NcO_le_Nc ch n false

/-- the floor for the count `Nc` without the OR step -/
theorem nested_floor (ch : ℕ → Bool → Choice) (m : ℕ) (f : Bool) : Fl m + (f.toNat : ℝ) ≤ (Nc ch m f : ℝ) := by
  have h1 := nestedO_floor ch m f
  have h2 : (NcO ch m f : ℝ) ≤ (Nc ch m f : ℝ) := by exact_mod_cast NcO_le_Nc ch m f
  linarith

/-- **Second-order term of the nested family.** For n ≥ 1458: every choice table has at least
    2n + sqrt(2n) + 3 (n/2)^(1/3) - 13 gates (with or without the one-gate OR step, with or without OR output),
    and some table has at most 2n + sqrt(2n) + 3 (n/2)^(1/3) + 372 (n/2)^(5/18) under both counts. -/
theorem nestedO_second_order (n : ℕ) (hn : 1458 ≤ n) :
    (∀ (ch : ℕ → Bool → Choice) (f : Bool),
      2 * (n : ℝ) + Real.sqrt (2 * (n : ℝ)) + 3 * ((n : ℝ) / 2) ^ (1 / 3 : ℝ) - 13 ≤ (NcO ch n f : ℝ)
      ∧ (NcO ch n f : ℝ) ≤ (Nc ch n f : ℝ)) ∧
    (∃ ch : ℕ → Bool → Choice,
      (NcO ch n false : ℝ) ≤ (Nc ch n false : ℝ) ∧
      (Nc ch n false : ℝ) ≤ 2 * (n : ℝ) + Real.sqrt (2 * (n : ℝ))
        + 3 * ((n : ℝ) / 2) ^ (1 / 3 : ℝ) + 372 * ((n : ℝ) / 2) ^ (5 / 18 : ℝ)) := by
  refine ⟨fun ch f => ⟨?_, by exact_mod_cast NcO_le_Nc ch n f⟩, ?_⟩
  · have h := nestedO_floor ch n f
    have hf : (0 : ℝ) ≤ (f.toNat : ℝ) := Nat.cast_nonneg _
    unfold Fl at h
    linarith
  · obtain ⟨ch, h⟩ := nested_sharp n hn
    exact ⟨ch, by exact_mod_cast NcO_le_Nc ch n false, h⟩


/-! ### Part 5: analytic core for the third-order term -/

/-- what a part gains over its square-root term when it is itself large: 3 (l/2)^(1/3) - 7, or nothing -/
noncomputable def gx (l : ℝ) : ℝ := max 0 (3 * (l / 2) ^ (1 / 3 : ℝ) - 7)

theorem gx_nonneg (l : ℝ) : 0 ≤ gx l := le_max_left _ _

theorem sum_quad (α β : ℝ) (φ : ℝ → ℝ) (h : ∀ l : ℝ, 0 ≤ l → α * l - β * l ^ 2 ≤ φ l) :
    ∀ ms : List ℝ, (∀ m ∈ ms, 0 ≤ m) → α * ms.sum - β * (ms.map (fun m => m ^ 2)).sum ≤ (ms.map φ).sum
  | [], _ => by simp
  | a :: l, hp => by
    have ih := sum_quad α β φ h l (fun m hm => hp m (List.mem_cons_of_mem _ hm))
    have ha := h a (hp a List.mem_cons_self)
    simp only [List.sum_cons, List.map_cons]
    nlinarith [ih, ha]

theorem sum_phi_nonneg : ∀ ms : List ℝ, 0 ≤ (ms.map (fun m => Real.sqrt (2 * m) + gx m)).sum
  | [] => by simp
  | a :: l => by
    have := sum_phi_nonneg l
    have := Real.sqrt_nonneg (2 * a)
    have := gx_nonneg a
    simp only [List.sum_cons, List.map_cons]
    linarith

/-- pointwise bound with the tangent point at l = 2 e^6, including the cube-root gain -/
theorem pointwise3 (e l : ℝ) (he : 5 ≤ e) (hl : 0 ≤ l) :
    (3 * e ^ 3 + 5 * e ^ 2 - 28) / (2 * e ^ 6) * l - (e ^ 3 + 2 * e ^ 2) / (4 * e ^ 12) * l ^ 2
      ≤ Real.sqrt (2 * l) + gx l := by
  have he0 : 0 < e := by linarith
  have hS0 : 0 ≤ Real.sqrt (2 * l) := Real.sqrt_nonneg _
  have hS2 : Real.sqrt (2 * l) ^ 2 = 2 * l := Real.sq_sqrt (by linarith)
  have hl2 : (0 : ℝ) ≤ l / 2 := by linarith
  have hU0 : 0 ≤ (l / 2) ^ (1 / 3 : ℝ) := Real.rpow_nonneg hl2 _
  have hU3 : ((l / 2) ^ (1 / 3 : ℝ)) ^ 3 = l / 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hl2]; norm_num
  unfold gx
  generalize Real.sqrt (2 * l) = S at hS0 hS2 ⊢
  generalize (l / 2) ^ (1 / 3 : ℝ) = U at hU0 hU3 ⊢
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = S / (2 * e ^ 3) := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = U / e ^ 2 := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by rw [hs]; positivity
  have hu0 : 0 ≤ u := by rw [hu]; positivity
  have hS : S = 2 * e ^ 3 * s := by rw [hs]; field_simp
  have hU : U = e ^ 2 * u := by rw [hu]; field_simp
  have hl_s : l = 2 * e ^ 6 * s ^ 2 := by
    rw [hS] at hS2
    have : (2 * e ^ 3 * s) ^ 2 = 4 * e ^ 6 * s ^ 2 := by ring
    linarith
  have hl_u : l = 2 * e ^ 6 * u ^ 3 := by
    rw [hU] at hU3
    have : (e ^ 2 * u) ^ 3 = e ^ 6 * u ^ 3 := by ring
    linarith
  have hx : s ^ 2 = u ^ 3 := by
    have h6 : (0 : ℝ) < 2 * e ^ 6 := by positivity
    have := hl_s.symm.trans hl_u
    exact mul_left_cancel₀ h6.ne' this
  have eL : (3 * e ^ 3 + 5 * e ^ 2 - 28) / (2 * e ^ 6) * l - (e ^ 3 + 2 * e ^ 2) / (4 * e ^ 12) * l ^ 2
      = (3 * e ^ 3 + 5 * e ^ 2 - 28) * s ^ 2 - (e ^ 3 + 2 * e ^ 2) * (s ^ 2) ^ 2 := by
    rw [hl_s]; field_simp; ring
  rw [eL, hS, hU]
  have he3 : (0 : ℝ) ≤ e ^ 3 := by positivity
  have he2 : (0 : ℝ) ≤ e ^ 2 := by positivity
  have hi : 0 ≤ e ^ 3 * (s * ((s - 1) ^ 2 * (s + 2))) :=
    mul_nonneg he3 (mul_nonneg hs0 (mul_nonneg (sq_nonneg _) (by linarith)))
  have A : 3 * e ^ 3 * s ^ 2 - e ^ 3 * (s ^ 2) ^ 2 ≤ 2 * e ^ 3 * s := by nlinarith [hi]
  by_cases hq : 1 / 4 ≤ s ^ 2
  · have hu' : 0 ≤ e ^ 2 * (u * ((u - 1) ^ 2 * (2 * u ^ 3 + 4 * u ^ 2 + 6 * u + 3))) :=
      mul_nonneg he2 (mul_nonneg hu0 (mul_nonneg (sq_nonneg _) (by positivity)))
    have B : 5 * e ^ 2 * s ^ 2 - 2 * e ^ 2 * (s ^ 2) ^ 2 - 28 * s ^ 2 ≤ 3 * (e ^ 2 * u) - 7 := by
      rw [hx] at hq ⊢
      nlinarith [hu', hq]
    have G : 3 * (e ^ 2 * u) - 7 ≤ max 0 (3 * (e ^ 2 * u) - 7) := le_max_right _ _
    nlinarith [A, B, G]
  · have hlt : s ^ 2 < 1 / 4 := lt_of_not_ge hq
    have hs_half : s ≤ 1 / 2 := by
      by_contra hc
      have : 1 / 2 < s := lt_of_not_ge hc
      nlinarith
    have k1 : 0 ≤ e ^ 2 * s * (e / 2 - 5 * s) := mul_nonneg (mul_nonneg he2 hs0) (by linarith)
    have k2 : 0 ≤ e ^ 3 * s * ((s - 1) ^ 2 * (s + 2) - 1 / 2) :=
      mul_nonneg (mul_nonneg he3 hs0) (by nlinarith [pow_nonneg hs0 3])
    have k3 : 0 ≤ e ^ 2 * (s ^ 2) ^ 2 := by positivity
    have k4 : 0 ≤ s ^ 2 := sq_nonneg s
    have G : (0 : ℝ) ≤ max 0 (3 * (e ^ 2 * u) - 7) := le_max_left _ _
    nlinarith [k1, k2, k3, k4, G]

/-- for θ in [0.79, 1.26] and every ρ: ρ² θ (θ³ - 1)² (θ³ + 2) - 3 ρ (θ⁴ - 1) + 24 θ⁴ ≥ 0
    (a quadratic in ρ (θ - 1) with negative discriminant) -/
theorem theta_poly (θ ρ : ℝ) (hθlo : 79 / 100 ≤ θ) (hθhi : θ ≤ 63 / 50) :
    0 ≤ ρ ^ 2 * (θ * (θ ^ 3 - 1) ^ 2 * (θ ^ 3 + 2)) - 3 * ρ * (θ ^ 4 - 1) + 24 * θ ^ 4 := by
  have hθ0 : 0 < θ := by linarith
  have t2lo : (79 / 100 : ℝ) ^ 2 ≤ θ ^ 2 := pow_le_pow_left₀ (by norm_num) hθlo 2
  have t3lo : (79 / 100 : ℝ) ^ 3 ≤ θ ^ 3 := pow_le_pow_left₀ (by norm_num) hθlo 3
  have t4lo : (79 / 100 : ℝ) ^ 4 ≤ θ ^ 4 := pow_le_pow_left₀ (by norm_num) hθlo 4
  have t2hi : θ ^ 2 ≤ (63 / 50 : ℝ) ^ 2 := pow_le_pow_left₀ hθ0.le hθhi 2
  have t3hi : θ ^ 3 ≤ (63 / 50 : ℝ) ^ 3 := pow_le_pow_left₀ hθ0.le hθhi 3
  norm_num at t2lo t3lo t4lo t2hi t3hi
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = θ ^ 2 + θ + 1 := ⟨_, rfl⟩
  obtain ⟨b, hbdef⟩ : ∃ b : ℝ, b = θ ^ 3 + θ ^ 2 + θ + 1 := ⟨_, rfl⟩
  have halo : (24 / 10 : ℝ) ≤ a := by rw [ha]; linarith
  have hb0 : 0 ≤ b := by rw [hbdef]; positivity
  have hbhi : b ≤ 6 := by rw [hbdef]; linarith
  have hb2 : b ^ 2 ≤ (6 : ℝ) ^ 2 := pow_le_pow_left₀ hb0 hbhi 2
  have ha2 : (24 / 10 : ℝ) ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ (by norm_num) halo 2
  norm_num at hb2 ha2
  have hta : (79 / 100 : ℝ) * (144 / 25) ≤ θ * a ^ 2 := mul_le_mul hθlo ha2 (by norm_num) hθ0.le
  have hta' : (45 / 10 : ℝ) ≤ θ * a ^ 2 := by norm_num at hta; linarith
  obtain ⟨A, hAdef⟩ : ∃ A : ℝ, A = θ * a ^ 2 * (θ ^ 3 + 2) := ⟨_, rfl⟩
  have hA11' : (45 / 10 : ℝ) * (249 / 100) ≤ θ * a ^ 2 * (θ ^ 3 + 2) :=
    mul_le_mul hta' (by linarith) (by norm_num) (by linarith)
  have hA11 : (11 : ℝ) ≤ A := by rw [hAdef]; norm_num at hA11'; linarith
  have hAθ' : (11 : ℝ) * (38 / 100) ≤ A * θ ^ 4 := mul_le_mul hA11 (by linarith) (by norm_num) (by linarith)
  have hAP : A * (ρ ^ 2 * (θ * (θ ^ 3 - 1) ^ 2 * (θ ^ 3 + 2)) - 3 * ρ * (θ ^ 4 - 1) + 24 * θ ^ 4)
      = (A * ρ * (θ - 1) - 3 / 2 * b) ^ 2 + (24 * (A * θ ^ 4) - 9 / 4 * b ^ 2) := by
    rw [hAdef, hbdef, ha]; ring
  have hnn : 0 ≤ A * (ρ ^ 2 * (θ * (θ ^ 3 - 1) ^ 2 * (θ ^ 3 + 2)) - 3 * ρ * (θ ^ 4 - 1) + 24 * θ ^ 4) := by
    rw [hAP]
    have := sq_nonneg (A * ρ * (θ - 1) - 3 / 2 * b)
    norm_num at hAθ'
    linarith
  by_contra hc
  have hneg := lt_of_not_ge hc
  have := mul_neg_of_pos_of_neg (by linarith : (0 : ℝ) < A) hneg
  linarith

/-- **Analytic core, third order, sharp constant.** With n = 2 ρ^18, ρ ≥ 7: if 2n + sum m_k² ≤ (sum m_k)² then
    sum m_k + sum (sqrt(2 m_k) + gx m_k) ≥ sqrt(2n) + 3 (n/2)^(1/3) + 3 (n/2)^(5/18) - 24 (n/2)^(2/9) - 112 (n/2)^(1/6). -/
theorem nested_core3s (ρ : ℝ) (hρ : 7 ≤ ρ) (ms : List ℝ) (hpos : ∀ m ∈ ms, 0 ≤ m)
    (hcap : 4 * ρ ^ 18 + (ms.map (fun m => m ^ 2)).sum ≤ ms.sum ^ 2) :
    2 * ρ ^ 9 + 3 * ρ ^ 6 + 3 * ρ ^ 5 - 24 * ρ ^ 4 - 112 * ρ ^ 3
      ≤ ms.sum + (ms.map (fun m => Real.sqrt (2 * m) + gx m)).sum := by
  have hρ0 : 0 < ρ := by linarith
  have hV0 := list_sum_nonneg ms hpos
  have hT0 := sum_phi_nonneg ms
  have hS0 : 0 ≤ (ms.map (fun m => m ^ 2)).sum := by
    have : ∀ l : List ℝ, 0 ≤ (l.map (fun m => m ^ 2)).sum := by
      intro l
      induction l with
      | nil => simp
      | cons a l ih => simp only [List.sum_cons, List.map_cons]; nlinarith [sq_nonneg a]
    exact this ms
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = ρ ^ 3 := ⟨_, rfl⟩
  have hρ2 : (49 : ℝ) ≤ ρ ^ 2 := by nlinarith
  have hρ3 : (343 : ℝ) ≤ ρ ^ 3 := by nlinarith
  have hq343 : (343 : ℝ) ≤ q := by rw [hq]; exact hρ3
  have hq0 : 0 < q := by linarith
  have e18 : ρ ^ 18 = q ^ 6 := by rw [hq]; ring
  have e9 : ρ ^ 9 = q ^ 3 := by rw [hq]; ring
  have e6 : ρ ^ 6 = q ^ 2 := by rw [hq]; ring
  have h5 : 7 * ρ ^ 5 ≤ q ^ 2 := by
    have : q ^ 2 = ρ ^ 5 * ρ := by rw [hq]; ring
    rw [this]
    nlinarith [pow_pos hρ0 5]
  have h53 : 49 * ρ ^ 3 ≤ ρ ^ 5 := by
    have : ρ ^ 5 = ρ ^ 3 * ρ ^ 2 := by ring
    rw [this]
    nlinarith [pow_pos hρ0 3]
  rw [e18] at hcap
  rw [e9, e6]
  have hsumA := sum_quad (3 / 2 * (2 / q)) ((2 / q) ^ 3 / 4) (fun m => Real.sqrt (2 * m) + gx m)
    (fun l hl => by
      have := pointwise2 (2 / q) l (by positivity) hl
      have := gx_nonneg l
      linarith) ms hpos
  have hsumB : ∀ e : ℝ, 5 ≤ e →
      (3 * e ^ 3 + 5 * e ^ 2 - 28) / (2 * e ^ 6) * ms.sum
        - (e ^ 3 + 2 * e ^ 2) / (4 * e ^ 12) * (ms.map (fun m => m ^ 2)).sum
      ≤ (ms.map (fun m => Real.sqrt (2 * m) + gx m)).sum :=
    fun e he => sum_quad _ _ _ (fun l hl => pointwise3 e l he hl) ms hpos
  generalize ms.sum = V at hV0 hcap hsumA hsumB ⊢
  generalize (ms.map (fun m => Real.sqrt (2 * m) + gx m)).sum = T at hT0 hsumA hsumB ⊢
  generalize (ms.map (fun m => m ^ 2)).sum = S at hS0 hcap hsumA hsumB
  have hVN : 2 * q ^ 3 ≤ V := by
    by_contra hlt
    have hlt' : V < 2 * q ^ 3 := lt_of_not_ge hlt
    have : V ^ 2 < (2 * q ^ 3) ^ 2 := pow_lt_pow_left₀ hlt' hV0 (by norm_num)
    nlinarith
  have hSle : S ≤ V ^ 2 - 4 * q ^ 6 := by linarith
  by_cases hA : V - 2 * q ^ 3 ≤ q ^ 2 / 4
  · -- few extra vertices: the square-root terms alone are large
    obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = (V - 2 * q ^ 3) / q ^ 2 := ⟨_, rfl⟩
    have hVδ : V = 2 * q ^ 3 + q ^ 2 * δ := by rw [hδ]; field_simp; ring
    have hδ0 : 0 ≤ δ := by rw [hδ]; exact div_nonneg (by linarith) (by positivity)
    have hδ4 : δ ≤ 1 / 4 := by
      rw [hδ, div_le_iff₀ (by positivity)]
      linarith
    have hβ : (0 : ℝ) ≤ (2 / q) ^ 3 / 4 := by positivity
    have h1 : 3 / 2 * (2 / q) * V - (2 / q) ^ 3 / 4 * (V ^ 2 - 4 * q ^ 6) ≤ T := by
      have := mul_le_mul_of_nonneg_left hSle hβ
      linarith
    have id1 : 3 / 2 * (2 / q) * V - (2 / q) ^ 3 / 4 * (V ^ 2 - 4 * q ^ 6)
        = 6 * q ^ 2 + 3 * q * δ - 8 * q ^ 2 * δ - 2 * q * δ ^ 2 := by
      rw [hVδ]; field_simp; ring
    rw [id1] at h1
    have m1 : q ^ 2 * δ ≤ q ^ 2 * (1 / 4) := mul_le_mul_of_nonneg_left hδ4 (sq_nonneg q)
    have m2 : 0 ≤ q * δ * (3 - 2 * δ) := mul_nonneg (mul_nonneg hq0.le hδ0) (by linarith)
    have hq2 : 0 ≤ q ^ 2 := sq_nonneg q
    have hρ5 : 0 ≤ ρ ^ 5 := by positivity
    have hρ4 : 0 ≤ ρ ^ 4 := by positivity
    have hρ3' : 0 ≤ ρ ^ 3 := by positivity
    nlinarith [h1, m1, m2, h5, hq2, hρ5, hρ4, hρ3']
  · by_cases hC : 4 * q ^ 2 ≤ V - 2 * q ^ 3
    · -- many extra vertices
      have hρ5 : 0 ≤ ρ ^ 5 := by positivity
      have hρ4 : 0 ≤ ρ ^ 4 := by positivity
      have hρ3' : 0 ≤ ρ ^ 3 := by positivity
      linarith
    · -- the main case: V - sqrt(2n) between t/4 and 4t
      have hA' : q ^ 2 / 4 < V - 2 * q ^ 3 := lt_of_not_ge hA
      have hC' : V - 2 * q ^ 3 < 4 * q ^ 2 := lt_of_not_ge hC
      have hd0 : 0 ≤ V - 2 * q ^ 3 := by linarith
      have he0' : 0 ≤ (V - 2 * q ^ 3) ^ (1 / 6 : ℝ) := Real.rpow_nonneg hd0 _
      have he6 : ((V - 2 * q ^ 3) ^ (1 / 6 : ℝ)) ^ 6 = V - 2 * q ^ 3 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hd0]; norm_num
      generalize (V - 2 * q ^ 3) ^ (1 / 6 : ℝ) = e at he0' he6
      have hq2big : (117649 : ℝ) ≤ q ^ 2 := by nlinarith
      have he5 : 5 ≤ e := by
        by_contra hc
        have hlt : e < 5 := lt_of_not_ge hc
        have h6 : e ^ 6 < (5 : ℝ) ^ 6 := pow_lt_pow_left₀ hlt he0' (by norm_num)
        norm_num at h6
        linarith
      have he0 : 0 < e := by linarith
      have hV : V = 2 * q ^ 3 + e ^ 6 := by linarith
      have hB := hsumB e he5
      obtain ⟨w, hw⟩ : ∃ w : ℝ, w = q ^ 3 / e ^ 6 := ⟨_, rfl⟩
      have hw0 : 0 ≤ w := by rw [hw]; positivity
      have hq3 : q ^ 3 = w * e ^ 6 := by rw [hw]; field_simp
      have hβ : (0 : ℝ) ≤ (e ^ 3 + 2 * e ^ 2) / (4 * e ^ 12) := by positivity
      have h1 : (3 * e ^ 3 + 5 * e ^ 2 - 28) / (2 * e ^ 6) * V
          - (e ^ 3 + 2 * e ^ 2) / (4 * e ^ 12) * (V ^ 2 - 4 * q ^ 6) ≤ T := by
        have := mul_le_mul_of_nonneg_left hSle hβ
        linarith
      have hsq : V ^ 2 - 4 * q ^ 6 = e ^ 6 * (4 * q ^ 3 + e ^ 6) := by rw [hV]; ring
      have id2 : (3 * e ^ 3 + 5 * e ^ 2 - 28) / (2 * e ^ 6) * V
          - (e ^ 3 + 2 * e ^ 2) / (4 * e ^ 12) * (V ^ 2 - 4 * q ^ 6)
          = w * (2 * e ^ 3 + 3 * e ^ 2 - 28) + (5 * e ^ 3 + 8 * e ^ 2 - 56) / 4 := by
        rw [hsq, hV, hq3]; field_simp; ring
      rw [id2] at h1
      -- w ≤ 4 q
      have hw4 : w ≤ 4 * q := by
        by_contra hc
        have hlt : 4 * q < w := lt_of_not_ge hc
        have h1' : 4 * q * e ^ 6 < w * e ^ 6 := mul_lt_mul_of_pos_right hlt (pow_pos he0 6)
        have h2' : 4 * q * (q ^ 2 / 4) ≤ 4 * q * e ^ 6 :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        have : 4 * q * (q ^ 2 / 4) = q ^ 3 := by ring
        linarith
      -- θ = e / ρ lies in [0.79, 1.26]
      obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = e / ρ := ⟨_, rfl⟩
      have heθ : e = θ * ρ := by rw [hθ]; field_simp
      have hθ0 : 0 < θ := by rw [hθ]; positivity
      have e6 : e ^ 6 = θ ^ 6 * q ^ 2 := by rw [heθ, hq]; ring
      have hq2pos : (0 : ℝ) < q ^ 2 := by positivity
      have hθlo : 79 / 100 ≤ θ := by
        by_contra hc
        have hlt : θ < 79 / 100 := lt_of_not_ge hc
        have h6 : θ ^ 6 < (79 / 100 : ℝ) ^ 6 := pow_lt_pow_left₀ hlt hθ0.le (by norm_num)
        have h7 : (79 / 100 : ℝ) ^ 6 < 1 / 4 := by norm_num
        have := mul_lt_mul_of_pos_right (lt_trans h6 h7) hq2pos
        linarith
      have hθhi : θ ≤ 63 / 50 := by
        by_contra hc
        have hlt : 63 / 50 < θ := lt_of_not_ge hc
        have h6 : (63 / 50 : ℝ) ^ 6 < θ ^ 6 := pow_lt_pow_left₀ hlt (by norm_num) (by norm_num)
        have h7 : (4 : ℝ) < (63 / 50 : ℝ) ^ 6 := by norm_num
        have := mul_lt_mul_of_pos_right (lt_trans h7 h6) hq2pos
        linarith
      have hwθ : w * θ ^ 6 = ρ ^ 3 := by
        have h := hq3
        rw [e6] at h
        have h' : w * θ ^ 6 * q ^ 2 = q * q ^ 2 := by
          have : q * q ^ 2 = q ^ 3 := by ring
          rw [this, h]; ring
        have := mul_right_cancel₀ hq2pos.ne' h'
        rw [this, hq]
      obtain ⟨P, hP⟩ : ∃ P : ℝ, P = ρ ^ 2 * (θ * (θ ^ 3 - 1) ^ 2 * (θ ^ 3 + 2)) - 3 * ρ * (θ ^ 4 - 1)
          + 24 * θ ^ 4 := ⟨_, rfl⟩
      have hP0 : 0 ≤ P := by rw [hP]; exact theta_poly θ ρ hθlo hθhi
      have hY : θ ^ 4 * (e ^ 6 + 2 * w * e ^ 3 - 3 * q ^ 2 + 3 * w * e ^ 2 - 3 * ρ ^ 5 + 24 * ρ ^ 4)
          = ρ ^ 4 * P := by
        rw [hP, heθ, hq]
        linear_combination (2 * θ * ρ ^ 3 + 3 * ρ ^ 2) * hwθ
      have hY0 : 0 ≤ e ^ 6 + 2 * w * e ^ 3 - 3 * q ^ 2 + 3 * w * e ^ 2 - 3 * ρ ^ 5 + 24 * ρ ^ 4 := by
        have hnn : 0 ≤ θ ^ 4 * (e ^ 6 + 2 * w * e ^ 3 - 3 * q ^ 2 + 3 * w * e ^ 2 - 3 * ρ ^ 5 + 24 * ρ ^ 4) := by
          rw [hY]; positivity
        by_contra hc
        have hneg := lt_of_not_ge hc
        have := mul_neg_of_pos_of_neg (pow_pos hθ0 4) hneg
        linarith
      have he25 : (5 : ℝ) ^ 2 ≤ e ^ 2 := pow_le_pow_left₀ (by norm_num) he5 2
      have n4 : 0 ≤ 5 * e ^ 3 + 8 * e ^ 2 - 56 := by linarith only [pow_pos he0 3, he25]
      have hwq : 28 * w ≤ 112 * ρ ^ 3 := by rw [← hq]; linarith only [hw4]
      linarith only [h1, hY0, n4, hwq, hV]

/-- every block against the general circuit bound and the second-order floor -/
theorem part_floor3 (ch : ℕ → Bool → Choice) (l : ℕ) (g : Bool) :
    2 * (l : ℝ) + (Real.sqrt (2 * (l : ℝ)) + gx (l : ℝ))
      ≤ (NcO ch l g : ℝ) + 5 + (((if 2 ≤ l then 1 else 0 : ℕ) : ℕ) : ℝ) := by
  have h1 := part_floor ch l g
  have h2 := nestedO_floor ch l g
  have hf : (0 : ℝ) ≤ (g.toNat : ℝ) := Nat.cast_nonneg _
  unfold Fl at h2
  unfold gx
  rcases max_cases 0 (3 * ((l : ℝ) / 2) ^ (1 / 3 : ℝ) - 7) with ⟨hm, _⟩ | ⟨hm, hpos⟩
  · rw [hm]; linarith
  · rw [hm]
    by_cases hl : 2 ≤ l
    · simp only [hl, ite_true]
      push_cast
      linarith
    · -- l ≤ 1: the cube-root term is below 7
      exfalso
      have hlR : (l : ℝ) ≤ 1 := by exact_mod_cast (by omega : l ≤ 1)
      have := (root_bounds (l : ℝ) (Nat.cast_nonneg l)).2
      linarith

theorem part_floor3_6 (ch : ℕ → Bool → Choice) (l : ℕ) (g : Bool) :
    2 * (l : ℝ) + (Real.sqrt (2 * (l : ℝ)) + gx (l : ℝ)) ≤ (NcO ch l g : ℝ) + 6 := by
  have h := part_floor3 ch l g
  have : (((if 2 ≤ l then 1 else 0 : ℕ) : ℕ) : ℝ) ≤ 1 := by
    split <;> norm_num
  linarith

theorem sum_part3 (ch : ℕ → Bool → Choice) : ∀ F : List ℕ,
    2 * ((F.sum : ℕ) : ℝ) + ((F.map (fun m : ℕ => (m : ℝ))).map (fun m => Real.sqrt (2 * m) + gx m)).sum
      ≤ (((F.map (fun l => NcO ch l true)).sum : ℕ) : ℝ) + 5 * (F.length : ℝ)
        + ((F.countP (fun l => decide (2 ≤ l)) : ℕ) : ℝ)
  | [] => by simp
  | a :: l => by
    have ih := sum_part3 ch l
    have ha := part_floor3 ch a true
    rw [List.countP_cons]
    simp only [List.sum_cons, List.map_cons, List.length_cons, Nat.cast_add, Nat.cast_one, decide_eq_true_eq]
    linarith

theorem pow518_le (x : ℝ) (hx : 0 ≤ x) : x ^ (5 / 18 : ℝ) ≤ x + 1 := by
  rcases le_total x 1 with h | h
  · have := Real.rpow_le_one hx h (by norm_num : (0 : ℝ) ≤ 5 / 18)
    linarith
  · have := Real.rpow_le_rpow_of_exponent_le h (by norm_num : (5 / 18 : ℝ) ≤ 1)
    rw [Real.rpow_one] at this
    linarith

/-! ### Part 6: the third-order floor with constant 3 -/

/-- the third-order floor with constant 3 -/
noncomputable def Fl3s (m : ℕ) : ℝ :=
  Fl m + 3 * ((m : ℝ) / 2) ^ (5 / 18 : ℝ) - 24 * ((m : ℝ) / 2) ^ (2 / 9 : ℝ)
    - 112 * ((m : ℝ) / 2) ^ (1 / 6 : ℝ) - 50421

theorem big_roots2 (m : ℕ) : ∃ ρ : ℝ, 0 ≤ ρ ∧ (m : ℝ) = 2 * ρ ^ 18 ∧ Real.sqrt (2 * (m : ℝ)) = 2 * ρ ^ 9 ∧
    ((m : ℝ) / 2) ^ (1 / 3 : ℝ) = ρ ^ 6 ∧ ((m : ℝ) / 2) ^ (5 / 18 : ℝ) = ρ ^ 5 ∧
    ((m : ℝ) / 2) ^ (2 / 9 : ℝ) = ρ ^ 4 ∧ ((m : ℝ) / 2) ^ (1 / 6 : ℝ) = ρ ^ 3 := by
  have hn0 : (0 : ℝ) ≤ (m : ℝ) / 2 := by positivity
  have hz0 : 0 ≤ ((m : ℝ) / 2) ^ (1 / 18 : ℝ) := Real.rpow_nonneg hn0 _
  have hz18 : (((m : ℝ) / 2) ^ (1 / 18 : ℝ)) ^ 18 = (m : ℝ) / 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0]; norm_num
  have hz6 : ((m : ℝ) / 2) ^ (1 / 3 : ℝ) = (((m : ℝ) / 2) ^ (1 / 18 : ℝ)) ^ 6 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0]; norm_num
  have hz5 : ((m : ℝ) / 2) ^ (5 / 18 : ℝ) = (((m : ℝ) / 2) ^ (1 / 18 : ℝ)) ^ 5 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0]; norm_num
  have hz4 : ((m : ℝ) / 2) ^ (2 / 9 : ℝ) = (((m : ℝ) / 2) ^ (1 / 18 : ℝ)) ^ 4 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0]; norm_num
  have hz3 : ((m : ℝ) / 2) ^ (1 / 6 : ℝ) = (((m : ℝ) / 2) ^ (1 / 18 : ℝ)) ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0]; norm_num
  refine ⟨((m : ℝ) / 2) ^ (1 / 18 : ℝ), hz0, ?_, ?_, hz6, hz5, hz4, hz3⟩
  · linarith
  · generalize ((m : ℝ) / 2) ^ (1 / 18 : ℝ) = z at hz0 hz18
    have e : 2 * (m : ℝ) = (2 * z ^ 9) ^ 2 := by
      have : (2 * z ^ 9) ^ 2 = 4 * z ^ 18 := by ring
      rw [this, hz18]; ring
    rw [e, Real.sqrt_sq (by positivity)]

theorem pow518_le_cbrt (x : ℝ) (hx : 0 ≤ x) : x ^ (5 / 18 : ℝ) ≤ x ^ (1 / 3 : ℝ) + 1 := by
  have h0 : 0 ≤ x ^ (1 / 3 : ℝ) := Real.rpow_nonneg hx _
  rcases le_total x 1 with h | h
  · have := Real.rpow_le_one hx h (by norm_num : (0 : ℝ) ≤ 5 / 18)
    linarith
  · have := Real.rpow_le_rpow_of_exponent_le h (by norm_num : (5 / 18 : ℝ) ≤ 1 / 3)
    linarith

theorem chain_floor3s (m : ℕ) (f : Bool) (hm : 2 ≤ m) :
    Fl3s m + (f.toNat : ℝ) ≤ ((3 * m - 5 + f.toNat : ℕ) : ℝ) := by
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hx0 : (0 : ℝ) ≤ (m : ℝ) / 2 := by linarith
  have h1 : Real.sqrt (2 * (m : ℝ)) ≤ (m : ℝ) / 4 + 2 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by linarith, ?_⟩
    nlinarith [sq_nonneg ((m : ℝ) / 4 - 2)]
  have h3 := pow518_le_cbrt ((m : ℝ) / 2) hx0
  have h4 : 0 ≤ ((m : ℝ) / 2) ^ (2 / 9 : ℝ) := Real.rpow_nonneg hx0 _
  have h5 : 0 ≤ ((m : ℝ) / 2) ^ (1 / 6 : ℝ) := Real.rpow_nonneg hx0 _
  have h2 : 3 * ((m : ℝ) / 2) ^ (1 / 3 : ℝ) ≤ (m : ℝ) / 8 + 4 := by
    have h0 : 0 ≤ ((m : ℝ) / 2) ^ (1 / 3 : ℝ) := Real.rpow_nonneg hx0 _
    have hc3 : (((m : ℝ) / 2) ^ (1 / 3 : ℝ)) ^ 3 = (m : ℝ) / 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx0]; norm_num
    generalize ((m : ℝ) / 2) ^ (1 / 3 : ℝ) = u at h0 hc3
    have : (m : ℝ) / 8 = u ^ 3 / 4 := by rw [hc3]; ring
    rw [this]
    nlinarith [mul_nonneg (sq_nonneg (u - 2)) (by linarith : (0 : ℝ) ≤ u + 4)]
  have e : ((3 * m - 5 + f.toNat : ℕ) : ℝ) = 3 * (m : ℝ) - 5 + (f.toNat : ℝ) := by
    rw [Nat.cast_add, Nat.cast_sub (by omega)]; push_cast; ring
  rw [e]
  unfold Fl3s Fl
  linarith

theorem Fl3s_step (m : ℕ) (hm : 201 ≤ m) : Fl3s m ≤ Fl3s (m - 1) + 3 := by
  have hmR : (201 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have e : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  unfold Fl3s Fl
  rw [e]
  generalize (m : ℝ) = x at hmR
  have hs0 : 0 ≤ Real.sqrt (2 * (x - 1)) := Real.sqrt_nonneg _
  have hs2 : Real.sqrt (2 * (x - 1)) ^ 2 = 2 * (x - 1) := Real.sq_sqrt (by linarith)
  have hsq : Real.sqrt (2 * x) ≤ Real.sqrt (2 * (x - 1)) + 1 / 20 := by
    generalize Real.sqrt (2 * (x - 1)) = s at hs0 hs2
    have hs : 20 ≤ s := by
      by_contra hc
      have : s < 20 := lt_of_not_ge hc
      nlinarith
    rw [Real.sqrt_le_iff]
    refine ⟨by linarith, ?_⟩
    nlinarith
  have hb : (0 : ℝ) ≤ (x - 1) / 2 := by linarith
  have hbx : (x - 1) / 2 ≤ x / 2 := by linarith
  have hu0 : 0 ≤ ((x - 1) / 2) ^ (1 / 3 : ℝ) := Real.rpow_nonneg hb _
  have hu3 : (((x - 1) / 2) ^ (1 / 3 : ℝ)) ^ 3 = (x - 1) / 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hb]; norm_num
  have hcb : (x / 2) ^ (1 / 3 : ℝ) ≤ ((x - 1) / 2) ^ (1 / 3 : ℝ) + 1 / 60 := by
    generalize ((x - 1) / 2) ^ (1 / 3 : ℝ) = u at hu0 hu3
    have hu : 4 ≤ u := by
      by_contra hc
      have h1 : u < 4 := lt_of_not_ge hc
      have : u ^ 3 < (4 : ℝ) ^ 3 := pow_lt_pow_left₀ h1 hu0 (by norm_num)
      norm_num at this
      linarith
    apply cbrt_le _ _ (by linarith) (by linarith)
    nlinarith
  have hp : (x / 2) ^ (5 / 18 : ℝ) ≤ ((x - 1) / 2) ^ (5 / 18 : ℝ) + 5 / 18 := by
    have hx1 : (0 : ℝ) < x - 1 := by linarith
    have hfac : x / 2 = (x - 1) / 2 * (1 + 1 / (x - 1)) := by field_simp; ring
    have hB := pow518_le ((x - 1) / 2) hb
    have hB0 : 0 ≤ ((x - 1) / 2) ^ (5 / 18 : ℝ) := Real.rpow_nonneg hb _
    have hbern := rpow_one_add_le_one_add_mul_self (s := 1 / (x - 1))
      (by have : (0 : ℝ) ≤ 1 / (x - 1) := by positivity
          linarith) (p := 5 / 18) (by norm_num) (by norm_num)
    have hs0' : (0 : ℝ) ≤ 1 + 1 / (x - 1) := by positivity
    rw [hfac, Real.mul_rpow hb hs0']
    generalize ((x - 1) / 2) ^ (5 / 18 : ℝ) = B at hB hB0
    have h1 : B * (1 + 1 / (x - 1)) ^ (5 / 18 : ℝ) ≤ B * (1 + 5 / 18 * (1 / (x - 1))) :=
      mul_le_mul_of_nonneg_left hbern hB0
    have h2 : B * (5 / 18 * (1 / (x - 1))) ≤ ((x - 1) / 2 + 1) * (5 / 18 * (1 / (x - 1))) :=
      mul_le_mul_of_nonneg_right hB (by positivity)
    have h3 : ((x - 1) / 2 + 1) * (5 / 18 * (1 / (x - 1))) ≤ 5 / 18 := by
      have : ((x - 1) / 2 + 1) * (5 / 18 * (1 / (x - 1))) = 5 / 18 * (1 / 2 + 1 / (x - 1)) := by
        field_simp
      rw [this]
      have : 1 / (x - 1) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hx1 (by norm_num)]; linarith
      nlinarith
    nlinarith [h1, h2, h3]
  have hm4 : ((x - 1) / 2) ^ (2 / 9 : ℝ) ≤ (x / 2) ^ (2 / 9 : ℝ) := Real.rpow_le_rpow hb hbx (by norm_num)
  have hm3 : ((x - 1) / 2) ^ (1 / 6 : ℝ) ≤ (x / 2) ^ (1 / 6 : ℝ) := Real.rpow_le_rpow hb hbx (by norm_num)
  linarith

/-- **Third-order floor with constant 3.** For every choice table, every size and both flags, with x = m/2,
    NcO ch m f ≥ 2m + sqrt(2m) + 3 x^(1/3) + 3 x^(5/18) - 24 x^(2/9) - 112 x^(1/6) - 50434 + [f]. -/
theorem nestedO_floor3s (ch : ℕ → Bool → Choice) :
    ∀ (m : ℕ) (f : Bool), Fl3s m + (f.toNat : ℝ) ≤ (NcO ch m f : ℝ) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro f
    obtain ⟨ρ, hρ0, hm, hsq, h13, h518, h29, h16⟩ := big_roots2 m
    have base := nestedO_floor ch m f
    by_cases hsmall : ρ < 7
    · have h5 : ρ ^ 5 ≤ (7 : ℝ) ^ 5 := pow_le_pow_left₀ hρ0 hsmall.le 5
      norm_num at h5
      have h4 : 0 ≤ ρ ^ 4 := by positivity
      have h3 : 0 ≤ ρ ^ 3 := by positivity
      unfold Fl3s
      rw [h518, h29, h16]
      linarith
    · have hρ : 7 ≤ ρ := le_of_not_gt hsmall
      have h18 : (7 : ℝ) ^ 18 ≤ ρ ^ 18 := pow_le_pow_left₀ (by norm_num) hρ 18
      have hm7R : (201 : ℝ) ≤ (m : ℝ) := by
        rw [hm]
        have : (201 : ℝ) ≤ (7 : ℝ) ^ 18 := by norm_num
        linarith
      have hm7 : 201 ≤ m := by exact_mod_cast hm7R
      have hmR : (0 : ℝ) < (m : ℝ) := by linarith
      have hfl : Fl3s m = 2 * (m : ℝ) + 2 * ρ ^ 9 + 3 * ρ ^ 6 + 3 * ρ ^ 5 - 24 * ρ ^ 4 - 112 * ρ ^ 3
          - 50434 := by
        unfold Fl3s Fl
        rw [h518, h29, h16, h13, hsq]; ring
      have hf1 : (f.toNat : ℝ) ≤ 1 := by cases f <;> simp
      rw [NcO_step ch m f (by omega)]
      cases hch : ch m f with
      | chain => exact chain_floor3s m f (by omega)
      | peel =>
        simp only [stepCostO]
        have h1 := ih (m - 1) (by omega) true
        have h2' := Fl3s_step m hm7
        have hd : (decide (2 ≤ m - 1)).toNat = 1 := by simp; omega
        rw [hd]
        push_cast
        simp only [Bool.toNat_true, Nat.cast_one] at h1
        linarith
      | grid k =>
        simp only [stepCostO]
        by_cases hg : gOK m k = true
        · rw [ite_eq_left hg]
          have hg' : 2 ≤ k ∧ k < m := by simpa [gOK] using hg
          obtain ⟨ha2, ham, hmk, _⟩ := ceil_facts m k hg'.1 hg'.2
          generalize (m + k - 1) / k = a at ha2 ham hmk ⊢
          have wa := part_floor3_6 ch a f
          have wk := part_floor3_6 ch k false
          have hmkR : (m : ℝ) ≤ (k : ℝ) * (a : ℝ) := by exact_mod_cast hmk
          have hcore := nested_core3s ρ hρ [(a : ℝ), (k : ℝ)]
            (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> exact Nat.cast_nonneg _)
            (by simp; nlinarith)
          simp only [List.sum_cons, List.sum_nil, List.map_cons, List.map_nil, add_zero] at hcore
          have e : ((m - a + (m - k) + NcO ch a f + NcO ch k false + 1 : ℕ) : ℝ)
              = (m : ℝ) - a + ((m : ℝ) - k) + (NcO ch a f : ℝ) + (NcO ch k false : ℝ) + 1 := by
            rw [Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_sub (by omega),
              Nat.cast_sub (by omega)]
            push_cast; ring
          rw [e, hfl]
          linarith
        · rw [ite_eq_right hg]
          exact chain_floor3s m f (by omega)
      | multi Q =>
        simp only [stepCostO]
        by_cases hg : mOK m Q = true
        · rw [ite_eq_left hg]
          have hcap : m ≤ cap Q := (mOK_spec hg).1
          have hnat := multi_nat (fun j => NcO ch j true) m Q f hcap
          have hcl := cap_lengths m Q hcap
          have e1 : (vlists m Q).map (fun Ls => NcO ch Ls.length true)
              = ((vlists m Q).map List.length).map (fun l => NcO ch l true) := by
            rw [List.map_map]; rfl
          have e2 : (vlists m Q).countP (fun Ls => decide (2 ≤ Ls.length))
              = ((vlists m Q).map List.length).countP (fun l => decide (2 ≤ l)) := by
            rw [List.countP_map]; rfl
          have e3 : (vlists m Q).length = ((vlists m Q).map List.length).length := by simp
          rw [e1, e2, e3] at hnat
          generalize mcostO (fun j => NcO ch j true) m Q f = cost at hnat ⊢
          generalize (vlists m Q).map List.length = F at hnat hcl
          have hsp := sum_part3 ch F
          have hclR : 2 * (m : ℝ) + (((F.map (fun l => l ^ 2)).sum : ℕ) : ℝ) ≤ ((F.sum : ℕ) : ℝ) ^ 2 := by
            exact_mod_cast hcl
          have hcore := nested_core3s ρ hρ (F.map (fun l : ℕ => (l : ℝ))) (cast_nonneg' F)
            (by rw [cast_sq_sum, cast_sum]; linarith)
          rw [cast_sum] at hcore
          have hnatR : 2 * (m : ℝ) + (((F.map (fun l => NcO ch l true)).sum : ℕ) : ℝ) + 5 * (F.length : ℝ)
              + ((F.countP (fun l => decide (2 ≤ l)) : ℕ) : ℝ) + (f.toNat : ℝ)
              ≤ (cost : ℝ) + ((F.sum : ℕ) : ℝ) + 13 := by exact_mod_cast hnat
          rw [hfl]
          linarith
        · rw [ite_eq_right hg]
          exact chain_floor3s m f (by omega)

#print axioms nested_core3s
#print axioms nestedO_floor3s
/-! ### Part 7: a three-level table with third-order constant 3 -/

/-- middle and inner level for parts of size up to q, with y1 = (q/2)^(1/6) ≥ 3 -/
theorem mid_choice (q : ℕ) (y1 : ℝ) (hy1pos : 0 < y1) (hy16 : y1 ^ 6 = (q : ℝ) / 2) (hy13 : 3 ≤ y1) :
    ∃ p1 q1 p2 q2 : ℕ, 2 * q ≤ (p1 * p1 - p1) * (q1 * q1) ∧ 2 * q1 ≤ (p2 * p2 - p2) * (q2 * q2) ∧
      q1 < q ∧ q2 < q1 ∧ ∃ w : ℝ, 0 ≤ w ∧ w ^ 3 ≤ 2 * y1 ^ 2 + 1 ∧
      (midB p1 q1 p2 q2 : ℝ) ≤ 2 * y1 ^ 3 + 3 * y1 ^ 2 + 75 * (y1 * w) + 150 * w + 14 * y1 + 22 := by
  have hy12 : (3 : ℝ) ^ 2 ≤ y1 ^ 2 := pow_le_pow_left₀ (by norm_num) hy13 2
  have hy14 : (3 : ℝ) ^ 4 ≤ y1 ^ 4 := pow_le_pow_left₀ (by norm_num) hy13 4
  norm_num at hy12 hy14
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := choice_gen (2 * y1 ^ 3) y1 (by positivity) hy1pos (⌈y1⌉₊ + 1)
    ⌈2 * y1 ^ 3 / Real.sqrt (((⌈y1⌉₊ + 1 : ℕ) : ℝ) * (((⌈y1⌉₊ + 1 : ℕ) : ℝ) - 1))⌉₊ rfl rfl
  generalize ⌈2 * y1 ^ 3 / Real.sqrt (((⌈y1⌉₊ + 1 : ℕ) : ℝ) * (((⌈y1⌉₊ + 1 : ℕ) : ℝ) - 1))⌉₊ = q1
    at b1 b4 b5 b6
  generalize ⌈y1⌉₊ + 1 = p1 at b1 b2 b3 b4
  have f1 : 2 * y1 ^ 3 / (2 * y1) = y1 ^ 2 := by
    rw [div_eq_iff (by positivity)]; ring
  have f2 : 2 * y1 ^ 3 / y1 = 2 * y1 ^ 2 := by
    rw [div_eq_iff hy1pos.ne']; ring
  rw [f1] at b4
  rw [f2] at b5
  have hq18R : (8 : ℝ) ≤ (q1 : ℝ) := by
    refine le_trans ?_ b6
    rw [le_div_iff₀ (by linarith)]
    have e3 : y1 ^ 3 = y1 * y1 ^ 2 := by ring
    have := mul_le_mul_of_nonneg_left hy12 hy1pos.le
    rw [e3]
    linarith
  have hq18 : 8 ≤ q1 := by exact_mod_cast hq18R
  have hq1qR : (q1 : ℝ) < (q : ℝ) := by
    have e6 : y1 ^ 6 = y1 ^ 2 * y1 ^ 4 := by ring
    have := mul_le_mul_of_nonneg_left hy14 (sq_nonneg y1)
    linarith
  have hq1q : q1 < q := by exact_mod_cast hq1qR
  have hcap1 : 2 * q ≤ (p1 * p1 - p1) * (q1 * q1) := by
    have e : (((p1 * p1 - p1) * (q1 * q1) : ℕ) : ℝ) = ((p1 : ℝ) * p1 - p1) * ((q1 : ℝ) * q1) := by
      rw [Nat.cast_mul ((p1 * p1 - p1)) (q1 * q1), Nat.cast_sub (Nat.le_mul_self p1)]
      push_cast
      ring
    have h : ((2 * q : ℕ) : ℝ) ≤ (((p1 * p1 - p1) * (q1 * q1) : ℕ) : ℝ) := by
      rw [e]
      push_cast
      have e2 : (2 * y1 ^ 3) ^ 2 = 4 * y1 ^ 6 := by ring
      rw [e2, hy16] at b1
      linarith
    exact_mod_cast h
  obtain ⟨p2, q2, hcap2, hq2q1, hinner⟩ := inner_choice q1 hq18
  refine ⟨p1, q1, p2, q2, hcap1, hcap2, hq1q, hq2q1, (q1 : ℝ) ^ (1 / 3 : ℝ), ?_, ?_, ?_⟩
  · exact Real.rpow_nonneg (by linarith) _
  · have hq10 : (0 : ℝ) ≤ (q1 : ℝ) := by linarith
    have hw3 : ((q1 : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = (q1 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hq10]
      norm_num
    rw [hw3]; exact b5
  · have hM : (midB p1 q1 p2 q2 : ℝ) = (p1 : ℝ) * q1 + (p1 : ℝ) * (innerB p2 q2 : ℝ) + 6 * (p1 : ℝ) + 2 := by
      unfold midB; push_cast; ring
    have hq10 : (0 : ℝ) ≤ (q1 : ℝ) := by linarith
    have hw0 : 0 ≤ (q1 : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_nonneg hq10 _
    have h43 : (q1 : ℝ) ^ (1 / 4 : ℝ) ≤ (q1 : ℝ) ^ (1 / 3 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have hsq1 : Real.sqrt (2 * (q1 : ℝ)) ≤ 2 * y1 + 1 := by
      rw [Real.sqrt_le_iff]
      exact ⟨by positivity, by nlinarith⟩
    rw [hM]
    generalize (q1 : ℝ) ^ (1 / 4 : ℝ) = w4 at h43 hinner
    generalize (q1 : ℝ) ^ (1 / 3 : ℝ) = w at hw0 h43 hinner ⊢
    generalize Real.sqrt (2 * (q1 : ℝ)) = sq at hsq1 hinner
    have hI : (innerB p2 q2 : ℝ) ≤ 2 * y1 + 3 + 75 * w := by linarith
    generalize (innerB p2 q2 : ℝ) = I at hI
    generalize (p1 : ℝ) = P1 at b2 b3 b4
    generalize (q1 : ℝ) = Q1 at b4 b5
    have hP10 : 0 ≤ P1 := by linarith
    have u1 : P1 * I ≤ P1 * (2 * y1 + 3 + 75 * w) := mul_le_mul_of_nonneg_left hI hP10
    have u2 : P1 * (2 * y1 + 3 + 75 * w) ≤ (y1 + 2) * (2 * y1 + 3 + 75 * w) :=
      mul_le_mul_of_nonneg_right b2 (by positivity)
    have e6 : (y1 + 2) * (2 * y1 + 3 + 75 * w) = 2 * y1 ^ 2 + 7 * y1 + 75 * (y1 * w) + 150 * w + 6 := by ring
    rw [e6] at u2
    linarith only [u1, u2, b4, b2]

/-- **A three-level table: 2n + sqrt(2n) + 3 x^(1/3) + 3 x^(5/18) + O(x^(7/27)), x = n/2** (count `Nc`). -/
theorem nested_sharp3 (n : ℕ) (hn : 1458000000 ≤ n) :
    ∃ ch : ℕ → Bool → Choice,
      (Nc ch n false : ℝ) ≤ 2 * (n : ℝ) + Real.sqrt (2 * (n : ℝ))
        + 3 * ((n : ℝ) / 2) ^ (1 / 3 : ℝ) + 3 * ((n : ℝ) / 2) ^ (5 / 18 : ℝ)
        + 1192 * ((n : ℝ) / 2) ^ (7 / 27 : ℝ) := by
  have hnR : (1458000000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < (n : ℝ) / 2 := by linarith
  have hr0 : 0 < ((n : ℝ) / 2) ^ (1 / 54 : ℝ) := Real.rpow_pos_of_pos hn0 _
  have hr54 : (((n : ℝ) / 2) ^ (1 / 54 : ℝ)) ^ 54 = (n : ℝ) / 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
  have h18 : ((n : ℝ) / 2) ^ (1 / 3 : ℝ) = (((n : ℝ) / 2) ^ (1 / 54 : ℝ)) ^ 18 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
  have h15 : ((n : ℝ) / 2) ^ (5 / 18 : ℝ) = (((n : ℝ) / 2) ^ (1 / 54 : ℝ)) ^ 15 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
  have h14 : ((n : ℝ) / 2) ^ (7 / 27 : ℝ) = (((n : ℝ) / 2) ^ (1 / 54 : ℝ)) ^ 14 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
  rw [h18, h15, h14]
  generalize ((n : ℝ) / 2) ^ (1 / 54 : ℝ) = r at hr0 hr54 ⊢
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = r ^ 9 := ⟨_, rfl⟩
  have hy0 : 0 < y := by rw [hy]; positivity
  have hy6 : y ^ 6 = (n : ℝ) / 2 := by rw [hy, ← hr54]; ring
  have hN : (n : ℝ) = 2 * y ^ 6 := by linarith
  have hy30 : (30 : ℝ) ≤ y := by
    by_contra hc
    have hlt : y < 30 := lt_of_not_ge hc
    have h6 : y ^ 6 < (30 : ℝ) ^ 6 := pow_lt_pow_left₀ hlt hy0.le (by norm_num)
    norm_num at h6
    linarith
  have hr1 : 1 ≤ r := by
    by_contra hc
    have hlt : r < 1 := lt_of_not_ge hc
    have : r ^ 9 < 1 := pow_lt_one₀ hr0.le hlt (by norm_num)
    linarith
  have hy2 : (30 : ℝ) ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ (by norm_num) hy30 2
  have hy4 : (30 : ℝ) ^ 4 ≤ y ^ 4 := pow_le_pow_left₀ (by norm_num) hy30 4
  norm_num at hy2 hy4
  have hy6' : y ^ 6 = y ^ 2 * y ^ 4 := by ring
  have hyr18 : y ^ 2 = r ^ 18 := by rw [hy]; ring
  have hs : Real.sqrt (2 * (n : ℝ)) = 2 * y ^ 3 := by
    have e : 2 * (n : ℝ) = (2 * y ^ 3) ^ 2 := by rw [hN]; ring
    rw [e, Real.sqrt_sq (by positivity)]
  rw [hs]
  -- top level
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := choice_gen (2 * y ^ 3) y (by positivity) hy0 (⌈y⌉₊ + 1)
    ⌈2 * y ^ 3 / Real.sqrt (((⌈y⌉₊ + 1 : ℕ) : ℝ) * (((⌈y⌉₊ + 1 : ℕ) : ℝ) - 1))⌉₊ rfl rfl
  generalize ⌈2 * y ^ 3 / Real.sqrt (((⌈y⌉₊ + 1 : ℕ) : ℝ) * (((⌈y⌉₊ + 1 : ℕ) : ℝ) - 1))⌉₊ = q at c1 c4 c5 c6
  generalize ⌈y⌉₊ + 1 = p at c1 c2 c3 c4
  have d1 : 2 * y ^ 3 / (2 * y) = y ^ 2 := by
    rw [div_eq_iff (by positivity)]; ring
  have d2 : 2 * y ^ 3 / y = 2 * y ^ 2 := by
    rw [div_eq_iff hy0.ne']; ring
  rw [d1] at c4
  rw [d2] at c5
  have hq1458R : (1458 : ℝ) ≤ (q : ℝ) := by
    refine le_trans ?_ c6
    rw [le_div_iff₀ (by linarith)]
    have e3 : y ^ 3 = y * y ^ 2 := by ring
    have := mul_le_mul_of_nonneg_left hy2 hy0.le
    rw [e3]
    linarith
  have hqnR : (q : ℝ) < (n : ℝ) := by
    have := mul_le_mul_of_nonneg_left hy4 (sq_nonneg y)
    linarith
  have hqn : q < n := by exact_mod_cast hqnR
  have hcap : 2 * n ≤ (p * p - p) * (q * q) := by
    have e : (((p * p - p) * (q * q) : ℕ) : ℝ) = ((p : ℝ) * p - p) * ((q : ℝ) * q) := by
      rw [Nat.cast_mul ((p * p - p)) (q * q), Nat.cast_sub (Nat.le_mul_self p)]
      push_cast
      ring
    have h : ((2 * n : ℕ) : ℝ) ≤ (((p * p - p) * (q * q) : ℕ) : ℝ) := by
      rw [e]
      push_cast
      have e2 : (2 * y ^ 3) ^ 2 = 4 * y ^ 6 := by ring
      rw [e2] at c1
      linarith
    exact_mod_cast h
  -- middle and inner level
  have hq0' : (0 : ℝ) < (q : ℝ) / 2 := by linarith
  have hy1pos : 0 < ((q : ℝ) / 2) ^ (1 / 6 : ℝ) := Real.rpow_pos_of_pos hq0' _
  have hy16 : (((q : ℝ) / 2) ^ (1 / 6 : ℝ)) ^ 6 = (q : ℝ) / 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq0'.le]; norm_num
  generalize ((q : ℝ) / 2) ^ (1 / 6 : ℝ) = y1 at hy1pos hy16
  have hy13 : (3 : ℝ) ≤ y1 := by
    by_contra hc
    have hlt : y1 < 3 := lt_of_not_ge hc
    have h6 : y1 ^ 6 < (3 : ℝ) ^ 6 := pow_lt_pow_left₀ hlt hy1pos.le (by norm_num)
    norm_num at h6
    linarith
  obtain ⟨p1, q1, p2, q2, hcap1, hcap2, hq1q, hq2q1, w, hw0, hw3, hMid⟩ := mid_choice q y1 hy1pos hy16 hy13
  refine ⟨threeTable n p q p1 q1 p2 q2, ?_⟩
  have hcore := nested_three_level n p q p1 q1 p2 q2 (by omega) hqn hq1q hq2q1 hcap hcap1 hcap2
  have hNc : (Nc (threeTable n p q p1 q1 p2 q2) n false : ℝ)
      ≤ 2 * (n : ℝ) + (p : ℝ) * q + (p : ℝ) * (midB p1 q1 p2 q2 : ℝ) + 6 * (p : ℝ) := by exact_mod_cast hcore
  generalize (midB p1 q1 p2 q2 : ℝ) = M at hMid hNc
  generalize (Nc (threeTable n p q p1 q1 p2 q2) n false : ℝ) = g at hNc ⊢
  generalize (p : ℝ) = P at c2 c3 c4 hNc
  generalize (q : ℝ) = Q' at c4 c5 hy16 hNc
  clear hcore hcap hcap1 hcap2 hq1q hq2q1 hqn hqnR hq1458R hq0' c1 c6 hn hnR
  -- everything through r
  have hr6 : (1 : ℝ) ≤ r ^ 6 := one_le_pow₀ hr1
  have hr12 : (1 : ℝ) ≤ r ^ 12 := one_le_pow₀ hr1
  have hv : y1 ^ 2 ≤ r ^ 6 + 1 / 6 := by
    by_contra hc
    have hlt : r ^ 6 + 1 / 6 < y1 ^ 2 := lt_of_not_ge hc
    have h3 : (r ^ 6 + 1 / 6) ^ 3 < (y1 ^ 2) ^ 3 := pow_lt_pow_left₀ hlt (by positivity) (by norm_num)
    have ea : (y1 ^ 2) ^ 3 = y1 ^ 6 := by ring
    have eb : (r ^ 6 + 1 / 6) ^ 3 = r ^ 18 + r ^ 12 / 2 + r ^ 6 / 12 + 1 / 216 := by ring
    rw [ea, eb, hy16] at h3
    linarith only [h3, c5, hyr18, hr12, hr6]
  have hy1r : y1 ≤ 13 / 12 * r ^ 3 := by
    by_contra hc
    have hlt : 13 / 12 * r ^ 3 < y1 := lt_of_not_ge hc
    have h2 : (13 / 12 * r ^ 3) ^ 2 < y1 ^ 2 := pow_lt_pow_left₀ hlt (by positivity) (by norm_num)
    have eb : (13 / 12 * r ^ 3) ^ 2 = 169 / 144 * r ^ 6 := by ring
    rw [eb] at h2
    linarith only [h2, hv, hr6]
  have hw : w ≤ 3 / 2 * r ^ 2 := by
    by_contra hc
    have hlt : 3 / 2 * r ^ 2 < w := lt_of_not_ge hc
    have h3 : (3 / 2 * r ^ 2) ^ 3 < w ^ 3 := pow_lt_pow_left₀ hlt (by positivity) (by norm_num)
    have eb : (3 / 2 * r ^ 2) ^ 3 = 27 / 8 * r ^ 6 := by ring
    rw [eb] at h3
    linarith only [h3, hw3, hv, hr6]
  have h2y1 : 2 * y1 ^ 3 ≤ 2 * y + 1 := by
    by_contra hc
    have hlt : 2 * y + 1 < 2 * y1 ^ 3 := lt_of_not_ge hc
    have h2 : (2 * y + 1) ^ 2 < (2 * y1 ^ 3) ^ 2 := pow_lt_pow_left₀ hlt (by positivity) (by norm_num)
    have ea : (2 * y1 ^ 3) ^ 2 = 4 * y1 ^ 6 := by ring
    have eb : (2 * y + 1) ^ 2 = 4 * y ^ 2 + 4 * y + 1 := by ring
    rw [ea, eb, hy16] at h2
    linarith only [h2, c5, hy30]
  have hP0 : 0 ≤ P := by linarith only [c3, hy0]
  have u3 : y1 * w ≤ 13 / 12 * r ^ 3 * (3 / 2 * r ^ 2) := mul_le_mul hy1r hw hw0 (by positivity)
  have p2' : r ^ 2 ≤ r ^ 5 := pow_le_pow_right₀ hr1 (by norm_num)
  have p3' : r ^ 3 ≤ r ^ 5 := pow_le_pow_right₀ hr1 (by norm_num)
  have p0' : 1 ≤ r ^ 5 := one_le_pow₀ hr1
  have hMb : M ≤ 2 * y + 3 * r ^ 6 + 387 * r ^ 5 := by
    have e5 : 13 / 12 * r ^ 3 * (3 / 2 * r ^ 2) = 13 / 8 * r ^ 5 := by ring
    rw [e5] at u3
    linarith only [hMid, u3, hv, hy1r, hw, h2y1, p2', p3', p0']
  have t1 : P * M ≤ P * (2 * y + 3 * r ^ 6 + 387 * r ^ 5) := mul_le_mul_of_nonneg_left hMb hP0
  have t2 : P * (2 * y + 3 * r ^ 6 + 387 * r ^ 5) ≤ (y + 2) * (2 * y + 3 * r ^ 6 + 387 * r ^ 5) :=
    mul_le_mul_of_nonneg_right c2 (by positivity)
  have k9 : r ^ 9 ≤ r ^ 14 := pow_le_pow_right₀ hr1 (by norm_num)
  have k6 : r ^ 6 ≤ r ^ 14 := pow_le_pow_right₀ hr1 (by norm_num)
  have k5 : r ^ 5 ≤ r ^ 14 := pow_le_pow_right₀ hr1 (by norm_num)
  have k0 : 1 ≤ r ^ 14 := one_le_pow₀ hr1
  have e7 : (y + 2) * (2 * y + 3 * r ^ 6 + 387 * r ^ 5)
      = 2 * y ^ 2 + 3 * r ^ 15 + 387 * r ^ 14 + 4 * y + 6 * r ^ 6 + 774 * r ^ 5 := by
    rw [hy]; ring
  rw [e7] at t2
  linarith only [t1, t2, c4, c2, hNc, k9, k6, k5, k0, hyr18, hy]

/-- the same table under the count with the one-gate OR step -/
theorem nestedO_sharp3 (n : ℕ) (hn : 1458000000 ≤ n) :
    ∃ ch : ℕ → Bool → Choice,
      (NcO ch n false : ℝ) ≤ 2 * (n : ℝ) + Real.sqrt (2 * (n : ℝ))
        + 3 * ((n : ℝ) / 2) ^ (1 / 3 : ℝ) + 3 * ((n : ℝ) / 2) ^ (5 / 18 : ℝ)
        + 1192 * ((n : ℝ) / 2) ^ (7 / 27 : ℝ) := by
  obtain ⟨ch, h⟩ := nested_sharp3 n hn
  refine ⟨ch, le_trans ?_ h⟩
  exact_mod_cast NcO_le_Nc ch n false

/-- **Three terms of the nested family.** With x = n/2 and n ≥ 1458000000: every choice table has at least
    2n + sqrt(2n) + 3 x^(1/3) + 3 x^(5/18) - 24 x^(2/9) - 112 x^(1/6) - 50434 gates under either count and
    either flag, and some table has at most 2n + sqrt(2n) + 3 x^(1/3) + 3 x^(5/18) + 1192 x^(7/27) under both
    counts. -/
theorem nestedO_three_terms (n : ℕ) (hn : 1458000000 ≤ n) :
    (∀ (ch : ℕ → Bool → Choice) (f : Bool),
      2 * (n : ℝ) + Real.sqrt (2 * (n : ℝ)) + 3 * ((n : ℝ) / 2) ^ (1 / 3 : ℝ)
        + 3 * ((n : ℝ) / 2) ^ (5 / 18 : ℝ) - 24 * ((n : ℝ) / 2) ^ (2 / 9 : ℝ)
        - 112 * ((n : ℝ) / 2) ^ (1 / 6 : ℝ) - 50434 ≤ (NcO ch n f : ℝ)
      ∧ (NcO ch n f : ℝ) ≤ (Nc ch n f : ℝ)) ∧
    (∃ ch : ℕ → Bool → Choice,
      (NcO ch n false : ℝ) ≤ (Nc ch n false : ℝ) ∧
      (Nc ch n false : ℝ) ≤ 2 * (n : ℝ) + Real.sqrt (2 * (n : ℝ))
        + 3 * ((n : ℝ) / 2) ^ (1 / 3 : ℝ) + 3 * ((n : ℝ) / 2) ^ (5 / 18 : ℝ)
        + 1192 * ((n : ℝ) / 2) ^ (7 / 27 : ℝ)) := by
  refine ⟨fun ch f => ⟨?_, by exact_mod_cast NcO_le_Nc ch n f⟩, ?_⟩
  · have h := nestedO_floor3s ch n f
    have hf : (0 : ℝ) ≤ (f.toNat : ℝ) := Nat.cast_nonneg _
    unfold Fl3s Fl at h
    linarith
  · obtain ⟨ch, h⟩ := nested_sharp3 n hn
    exact ⟨ch, by exact_mod_cast NcO_le_Nc ch n false, h⟩

#print axioms nested_sharp3
#print axioms nestedO_sharp3
#print axioms nestedO_three_terms
#print axioms nested_sharp
#print axioms nestedO_sharp
#print axioms nested_floor
#print axioms nestedO_second_order
end T2OrSecond
