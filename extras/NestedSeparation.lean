import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Sqrt
import Bound.T2Build10
import Bound.T2Build11
import Bound.T2Nested5
/-! The nested family beats the paper's gate-list family for large n (needs Mathlib).

    `nested_real`: for n ≥ 1.28·10^44 some choice table `ch` has
        Nc ch n false ≤ 2n + sqrt(2n) + (27/8) y² + 15 y + 20,   y = (n/2)^(1/6)
    (so (27/8) 2^(-1/3) n^(1/3) = 2.68 n^(1/3) in second order; the table is the two-level one of
    `Bound/T2Nested5.lean`: p parts of q vertices, each part again multipartite).
    `nested_beats_family`: for such n that table has `Nc ch n false < G n Q` for EVERY size list Q with
    `n ≤ cap Q`.  Both counts are exact gate counts of kernel-checked threshold-2 circuits
    (`t2_nested_exact`, `t2_upper_exact`).  This compares two constructions; it says nothing about lower bounds
    for circuits in general, and the threshold 1.28·10^44 comes from crude constants, not from the true crossover.

    Parts 1 and 2 repeat `extras/FamilyFloor.lean` verbatim (`G_floor`; the Mathlib build script writes no olean,
    so it cannot be imported); Part 3 repeats `isqrt_real` and `bracket_le` of `extras/SharpUpper.lean`. -/
namespace T2Sep

theorem pointwise (c m : ℝ) (hc : 0 ≤ c) (hm : 0 ≤ m) :
    3 * c * m - c ^ 3 * m ^ 2 ≤ 2 * Real.sqrt m := by
  have hu : 0 ≤ Real.sqrt m := Real.sqrt_nonneg m
  have hsq : Real.sqrt m ^ 2 = m := Real.sq_sqrt hm
  generalize Real.sqrt m = u at hu hsq
  subst hsq
  have h : 0 ≤ u * ((c * u - 1) ^ 2 * (c * u + 2)) :=
    mul_nonneg hu (mul_nonneg (sq_nonneg _) (by positivity))
  nlinarith [h]

theorem sum_pointwise (c : ℝ) (hc : 0 ≤ c) : ∀ ms : List ℝ, (∀ m ∈ ms, 0 ≤ m) →
    3 * c * ms.sum - c ^ 3 * (ms.map (fun m => m ^ 2)).sum ≤ (ms.map (fun m => 2 * Real.sqrt m)).sum
  | [], _ => by simp
  | a :: l, h => by
    have ih := sum_pointwise c hc l (fun m hm => h m (List.mem_cons_of_mem _ hm))
    have ha := pointwise c a hc (h a List.mem_cons_self)
    simp only [List.sum_cons, List.map_cons]
    nlinarith [ih, ha]

theorem sum_nonneg' : ∀ ms : List ℝ, 0 ≤ (ms.map (fun m => 2 * Real.sqrt m)).sum
  | [] => by simp
  | a :: l => by
    have := sum_nonneg' l
    have := Real.sqrt_nonneg a
    simp only [List.sum_cons, List.map_cons]
    linarith

theorem list_sum_nonneg : ∀ ms : List ℝ, (∀ m ∈ ms, 0 ≤ m) → 0 ≤ ms.sum
  | [], _ => by simp
  | a :: l, h => by
    have := list_sum_nonneg l (fun m hm => h m (List.mem_cons_of_mem _ hm))
    have := h a List.mem_cons_self
    simp only [List.sum_cons]
    linarith

/-- **Family floor, analytic core.** -/
theorem family_floor (n : ℝ) (hn : 0 < n) (ms : List ℝ) (hpos : ∀ m ∈ ms, 0 ≤ m)
    (hcap : 2 * n + (ms.map (fun m => m ^ 2)).sum ≤ ms.sum ^ 2) :
    Real.sqrt (2 * n) + 3 * n ^ (1 / 3 : ℝ) ≤ ms.sum + (ms.map (fun m => 2 * Real.sqrt m)).sum := by
  have hN0 : 0 < Real.sqrt (2 * n) := Real.sqrt_pos.mpr (by linarith)
  have hN2 : Real.sqrt (2 * n) ^ 2 = 2 * n := Real.sq_sqrt (by linarith)
  have ht0 : 0 < n ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hn _
  have ht3 : (n ^ (1 / 3 : ℝ)) ^ 3 = n := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn.le]; norm_num
  generalize Real.sqrt (2 * n) = N at hN0 hN2 ⊢
  generalize n ^ (1 / 3 : ℝ) = t at ht0 ht3 ⊢
  have hV0 := list_sum_nonneg ms hpos
  have hT0 := sum_nonneg' ms
  have hS0 : 0 ≤ (ms.map (fun m => m ^ 2)).sum := by
    have : ∀ l : List ℝ, 0 ≤ (l.map (fun m => m ^ 2)).sum := by
      intro l
      induction l with
      | nil => simp
      | cons a l ih => simp only [List.sum_cons, List.map_cons]; nlinarith [sq_nonneg a]
    exact this ms
  -- c = t / N:  c N = t,  c^3 (2N) = 1
  obtain ⟨c, hc0, hcN, hc3⟩ : ∃ c : ℝ, 0 < c ∧ c * N = t ∧ c ^ 3 * (2 * N) = 1 := by
    refine ⟨t / N, div_pos ht0 hN0, by field_simp, ?_⟩
    have hNne : N ≠ 0 := ne_of_gt hN0
    field_simp
    nlinarith [ht3, hN2]
  have hsum := sum_pointwise c hc0.le ms hpos
  generalize ms.sum = V at hV0 hcap hsum ⊢
  generalize (ms.map (fun m => 2 * Real.sqrt m)).sum = T at hT0 hsum ⊢
  generalize (ms.map (fun m => m ^ 2)).sum = S at hS0 hcap hsum
  have hVN : N ≤ V := by
    by_contra hlt
    have hlt' : V < N := lt_of_not_ge hlt
    nlinarith
  have hc3pos : 0 < c ^ 3 := by positivity
  -- T ≥ 3 c V - c^3 (V^2 - N^2)
  have hT : 3 * c * V - c ^ 3 * (V ^ 2 - N ^ 2) ≤ T := by nlinarith
  rw [← hcN]
  by_cases hcase : c ^ 2 * (V - N) ≤ 3
  · -- V + T - N - 3cN ≥ c (V-N) (3 - c^2 (V-N)) ≥ 0
    have h1 : 0 ≤ c * (V - N) * (3 - c ^ 2 * (V - N)) :=
      mul_nonneg (mul_nonneg hc0.le (by linarith)) (by linarith)
    have e : 3 * c * V - c ^ 3 * (V ^ 2 - N ^ 2) - 3 * (c * N) + (V - N) * (c ^ 3 * (2 * N))
        = c * (V - N) * (3 - c ^ 2 * (V - N)) := by ring
    rw [hc3] at e
    linarith
  · have hgt : 3 < c ^ 2 * (V - N) := lt_of_not_ge hcase
    have h32 : c ^ 2 * (3 * (c * N)) = 3 / 2 := by
      have : c ^ 2 * (3 * (c * N)) = 3 / 2 * (c ^ 3 * (2 * N)) := by ring
      rw [this, hc3]; ring
    have hc2 : 0 < c ^ 2 := by positivity
    have : 3 * (c * N) ≤ V - N := by
      by_contra hh
      have hh' : V - N < 3 * (c * N) := lt_of_not_ge hh
      have := mul_lt_mul_of_pos_left hh' hc2
      linarith
    linarith

#print axioms family_floor

/-! ### Part 2: links to the Lean count `G` -/
open T2Build

theorem P_ge : ∀ m : ℕ, 2 ≤ m → 2 * (m : ℝ) + 2 * Real.sqrt m ≤ (Pc m : ℝ) + 6 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro h2
    have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    by_cases h8 : m ≤ 8
    · have e := P_base m h2 h8
      have e' : (Pc m : ℝ) = 3 * (m : ℝ) - 5 := by
        rw [e, Nat.cast_sub (by omega)]; push_cast; ring
      have hs := Real.sq_sqrt hm
      nlinarith [sq_nonneg (Real.sqrt m - 1)]
    · have h9 : 9 ≤ m := by omega
      obtain ⟨ha2, ham, hb2, hbm, hab, _⟩ := dims_spec m h9
      have g := P_grid m h9
      have iha := ih _ ham ha2
      have ihb := ih _ hbm hb2
      have gR : (Pc m : ℝ) + (dimA m : ℝ) + (dimB m : ℝ)
          = 2 * (m : ℝ) + (Pc (dimA m) : ℝ) + (Pc (dimB m) : ℝ) + 1 := by exact_mod_cast g
      have habR : (m : ℝ) ≤ (dimB m : ℝ) * (dimA m : ℝ) := by exact_mod_cast hab
      have ha2R : (2 : ℝ) ≤ (dimA m : ℝ) := by exact_mod_cast ha2
      have hb2R : (2 : ℝ) ≤ (dimB m : ℝ) := by exact_mod_cast hb2
      have hsm : Real.sqrt m ≤ ((dimA m : ℝ) + (dimB m : ℝ)) / 2 := by
        rw [Real.sqrt_le_iff]
        refine ⟨by linarith, by nlinarith [sq_nonneg ((dimA m : ℝ) - (dimB m : ℝ))]⟩
      have hsa : (5 / 4 : ℝ) ≤ Real.sqrt (dimA m : ℝ) := Real.le_sqrt_of_sq_le (by norm_num; linarith)
      have hsb : (5 / 4 : ℝ) ≤ Real.sqrt (dimB m : ℝ) := Real.le_sqrt_of_sq_le (by norm_num; linarith)
      linarith

theorem Rc_ge (m : ℕ) : 2 * (m : ℝ) + 2 * Real.sqrt m ≤ (Rc m : ℝ) + 5 := by
  rcases Nat.lt_or_ge m 2 with h | h
  · have h0 : Rc 0 = 0 := rfl
    have hm : m = 0 ∨ m = 1 := by omega
    rcases hm with rfl | rfl
    · rw [h0]; simp
    · rw [R_one]; simp; norm_num
  · have := P_ge m h
    rw [R_eq m h]; push_cast; linarith

theorem sum_Rc : ∀ F : List ℕ,
    2 * ((F.sum : ℕ) : ℝ) + ((F.map (fun m : ℕ => (m : ℝ))).map (fun m => 2 * Real.sqrt m)).sum
      ≤ (((F.map Rc).sum : ℕ) : ℝ) + 5 * (F.length : ℝ)
  | [] => by simp
  | a :: l => by
    have ih := sum_Rc l
    have ha := Rc_ge a
    simp only [List.sum_cons, List.map_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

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

/-- **Floor for the family.** Every member of the gate-list family has at least
    2n + sqrt(2n) + 3 n^(1/3) - 13 gates. -/
theorem G_floor (n : ℕ) (Q : List ℕ) (hn : 1 ≤ n) (hcap : n ≤ cap Q) :
    2 * (n : ℝ) + Real.sqrt (2 * (n : ℝ)) + 3 * (n : ℝ) ^ (1 / 3 : ℝ) - 13 ≤ (G n Q : ℝ) := by
  rw [G_eq_arith n Q hcap]
  have hG : ∀ F : List ℕ, 2 * n + (F.map Rc).sum + 5 * F.length ≤
      (2 * n - F.sum + (F.map Rc).sum + (5 * F.length - 13)
        + (F.countP (fun m => decide (2 ≤ m)) + (if 3 ≤ F.length then 1 else 0) - 1)) + F.sum + 13 := by
    intro F; omega
  have hG' : 2 * n + (((usedList n Q).filter (fun m => decide (0 < m))).map Rc).sum
      + 5 * ((usedList n Q).filter (fun m => decide (0 < m))).length
      ≤ Garith n Q + ((usedList n Q).filter (fun m => decide (0 < m))).sum + 13 := by
    unfold Garith; exact hG _
  generalize hF : (usedList n Q).filter (fun m => decide (0 < m)) = F at hG'
  have hsum : F.sum = ∑ k ∈ Finset.range Q.length, usedK n Q k := by
    have := filter_sum id rfl (usedList n Q)
    rw [hF] at this
    simp only [List.map_id] at this
    rw [this]
    have := lsum (usedK n Q) id Q.length
    simpa [usedList] using this
  have hsq : (F.map (fun m => m ^ 2)).sum = ∑ k ∈ Finset.range Q.length, usedK n Q k ^ 2 := by
    have := filter_sum (fun m => m ^ 2) rfl (usedList n Q)
    rw [hF] at this
    rw [this]
    exact lsum (usedK n Q) (fun m => m ^ 2) Q.length
  have hc := cap_used n Q hcap
  rw [← hsum, ← hsq] at hc
  have hcR : 2 * (n : ℝ) + (((F.map (fun m => m ^ 2)).sum : ℕ) : ℝ) ≤ ((F.sum : ℕ) : ℝ) ^ 2 := by
    exact_mod_cast hc
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hfl := family_floor (n : ℝ) hnR (F.map (fun m : ℕ => (m : ℝ))) (cast_nonneg' F)
    (by rw [cast_sq_sum, cast_sum]; exact hcR)
  rw [cast_sum] at hfl
  have hR := sum_Rc F
  have hGR : 2 * (n : ℝ) + (((F.map Rc).sum : ℕ) : ℝ) + 5 * (F.length : ℝ)
      ≤ (Garith n Q : ℝ) + ((F.sum : ℕ) : ℝ) + 13 := by exact_mod_cast hG'
  linarith

#print axioms G_floor

/-! ### Part 3: the two-level nested table in real numbers -/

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

/-- **The two-level nested table, real form.** -/
theorem nested_real (n : ℕ) (hn : 128 * 10 ^ 42 ≤ n) :
    ∃ ch : ℕ → Bool → Choice,
      (Nc ch n false : ℝ) ≤ 2 * (n : ℝ) + Real.sqrt (2 * (n : ℝ))
        + 27 / 8 * (((n : ℝ) / 2) ^ (1 / 6 : ℝ)) ^ 2 + 15 * ((n : ℝ) / 2) ^ (1 / 6 : ℝ) + 20 := by
  have hnR : ((128 : ℝ) * 10 ^ 42) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < (n : ℝ) / 2 := by
    have : (0 : ℝ) < (128 : ℝ) * 10 ^ 42 := by positivity
    linarith
  have hy0 : 0 < ((n : ℝ) / 2) ^ (1 / 6 : ℝ) := Real.rpow_pos_of_pos hn0 _
  have hy6 : (((n : ℝ) / 2) ^ (1 / 6 : ℝ)) ^ 6 = (n : ℝ) / 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
    norm_num
  generalize ((n : ℝ) / 2) ^ (1 / 6 : ℝ) = y at hy0 hy6 ⊢
  have hN : (n : ℝ) = 2 * y ^ 6 := by linarith
  have hy : (2 : ℝ) * 10 ^ 7 ≤ y := by
    by_contra hc
    have hlt : y < 2 * 10 ^ 7 := lt_of_not_ge hc
    have h6 : y ^ 6 < ((2 : ℝ) * 10 ^ 7) ^ 6 := pow_lt_pow_left₀ hlt hy0.le (by norm_num)
    have h7 : ((2 : ℝ) * 10 ^ 7) ^ 6 = 64 * 10 ^ 42 := by norm_num
    rw [h7] at h6
    linarith
  have hy2 : (4 : ℝ) * 10 ^ 14 ≤ y ^ 2 := by nlinarith
  have hy3 : y ^ 3 = y * y ^ 2 := by ring
  have hy4 : (2 : ℝ) ≤ y ^ 4 := by nlinarith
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
    have : y ^ 2 * 2 ≤ y ^ 2 * y ^ 4 := mul_le_mul_of_nonneg_left hy4 (sq_nonneg y)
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
  -- cube root of q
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
  have hw : w ≤ y / 200 := by
    by_contra hc
    have hlt : y / 200 < w := lt_of_not_ge hc
    have h3 : (y / 200) ^ 3 < w ^ 3 := pow_lt_pow_left₀ hlt (by positivity) (by norm_num)
    have e : (y / 200) ^ 3 = y * y ^ 2 / 8000000 := by ring
    rw [e, hw3] at h3
    nlinarith
  have hI : (innerB p' q' : ℝ) ≤ 2 * y + 3 + 75 * w := by linarith
  generalize (innerB p' q' : ℝ) = I at hI hNc
  generalize (Nc (twoTable n p q p' q') n false : ℝ) = g at hNc ⊢
  generalize (p : ℝ) = P at c2 c3 c4 hNc
  generalize (q : ℝ) = Q' at c4 c5 hNc
  have hP0 : 0 ≤ P := by linarith
  have t1 := mul_le_mul_of_nonneg_left hI hP0
  have t2 : P * (2 * y + 10 + 75 * w) ≤ (y + 2) * (2 * y + 10 + 75 * w) :=
    mul_le_mul_of_nonneg_right c2 (by positivity)
  have t3 : 75 * (y + 2) * w ≤ 75 * (y + 2) * (y / 200) :=
    mul_le_mul_of_nonneg_left hw (by positivity)
  nlinarith [t1, t2, t3, c4, hNc]

/-- **Separation.** For n ≥ 1.28·10^44 a nested table uses strictly fewer gates than every member of the
    paper's gate-list family. -/
theorem nested_beats_family (n : ℕ) (hn : 128 * 10 ^ 42 ≤ n) :
    ∃ ch : ℕ → Bool → Choice, ∀ Q : List ℕ, n ≤ cap Q → Nc ch n false < G n Q := by
  obtain ⟨ch, hch⟩ := nested_real n hn
  refine ⟨ch, fun Q hQ => ?_⟩
  have hfl := G_floor n Q (by omega) hQ
  have hnR : ((128 : ℝ) * 10 ^ 42) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < (n : ℝ) / 2 := by
    have : (0 : ℝ) < (128 : ℝ) * 10 ^ 42 := by positivity
    linarith
  have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
  have hy0 : 0 < ((n : ℝ) / 2) ^ (1 / 6 : ℝ) := Real.rpow_pos_of_pos hn0 _
  have hy6 : (((n : ℝ) / 2) ^ (1 / 6 : ℝ)) ^ 6 = (n : ℝ) / 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
    norm_num
  have ht0 : 0 ≤ (n : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_nonneg hnpos.le _
  have ht3 : ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = (n : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hnpos.le]
    norm_num
  generalize ((n : ℝ) / 2) ^ (1 / 6 : ℝ) = y at hy0 hy6 hch
  generalize (n : ℝ) ^ (1 / 3 : ℝ) = t at ht0 ht3 hfl
  have hy : (2 : ℝ) * 10 ^ 7 ≤ y := by
    by_contra hc
    have hlt : y < 2 * 10 ^ 7 := lt_of_not_ge hc
    have h6 : y ^ 6 < ((2 : ℝ) * 10 ^ 7) ^ 6 := pow_lt_pow_left₀ hlt hy0.le (by norm_num)
    have h7 : ((2 : ℝ) * 10 ^ 7) ^ 6 = 64 * 10 ^ 42 := by norm_num
    rw [h7] at h6
    linarith
  have ht : 5 / 4 * y ^ 2 ≤ t := by
    by_contra hc
    have hlt : t < 5 / 4 * y ^ 2 := lt_of_not_ge hc
    have h3 : t ^ 3 < (5 / 4 * y ^ 2) ^ 3 := pow_lt_pow_left₀ hlt ht0 (by norm_num)
    have e : (5 / 4 * y ^ 2) ^ 3 = 125 / 64 * y ^ 6 := by ring
    rw [e, ht3, hy6] at h3
    linarith
  have hlt : (Nc ch n false : ℝ) < (G n Q : ℝ) := by nlinarith
  exact_mod_cast hlt

#print axioms nested_real
#print axioms nested_beats_family
end T2Sep
