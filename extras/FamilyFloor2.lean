import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Sqrt
import Bound.T2Build10
import Bound.T2Build11
/-! The n^(1/4) term of the gate-list family `G n Q` is really there (needs Mathlib).

      `G_floor2 : 2^21 ≤ n → n ≤ cap Q → 2n + sqrt(2n) + 3 n^(1/3) + sqrt(sqrt(2n)) / 3 - 13 ≤ G n Q`

    for every size list Q.  With `G_sharp_fourth` of `extras/SharpUpper.lean` (some Q has
    `G n Q ≤ 2n + sqrt(2n) + 3 n^(1/3) + 72 n^(1/4)`) the minimum over Q of `G n Q` is
    `2n + sqrt(2n) + 3 n^(1/3) + Θ(n^(1/4))`; in particular it is NOT `2n + sqrt(2n) + 3 n^(1/3) + O(1)`.
    A statement about the count `G` of this construction only, not about circuits in general.

    The file repeats Parts 1 and 2 of `extras/FamilyFloor.lean` verbatim (it cannot be imported: the Mathlib
    build script writes no olean) and then adds Part 3:
    `P_ge2` (P(m) ≥ 2m + 2 sqrt m + 4 m^(1/4) - 11: one grid level on top of `P_ge`),
    `pointwise2` (for 0 ≤ c ≤ 1/16:  2 sqrt m + max(0, 4 m^(1/4) - 5) ≥ 3cm - c³m² + (c sqrt c / 2) m),
    `family_floor2`, `G_floor2`. -/
namespace T2Floor2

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

/-! ### Part 3: the n^(1/4) term -/

/-- per-part charge: 2 sqrt m + max(0, 4 m^(1/4) - 5) -/
noncomputable def phi (m : ℝ) : ℝ := 2 * Real.sqrt m + max 0 (4 * Real.sqrt (Real.sqrt m) - 5)

theorem phi_nonneg (m : ℝ) : 0 ≤ phi m := by
  unfold phi
  have := Real.sqrt_nonneg m
  have := le_max_left (0 : ℝ) (4 * Real.sqrt (Real.sqrt m) - 5)
  linarith

theorem pointwise2 (c m : ℝ) (hc0 : 0 ≤ c) (hc : c ≤ 1 / 16) (hm : 0 ≤ m) :
    3 * c * m - c ^ 3 * m ^ 2 + c * Real.sqrt c / 2 * m ≤ phi m := by
  unfold phi
  have hk0 : 0 ≤ Real.sqrt c := Real.sqrt_nonneg c
  have hk2 : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc0
  generalize Real.sqrt c = k at hk0 hk2
  subst hk2
  have hk : k ≤ 1 / 4 := by
    by_contra h
    have hlt : 1 / 4 < k := lt_of_not_ge h
    nlinarith
  have hu0 : 0 ≤ Real.sqrt m := Real.sqrt_nonneg m
  have hu2 : Real.sqrt m ^ 2 = m := Real.sq_sqrt hm
  generalize Real.sqrt m = u at hu0 hu2 ⊢
  subst hu2
  have hv0 : 0 ≤ Real.sqrt u := Real.sqrt_nonneg u
  have hv2 : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu0
  generalize Real.sqrt u = v at hv0 hv2 ⊢
  subst hv2
  have hmax0 := le_max_left (0 : ℝ) (4 * v - 5)
  have hmax1 := le_max_right (0 : ℝ) (4 * v - 5)
  generalize max (0 : ℝ) (4 * v - 5) = M at hmax0 hmax1 ⊢
  have hz0 : 0 ≤ k * v := mul_nonneg hk0 hv0
  have hzv : k * v ≤ v / 4 := by nlinarith
  have ident : 2 * v ^ 2 - 3 * k ^ 2 * (v ^ 2) ^ 2 + (k ^ 2) ^ 3 * ((v ^ 2) ^ 2) ^ 2
      = v ^ 2 * (((k * v) ^ 2 - 1) ^ 2 * ((k * v) ^ 2 + 2)) := by ring
  have ident2 : k ^ 2 * k / 2 * (v ^ 2) ^ 2 = v ^ 2 * (k / 2 * (k * v) ^ 2) := by ring
  have ident3 : k ^ 2 * k / 2 * (v ^ 2) ^ 2 = (k * v) ^ 3 / 2 * v := by ring
  generalize k * v = z at hz0 hzv ident ident2 ident3
  have hv2n : 0 ≤ v ^ 2 := sq_nonneg v
  have hz2 : 0 ≤ z ^ 2 := sq_nonneg z
  have hW0 : 0 ≤ (z ^ 2 - 1) ^ 2 * (z ^ 2 + 2) := by positivity
  have far : z ^ 2 / 8 ≤ (z ^ 2 - 1) ^ 2 * (z ^ 2 + 2) →
      3 * k ^ 2 * (v ^ 2) ^ 2 - (k ^ 2) ^ 3 * ((v ^ 2) ^ 2) ^ 2 + k ^ 2 * k / 2 * (v ^ 2) ^ 2 ≤ 2 * v ^ 2 + M := by
    intro hfar
    have h1 : k / 2 * z ^ 2 ≤ z ^ 2 / 8 := by nlinarith
    have h2 : v ^ 2 * (k / 2 * z ^ 2) ≤ v ^ 2 * ((z ^ 2 - 1) ^ 2 * (z ^ 2 + 2)) :=
      mul_le_mul_of_nonneg_left (le_trans h1 hfar) hv2n
    linarith
  rcases le_or_gt z (4 / 5) with hzl | hzl
  · apply far
    have h1 : z ^ 2 ≤ 16 / 25 := by nlinarith
    have h2 : (81 : ℝ) / 625 ≤ (z ^ 2 - 1) ^ 2 := by nlinarith
    nlinarith
  · rcases le_or_gt (6 / 5) z with hzr | hzr
    · apply far
      have h1 : (36 : ℝ) / 25 ≤ z ^ 2 := by nlinarith
      have h2 : (121 : ℝ) / 625 ≤ (z ^ 2 - 1) ^ 2 := by nlinarith
      nlinarith
    · -- 4/5 < z < 6/5: the fourth-root term pays
      have hv : 16 / 5 < v := by linarith
      have hz3 : z ^ 3 < 216 / 125 := by
        have := pow_lt_pow_left₀ hzr hz0 (by norm_num : (3 : ℕ) ≠ 0)
        norm_num at this
        linarith
      have h3 : z ^ 3 / 2 * v ≤ 108 / 125 * v := by nlinarith
      have h4 : 0 ≤ v ^ 2 * ((z ^ 2 - 1) ^ 2 * (z ^ 2 + 2)) := mul_nonneg hv2n hW0
      linarith

theorem sum_pointwise2 (c : ℝ) (hc0 : 0 ≤ c) (hc : c ≤ 1 / 16) : ∀ ms : List ℝ, (∀ m ∈ ms, 0 ≤ m) →
    3 * c * ms.sum - c ^ 3 * (ms.map (fun m => m ^ 2)).sum + c * Real.sqrt c / 2 * ms.sum ≤ (ms.map phi).sum
  | [], _ => by simp
  | a :: l, h => by
    have ih := sum_pointwise2 c hc0 hc l (fun m hm => h m (List.mem_cons_of_mem _ hm))
    have ha := pointwise2 c a hc0 hc (h a List.mem_cons_self)
    simp only [List.sum_cons, List.map_cons]
    nlinarith [ih, ha]

theorem sum_phi_nonneg : ∀ ms : List ℝ, 0 ≤ (ms.map phi).sum
  | [] => by simp
  | a :: l => by
    have := sum_phi_nonneg l
    have := phi_nonneg a
    simp only [List.sum_cons, List.map_cons]
    linarith

/-- **Family floor with the fourth-root term, analytic core.** -/
theorem family_floor2 (n : ℝ) (hn : 0 < n) (hbig : 2048 ≤ Real.sqrt (2 * n)) (ms : List ℝ)
    (hpos : ∀ m ∈ ms, 0 ≤ m) (hcap : 2 * n + (ms.map (fun m => m ^ 2)).sum ≤ ms.sum ^ 2) :
    Real.sqrt (2 * n) + 3 * n ^ (1 / 3 : ℝ) + Real.sqrt (Real.sqrt (2 * n)) / 3
      ≤ ms.sum + (ms.map phi).sum := by
  have hN0 : 0 < Real.sqrt (2 * n) := Real.sqrt_pos.mpr (by linarith)
  have hN2 : Real.sqrt (2 * n) ^ 2 = 2 * n := Real.sq_sqrt (by linarith)
  have ht0 : 0 < n ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hn _
  have ht3 : (n ^ (1 / 3 : ℝ)) ^ 3 = n := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn.le]; norm_num
  generalize Real.sqrt (2 * n) = N at hN0 hN2 hbig ⊢
  generalize n ^ (1 / 3 : ℝ) = t at ht0 ht3 ⊢
  have hV0 := list_sum_nonneg ms hpos
  have hT0 := sum_phi_nonneg ms
  have hS0 : 0 ≤ (ms.map (fun m => m ^ 2)).sum := by
    have : ∀ l : List ℝ, 0 ≤ (l.map (fun m => m ^ 2)).sum := by
      intro l
      induction l with
      | nil => simp
      | cons a l ih => simp only [List.sum_cons, List.map_cons]; nlinarith [sq_nonneg a]
    exact this ms
  obtain ⟨c, hc0, hcN, hc3⟩ : ∃ c : ℝ, 0 < c ∧ c * N = t ∧ c ^ 3 * (2 * N) = 1 := by
    refine ⟨t / N, div_pos ht0 hN0, by field_simp, ?_⟩
    have hNne : N ≠ 0 := ne_of_gt hN0
    field_simp
    nlinarith [ht3, hN2]
  have hc16 : c ≤ 1 / 16 := by
    by_contra h
    have hlt : 1 / 16 < c := lt_of_not_ge h
    have h3 : (1 / 16 : ℝ) ^ 3 < c ^ 3 := pow_lt_pow_left₀ hlt (by norm_num) (by norm_num)
    nlinarith
  have hsum := sum_pointwise2 c hc0.le hc16 ms hpos
  -- the gain: (c sqrt c / 2) N ≥ sqrt N / 3, and it is at most c N
  have hk0 : 0 ≤ Real.sqrt c := Real.sqrt_nonneg c
  have hk2 : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc0.le
  have hs0 : 0 ≤ Real.sqrt N := Real.sqrt_nonneg N
  have hs2 : Real.sqrt N ^ 2 = N := Real.sq_sqrt hN0.le
  generalize Real.sqrt c = k at hk0 hk2 hsum
  generalize Real.sqrt N = s at hs0 hs2 ⊢
  have hks : (7 : ℝ) / 10 ≤ k ^ 3 * s := by
    by_contra h
    have hlt : k ^ 3 * s < 7 / 10 := lt_of_not_ge h
    have h2 : (k ^ 3 * s) ^ 2 < (7 / 10 : ℝ) ^ 2 :=
      pow_lt_pow_left₀ hlt (by positivity) (by norm_num)
    have e : (k ^ 3 * s) ^ 2 = c ^ 3 * N := by rw [← hk2, ← hs2]; ring
    rw [e] at h2
    nlinarith
  have hgain : s / 3 ≤ c * k / 2 * N := by
    have e : c * k / 2 * N = (k ^ 3 * s) * s / 2 := by rw [← hk2, ← hs2]; ring
    rw [e]
    nlinarith
  have hk4 : k ≤ 1 / 4 := by
    by_contra h
    have hlt : 1 / 4 < k := lt_of_not_ge h
    nlinarith
  have hgain2 : c * k / 2 * N ≤ c * N := by
    have : c * k / 2 ≤ c := by nlinarith
    exact mul_le_mul_of_nonneg_right this hN0.le
  have ha0 : 0 ≤ c * k / 2 := by positivity
  generalize ms.sum = V at hV0 hcap hsum ⊢
  generalize (ms.map phi).sum = T at hT0 hsum ⊢
  generalize (ms.map (fun m => m ^ 2)).sum = S at hS0 hcap hsum
  have hVN : N ≤ V := by
    by_contra hlt
    have hlt' : V < N := lt_of_not_ge hlt
    nlinarith
  have haV : c * k / 2 * N ≤ c * k / 2 * V := mul_le_mul_of_nonneg_left hVN ha0
  have hc3pos : 0 < c ^ 3 := by positivity
  have hT : 3 * c * V - c ^ 3 * (V ^ 2 - N ^ 2) + c * k / 2 * V ≤ T := by nlinarith
  rw [← hcN]
  by_cases hcase : c ^ 2 * (V - N) ≤ 3
  · have h1 : 0 ≤ c * (V - N) * (3 - c ^ 2 * (V - N)) :=
      mul_nonneg (mul_nonneg hc0.le (by linarith)) (by linarith)
    have e : 3 * c * V - c ^ 3 * (V ^ 2 - N ^ 2) - 3 * (c * N) + (V - N) * (c ^ 3 * (2 * N))
        = c * (V - N) * (3 - c ^ 2 * (V - N)) := by ring
    rw [hc3] at e
    linarith
  · have hgt : 3 < c ^ 2 * (V - N) := lt_of_not_ge hcase
    have h32 : c ^ 2 * (6 * (c * N)) = 3 := by
      have : c ^ 2 * (6 * (c * N)) = 3 * (c ^ 3 * (2 * N)) := by ring
      rw [this, hc3]; ring
    have hc2 : 0 < c ^ 2 := by positivity
    have : 6 * (c * N) ≤ V - N := by
      by_contra hh
      have hh' : V - N < 6 * (c * N) := lt_of_not_ge hh
      have := mul_lt_mul_of_pos_left hh' hc2
      linarith
    have hcN0 : 0 ≤ c * N := by positivity
    linarith

#print axioms family_floor2

theorem P_ge2 (m : ℕ) (h2 : 2 ≤ m) :
    2 * (m : ℝ) + 2 * Real.sqrt m + 4 * Real.sqrt (Real.sqrt m) ≤ (Pc m : ℝ) + 11 := by
  have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  by_cases h8 : m ≤ 8
  · have e := P_base m h2 h8
    have e' : (Pc m : ℝ) = 3 * (m : ℝ) - 5 := by
      rw [e, Nat.cast_sub (by omega)]; push_cast; ring
    have hu0 : 0 ≤ Real.sqrt m := Real.sqrt_nonneg _
    have hu2 : Real.sqrt m ^ 2 = m := Real.sq_sqrt hm
    generalize Real.sqrt (m : ℝ) = u at hu0 hu2 ⊢
    have hv0 : 0 ≤ Real.sqrt u := Real.sqrt_nonneg u
    have hv2 : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu0
    generalize Real.sqrt u = v at hv0 hv2 ⊢
    rw [e', ← hu2, ← hv2]
    nlinarith [sq_nonneg (v ^ 2 - 2), sq_nonneg (v - 1)]
  · have h9 : 9 ≤ m := by omega
    obtain ⟨ha2, ham, hb2, hbm, hab, _⟩ := dims_spec m h9
    have g := P_grid m h9
    have iha := P_ge _ ha2
    have ihb := P_ge _ hb2
    have gR : (Pc m : ℝ) + (dimA m : ℝ) + (dimB m : ℝ)
        = 2 * (m : ℝ) + (Pc (dimA m) : ℝ) + (Pc (dimB m) : ℝ) + 1 := by exact_mod_cast g
    have habR : (m : ℝ) ≤ (dimB m : ℝ) * (dimA m : ℝ) := by exact_mod_cast hab
    have ha0 : (0 : ℝ) ≤ (dimA m : ℝ) := Nat.cast_nonneg _
    have hb0 : (0 : ℝ) ≤ (dimB m : ℝ) := Nat.cast_nonneg _
    have hsm : Real.sqrt m ≤ ((dimA m : ℝ) + (dimB m : ℝ)) / 2 := by
      rw [Real.sqrt_le_iff]
      refine ⟨by linarith, by nlinarith [sq_nonneg ((dimA m : ℝ) - (dimB m : ℝ))]⟩
    have hα0 : 0 ≤ Real.sqrt (dimA m : ℝ) := Real.sqrt_nonneg _
    have hα2 : Real.sqrt (dimA m : ℝ) ^ 2 = (dimA m : ℝ) := Real.sq_sqrt ha0
    have hβ0 : 0 ≤ Real.sqrt (dimB m : ℝ) := Real.sqrt_nonneg _
    have hβ2 : Real.sqrt (dimB m : ℝ) ^ 2 = (dimB m : ℝ) := Real.sq_sqrt hb0
    generalize Real.sqrt (dimA m : ℝ) = α at hα0 hα2 iha ⊢
    generalize Real.sqrt (dimB m : ℝ) = β at hβ0 hβ2 ihb ⊢
    have h1 : Real.sqrt m ≤ α * β := by
      rw [Real.sqrt_le_iff]
      refine ⟨mul_nonneg hα0 hβ0, ?_⟩
      have : (α * β) ^ 2 = (dimB m : ℝ) * (dimA m : ℝ) := by rw [mul_pow, hα2, hβ2]; ring
      linarith
    have h2' : Real.sqrt (Real.sqrt m) ≤ (α + β) / 2 := by
      rw [Real.sqrt_le_iff]
      refine ⟨by linarith, ?_⟩
      nlinarith [sq_nonneg (α - β)]
    linarith

theorem Rc_ge2 (m : ℕ) : 2 * (m : ℝ) + phi (m : ℝ) ≤ (Rc m : ℝ) + 5 := by
  unfold phi
  rcases max_cases (0 : ℝ) (4 * Real.sqrt (Real.sqrt (m : ℝ)) - 5) with ⟨h, _⟩ | ⟨h, _⟩
  · rw [h]
    have := Rc_ge m
    linarith
  · rw [h]
    rcases Nat.lt_or_ge m 2 with h2 | h2
    · have h0 : Rc 0 = 0 := rfl
      have hm : m = 0 ∨ m = 1 := by omega
      rcases hm with rfl | rfl
      · rw [h0]; simp
      · rw [R_one]; simp; norm_num
    · have := P_ge2 m h2
      rw [R_eq m h2]; push_cast; linarith

theorem sum_Rc2 : ∀ F : List ℕ,
    2 * ((F.sum : ℕ) : ℝ) + ((F.map (fun m : ℕ => (m : ℝ))).map phi).sum
      ≤ (((F.map Rc).sum : ℕ) : ℝ) + 5 * (F.length : ℝ)
  | [] => by simp
  | a :: l => by
    have ih := sum_Rc2 l
    have ha := Rc_ge2 a
    simp only [List.sum_cons, List.map_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

/-- **Floor with the fourth-root term.** For n ≥ 2^21 every member of the gate-list family has at least
    2n + sqrt(2n) + 3 n^(1/3) + (2n)^(1/4) / 3 - 13 gates. -/
theorem G_floor2 (n : ℕ) (Q : List ℕ) (hn : 2 ^ 21 ≤ n) (hcap : n ≤ cap Q) :
    2 * (n : ℝ) + Real.sqrt (2 * (n : ℝ)) + 3 * (n : ℝ) ^ (1 / 3 : ℝ)
      + Real.sqrt (Real.sqrt (2 * (n : ℝ))) / 3 - 13 ≤ (G n Q : ℝ) := by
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
  have hn' : 2097152 ≤ n := by norm_num at hn; exact hn
  have hn21 : (2097152 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn'
  have hnR : (0 : ℝ) < (n : ℝ) := by linarith
  have hbig : (2048 : ℝ) ≤ Real.sqrt (2 * (n : ℝ)) := by
    apply Real.le_sqrt_of_sq_le
    norm_num
    linarith
  have hfl := family_floor2 (n : ℝ) hnR hbig (F.map (fun m : ℕ => (m : ℝ))) (cast_nonneg' F)
    (by rw [cast_sq_sum, cast_sum]; exact hcR)
  rw [cast_sum] at hfl
  have hR := sum_Rc2 F
  have hGR : 2 * (n : ℝ) + (((F.map Rc).sum : ℕ) : ℝ) + 5 * (F.length : ℝ)
      ≤ (Garith n Q : ℝ) + ((F.sum : ℕ) : ℝ) + 13 := by exact_mod_cast hG'
  linarith

#print axioms G_floor2
end T2Floor2
