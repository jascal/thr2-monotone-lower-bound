import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Sqrt
import Bound.T2Build10
import Bound.T2Build11
/-! A floor for the gate-list family `G n Q` of `Bound/T2Build7.lean` (needs Mathlib):
      `G_floor : n ≤ cap Q → 2n + sqrt(2n) + 3 n^(1/3) - 13 ≤ G n Q`   (for every size list Q and every n ≥ 1).
    So no choice of Q brings this particular gate-list family within O(1) of the lower bound 2n + sqrt(2n) - O(1).
    This is a statement about the count `G` of this construction only, not about circuits in general.

    Part 1, analytic core (Mathlib only):

    If nonnegative reals m_1..m_r (the used part sizes) satisfy  2n + sum m_k^2 <= (sum m_k)^2
    (that is, n <= sum_{k<l} m_k m_l: the n inputs are distinct edges between used vertices of distinct parts), then
        sum m_k + sum 2 sqrt(m_k)  >=  sqrt(2n) + 3 n^(1/3).
    Part 2, links to `G`: `Rc_ge` (R(m) >= 2m + 2 sqrt m - 5 for the grid recursion), `cap_used`
    (n <= sum_{k<l} m_k m_l for the used sizes, from `ends_spec` and `used_iff`), then `G_floor`. -/
namespace T2Floor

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

/-! ### Part 3: the matching upper side for the same count, and the Θ(n^(1/3)) statement -/

/-- the bound inside `t2_upper_closed`, stated for the count itself -/
theorem G_le_closed (n : ℕ) (Q : List ℕ) (hcap : n ≤ cap Q) :
    G n Q ≤ 2 * n + Q.sum + 4 * (Q.map (fun q => isqrt (q - 1))).sum + 6 * Q.length := by
  unfold G
  have hV := jcost_total n Q hcap
  have hR := T2Build.sum_le_sum (fun Ls : List (List Nat) => Rc Ls.length)
    (fun Ls => 2 * Ls.length + 4 * isqrt (Ls.length - 1)) (vlists n Q) (fun Ls _ => R_le _)
  rw [sum_two_four] at hR
  have s1 : ((vlists n Q).map List.length).sum ≤ Q.sum := by
    have := live_sum_le n Q (fun m => m) (fun _ _ h => h)
    simpa using this
  have s2 := live_sum_le n Q (fun m => isqrt (m - 1)) (fun a b h => isqrt_mono (by omega))
  have hr : (vlists n Q).length ≤ Q.length := by
    unfold vlists
    have := List.length_filter_le (fun Ls : List (List Nat) => !Ls.isEmpty) ((List.range Q.length).map (part n Q))
    simpa using this
  have hc := List.countP_le_length (p := fun Ls : List (List Nat) => decide (2 ≤ Ls.length)) (l := vlists n Q)
  split <;> omega

theorem G_upper (n i : ℕ) (h : n ≤ 2 * (i + 1) ^ 6) :
    n ≤ cap (List.replicate (i + 2) (2 * (i + 1) ^ 2)) ∧
    G n (List.replicate (i + 2) (2 * (i + 1) ^ 2)) ≤ 2 * n + 2 * i ^ 3 + 16 * i ^ 2 + 40 * i + 32 := by
  have hc := cap_rep (i + 2) (2 * (i + 1) ^ 2)
  have e : (i + 2) * (i + 2) - (i + 2) = (i + 1) * (i + 2) := by
    have : (i + 2) * (i + 2) = (i + 1) * (i + 2) + (i + 2) := by ring
    omega
  rw [e] at hc
  have hcap : n ≤ cap (List.replicate (i + 2) (2 * (i + 1) ^ 2)) := by
    have e2 : (i + 1) * (i + 2) * ((2 * (i + 1) ^ 2) * (2 * (i + 1) ^ 2)) = 4 * (i + 1) ^ 6 + 4 * (i + 1) ^ 5 := by ring
    rw [e2] at hc
    have : 0 ≤ 4 * (i + 1) ^ 5 := Nat.zero_le _
    linarith
  refine ⟨hcap, ?_⟩
  have hG := G_le_closed n _ hcap
  rw [List.sum_replicate_nat, List.map_replicate, List.sum_replicate_nat, List.length_replicate] at hG
  have hs : isqrt (2 * (i + 1) ^ 2 - 1) ≤ 2 * (i + 1) := by
    by_contra hc'
    have h5 : 2 * (i + 1) + 1 ≤ isqrt (2 * (i + 1) ^ 2 - 1) := by omega
    have h6 := Nat.mul_le_mul h5 h5
    have h7 : isqrt (2 * (i + 1) ^ 2 - 1) * isqrt (2 * (i + 1) ^ 2 - 1) ≤ 2 * (i + 1) ^ 2 :=
      le_trans (isqrt_spec (2 * (i + 1) ^ 2 - 1)).1 (Nat.sub_le _ _)
    nlinarith [h6, h7]
  have h9 : (i + 2) * isqrt (2 * (i + 1) ^ 2 - 1) ≤ (i + 2) * (2 * (i + 1)) := Nat.mul_le_mul_left _ hs
  have e3 : 2 * n + (i + 2) * (2 * (i + 1) ^ 2) + 4 * ((i + 2) * (2 * (i + 1))) + 6 * (i + 2)
      = 2 * n + 2 * i ^ 3 + 16 * i ^ 2 + 40 * i + 32 := by ring
  linarith

/-- arithmetic: 2 i⁶ < n gives 2i³ + 16i² + 40i + 32 ≤ sqrt(2n) + 88 n^(1/3) (same as in `RealUpper.lean`). -/
theorem tail_le (n i : Nat) (h : 2 * i ^ 6 < n) :
    2 * (i : ℝ) ^ 3 + 16 * (i : ℝ) ^ 2 + 40 * (i : ℝ) + 32
      ≤ Real.sqrt (2 * (n : ℝ)) + 88 * (n : ℝ) ^ (1 / 3 : ℝ) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
    have : 1 ≤ n := by omega
    exact_mod_cast this
  have hR : 2 * (i : ℝ) ^ 6 < (n : ℝ) := by exact_mod_cast h
  have hx : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
  have hxx : (i : ℝ) ≤ (i : ℝ) ^ 2 := by
    have : i ≤ i ^ 2 := by
      rw [Nat.pow_two]; exact Nat.le_mul_self i
    exact_mod_cast this
  have ht0 : (0 : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_nonneg (by linarith) _
  have ht3 : ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = (n : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num
  generalize (n : ℝ) ^ (1 / 3 : ℝ) = t at ht0 ht3 ⊢
  have ht1 : 1 ≤ t := by
    by_contra hc
    have hlt : t < 1 := lt_of_not_ge hc
    have : t ^ 3 < 1 ^ 3 := pow_lt_pow_left₀ hlt ht0 (by norm_num)
    linarith
  have hsq : (i : ℝ) ^ 2 ≤ t := by
    by_contra hc
    have hlt : t < (i : ℝ) ^ 2 := lt_of_not_ge hc
    have h3 : t ^ 3 < ((i : ℝ) ^ 2) ^ 3 := pow_lt_pow_left₀ hlt ht0 (by norm_num)
    have e : ((i : ℝ) ^ 2) ^ 3 = (i : ℝ) ^ 6 := by ring
    have h6 : (0 : ℝ) ≤ (i : ℝ) ^ 6 := by positivity
    linarith
  have hs : 2 * (i : ℝ) ^ 3 ≤ Real.sqrt (2 * (n : ℝ)) := by
    apply Real.le_sqrt_of_sq_le
    have e : (2 * (i : ℝ) ^ 3) ^ 2 = 4 * (i : ℝ) ^ 6 := by ring
    rw [e]; linarith
  linarith

/-- **The second-order term of this family is Θ(n^(1/3)).** For every n ≥ 3: some size list Q has
    G n Q ≤ 2n + sqrt(2n) + 88 n^(1/3), and every admissible Q has G n Q ≥ 2n + sqrt(2n) + 3 n^(1/3) - 13. -/
theorem G_theta (n : ℕ) (hn : 3 ≤ n) :
    (∃ Q : List ℕ, n ≤ cap Q ∧
      (G n Q : ℝ) ≤ 2 * (n : ℝ) + Real.sqrt (2 * (n : ℝ)) + 88 * (n : ℝ) ^ (1 / 3 : ℝ)) ∧
    (∀ Q : List ℕ, n ≤ cap Q →
      2 * (n : ℝ) + Real.sqrt (2 * (n : ℝ)) + 3 * (n : ℝ) ^ (1 / 3 : ℝ) - 13 ≤ (G n Q : ℝ)) := by
  refine ⟨?_, fun Q hQ => G_floor n Q (by omega) hQ⟩
  obtain ⟨i, h1, h2⟩ := sixth_root n (by omega)
  obtain ⟨hcap, hG⟩ := G_upper n i h2
  refine ⟨_, hcap, ?_⟩
  have hGR : (G n (List.replicate (i + 2) (2 * (i + 1) ^ 2)) : ℝ)
      ≤ 2 * (n : ℝ) + 2 * (i : ℝ) ^ 3 + 16 * (i : ℝ) ^ 2 + 40 * (i : ℝ) + 32 := by exact_mod_cast hG
  have := tail_le n i h1
  linarith

#print axioms G_theta
end T2Floor
