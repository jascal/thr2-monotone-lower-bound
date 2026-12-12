import Bound.Closed
import Circuits.Upper5
import Circuits.Merge3
namespace Thr2Bound
open Thr2

def IsOpt (n s : Nat) : Prop :=
  Feasible n s ∧ ∀ t, t < s → ¬ Feasible n t

theorem feasible_mono (n a b : Nat) (hab : a ≤ b) (h : Feasible n a) : Feasible n b := by
  obtain ⟨D, hD, hZ, hI, hs⟩ := h
  exact ⟨D, hD, hZ, hI, by omega⟩

private theorem least_feasible_bounded (n b : Nat) (h : Feasible n b) :
    ∃ s, s ≤ b ∧ IsOpt n s := by
  induction b using Nat.strongRecOn with
  | _ b ih =>
    by_cases hsmall : ∃ t, t < b ∧ Feasible n t
    · obtain ⟨t, htb, ht⟩ := hsmall
      obtain ⟨s, hst, hs⟩ := ih t htb ht
      exact ⟨s, by omega, hs⟩
    · exact ⟨b, by omega, h, fun t htb ht => hsmall ⟨t, htb, ht⟩⟩

theorem opt_exists (n : Nat) (hn : 9 ≤ n) : ∃ s, IsOpt n s := by
  have h := feasible_3n_minus_6 n hn
  obtain ⟨s, _, hs⟩ := least_feasible_bounded n (3 * n - 6) h
  exact ⟨s, hs⟩

theorem isOpt_unique (n s t : Nat) (hs : IsOpt n s) (ht : IsOpt n t) : s = t := by
  by_cases he : s = t
  · exact he
  by_cases hst : s < t
  · exact False.elim (ht.2 s hst hs.1)
  · have hts : t < s := by omega
    exact False.elim (hs.2 t hts ht.1)

theorem opt_step (n s t : Nat) (hn : 9 ≤ n) (hs : IsOpt n s) (ht : IsOpt (n + 1) t) :
    s + 2 ≤ t ∧ t ≤ s + 3 := by
  have hlow := thr2_feasible_sq (n + 1) (by omega) t ht.1
  have ht2 : 2 ≤ t := by omega
  have heq : t = (t - 2) + 2 := by omega
  have hdown : Feasible n (t - 2) := by
    apply feasible_down n (t - 2) (by omega)
    rw [← heq]
    exact ht.1
  have hleft : s + 2 ≤ t := by
    by_cases h : s + 2 ≤ t
    · exact h
    · have hlt : t - 2 < s := by omega
      exact False.elim (hs.2 (t - 2) hlt hdown)
  have hup : Feasible (n + 1) (s + 3) := feasible_up n s (by omega) hs.1
  have hright : t ≤ s + 3 := by
    by_cases h : t ≤ s + 3
    · exact h
    · have hlt : s + 3 < t := by omega
      exact False.elim (ht.2 (s + 3) hlt hup)
  exact ⟨hleft, hright⟩

theorem opt_lower (n s : Nat) (hn : 9 ≤ n) (hs : IsOpt n s) :
    8 * n + 9 ≤ (2 * s + 11 - 4 * n) * (2 * s + 11 - 4 * n) ∧
      4 * n ≤ 2 * s + 11 := by
  obtain ⟨hlin, hsq⟩ := thr2_feasible_sq n (by omega) s hs.1
  exact ⟨hsq, hlin⟩

noncomputable def optVal (n : Nat) : Nat :=
  if h : 9 ≤ n then Classical.choose (opt_exists n h) else 0

theorem optVal_isOpt (n : Nat) (hn : 9 ≤ n) : IsOpt n (optVal n) := by
  simp only [optVal, dite_eq_left hn]
  exact Classical.choose_spec (opt_exists n hn)

noncomputable def extra (n : Nat) : Nat := optVal (n + 1) - optVal n - 2

theorem optVal_step (n : Nat) (hn : 9 ≤ n) :
    optVal (n + 1) = optVal n + 2 + extra n := by
  have h := opt_step n (optVal n) (optVal (n + 1)) hn
    (optVal_isOpt n hn) (optVal_isOpt (n + 1) (by omega))
  simp only [extra]
  omega

theorem extra_le_one (n : Nat) (hn : 9 ≤ n) : extra n ≤ 1 := by
  have h := opt_step n (optVal n) (optVal (n + 1)) hn
    (optVal_isOpt n hn) (optVal_isOpt (n + 1) (by omega))
  simp only [extra]
  omega

noncomputable def C : Nat → Nat
  | 0 => 0
  | N + 1 => C N + (if 9 ≤ N then extra N else 0)

theorem optVal_formula (N : Nat) (hN : 9 ≤ N) :
    optVal N = optVal 9 + 2 * (N - 9) + C N := by
  induction N with
  | zero => omega
  | succ N ih =>
    by_cases hN9 : 9 ≤ N
    · have hrec := optVal_step N hN9
      have hih := ih hN9
      simp only [C, ite_eq_left hN9]
      omega
    · have hEq : N = 8 := by omega
      subst N
      simp [C]

theorem optVal_lower_sq (N : Nat) (hN : 9 ≤ N) :
    25 ≤ 2 * optVal 9 + 2 * C N ∧
      8 * N + 9 ≤
        (2 * optVal 9 + 2 * C N - 25) * (2 * optVal 9 + 2 * C N - 25) := by
  have hopt := opt_lower N (optVal N) hN (optVal_isOpt N hN)
  have hform := optVal_formula N hN
  have hsafe : 25 ≤ 2 * optVal 9 + 2 * C N := by
    omega
  have heq : 2 * optVal N + 11 - 4 * N = 2 * optVal 9 + 2 * C N - 25 := by
    omega
  rw [heq] at hopt
  exact ⟨hsafe, hopt.1⟩

theorem optVal_9_le_21 : optVal 9 ≤ 21 := by
  have hopt := optVal_isOpt 9 (by omega)
  have hfeas := feasible_3n_minus_6 9 (by omega)
  by_cases h : optVal 9 ≤ 21
  · exact h
  · have hlt : 21 < optVal 9 := by omega
    have h21 : Feasible 9 21 := by simpa using hfeas
    exact False.elim (hopt.2 21 hlt h21)

theorem C_growth_bound (N : Nat) (hN : 9 ≤ N) :
    8 * N + 9 ≤ (2 * C N + 17) * (2 * C N + 17) := by
  have hsq := (optVal_lower_sq N hN).2
  have hcomp : 2 * optVal 9 + 2 * C N - 25 ≤ 2 * C N + 17 := by
    have := optVal_9_le_21
    omega
  exact Nat.le_trans hsq (Nat.mul_le_mul hcomp hcomp)

private theorem C_eq_of_extra_zero (B M : Nat) (hBM : B ≤ M)
    (hz : ∀ n, B ≤ n → extra n = 0) : C M = C B := by
  induction M with
  | zero =>
    have hB : B = 0 := by omega
    subst B
    rfl
  | succ M ih =>
    by_cases he : B = M + 1
    · subst B
      rfl
    · have hBM' : B ≤ M := by omega
      have hih := ih hBM'
      rw [C, hih, hz M hBM']
      simp

theorem plus3_infinitely_often :
    ∀ N, ∃ n, N ≤ n ∧ ∃ s, IsOpt n s ∧ IsOpt (n + 1) (s + 3) := by
  intro N
  refine Classical.byContradiction fun hno => ?_
  let B := max 9 N
  have hB9 : 9 ≤ B := by exact Nat.le_max_left 9 N
  have hBN : N ≤ B := by exact Nat.le_max_right 9 N
  have hz : ∀ n, B ≤ n → extra n = 0 := by
    intro n hBn
    have hn9 : 9 ≤ n := by omega
    have hnN : N ≤ n := by omega
    have hs := optVal_isOpt n hn9
    have ht := optVal_isOpt (n + 1) (by omega)
    have hstep := opt_step n (optVal n) (optVal (n + 1)) hn9 hs ht
    have hne : optVal (n + 1) ≠ optVal n + 3 := by
      intro he
      apply hno
      refine ⟨n, hnN, optVal n, hs, ?_⟩
      rw [← he]
      exact ht
    have he : optVal (n + 1) = optVal n + 2 := by omega
    simp only [extra, he]
    omega
  let M := B + ((2 * C B + 17) * (2 * C B + 17) + 1)
  have hBM : B ≤ M := by simp [M]
  have hM9 : 9 ≤ M := by omega
  have hCM : C M = C B := C_eq_of_extra_zero B M hBM hz
  have hgrowth := C_growth_bound M hM9
  rw [hCM] at hgrowth
  simp only [M] at hgrowth
  omega

#print axioms opt_exists
#print axioms opt_step
#print axioms opt_lower
#print axioms plus3_infinitely_often
#print axioms optVal_isOpt
#print axioms extra_le_one
#print axioms optVal_formula
#print axioms optVal_lower_sq
#print axioms optVal_9_le_21
#print axioms C_growth_bound

end Thr2Bound
