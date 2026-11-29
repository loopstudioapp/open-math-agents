import OMAReductions.R_oeis_a037020_R1
import Mathlib

-- Step oeis-a037020.R1.H1: hypothesis H1 of reduction oeis-a037020.R1.
-- Credit: @loopstudioapp

/-! For a prime `3 ≤ p ≤ 3000` with `p ≠ 5`: `p = 3` and `p = 7` are the aliquot sums of `4`
and `8`. For `p ≥ 11`, `p - 1 = q + r` with primes `q < r` (checked for every odd `11 ≤ m ≤ 3000`
by three kernel computations, primality by trial division), and the proper divisors of `q * r`
are `1, q, r`. -/

namespace OMA.Step_oeis_a037020_R1_H1

/-- Trial division by `2, …, ⌊√n⌋`. -/
def ptest (n : ℕ) : Bool :=
  decide (2 ≤ n) && (List.range' 2 (Nat.sqrt n - 1)).all (fun d => n % d != 0)

theorem ptest_sound {n : ℕ} (h : ptest n = true) : n.Prime := by
  unfold ptest at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range'_1,
    bne_iff_ne, ne_eq] at h
  obtain ⟨h2, hall⟩ := h
  rw [Nat.prime_def_le_sqrt]
  refine ⟨h2, fun m hm2 hmle hdvd => ?_⟩
  exact hall m ⟨hm2, by omega⟩ (Nat.mod_eq_zero_of_dvd hdvd)

/-- `m - 1 = q + r` with `q < r` both passing the test. -/
def good (m : ℕ) : Bool :=
  (List.range (m / 2)).any (fun q => ptest q && ptest (m - 1 - q) && decide (q < m - 1 - q))

theorem good_sound {m : ℕ} (h : good m = true) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q < r ∧ q + r = m - 1 := by
  unfold good at h
  rw [List.any_eq_true] at h
  obtain ⟨q, hm, hp⟩ := h
  rw [List.mem_range] at hm
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
  exact ⟨q, m - 1 - q, ptest_sound hp.1.1, ptest_sound hp.1.2, hp.2, by omega⟩

theorem c1 : (List.range' 11 990).all (fun m => m % 2 == 0 || good m) = true := by
  decide +kernel

theorem c2 : (List.range' 1001 1000).all (fun m => m % 2 == 0 || good m) = true := by
  decide +kernel

theorem c3 : (List.range' 2001 1000).all (fun m => m % 2 == 0 || good m) = true := by
  decide +kernel

theorem all_good {m : ℕ} (h1 : 11 ≤ m) (h2 : m ≤ 3000) : (m % 2 == 0 || good m) = true := by
  rcases (show m < 1001 ∨ (1001 ≤ m ∧ m < 2001) ∨ 2001 ≤ m by omega) with h | h | h
  · exact List.all_eq_true.mp c1 m (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  · exact List.all_eq_true.mp c2 m (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  · exact List.all_eq_true.mp c3 m (List.mem_range'_1.mpr ⟨by omega, by omega⟩)

theorem sum_pd_mul {q r : ℕ} (hq : q.Prime) (hr : r.Prime) (hne : q ≠ r) :
    ∑ d ∈ (q * r).properDivisors, d = 1 + q + r := by
  have hcop : Nat.Coprime q r := (Nat.coprime_primes hq hr).2 hne
  have h1 := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := q * r)
  have h2 : ∑ d ∈ (q * r).divisors, d = (∑ d ∈ q.divisors, d) * (∑ d ∈ r.divisors, d) := by
    have := (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime hcop
    simpa [ArithmeticFunction.sigma_one_apply] using this
  rw [Nat.Prime.sum_divisors hq, Nat.Prime.sum_divisors hr] at h2
  rw [h2] at h1
  have : (q + 1) * (r + 1) = q * r + (1 + q + r) := by ring
  omega

end OMA.Step_oeis_a037020_R1_H1

open OMA.Step_oeis_a037020_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a037020_R1.H1 := by
  intro p hp h2 h5 hle
  by_cases h3 : p = 3
  · exact ⟨4, by norm_num, by subst h3; decide⟩
  by_cases h7 : p = 7
  · exact ⟨8, by norm_num, by subst h7; decide⟩
  have hp11 : 11 ≤ p := by
    have := hp.two_le
    interval_cases p <;> first | omega | (exfalso; revert hp; decide)
  have hodd : p % 2 = 1 := (hp.eq_one_or_self_of_dvd 2 |> fun h => by
    rcases Nat.even_or_odd p with ⟨k, hk⟩ | ⟨k, hk⟩
    · exfalso; have := h (⟨k, by omega⟩); omega
    · omega)
  have hg := all_good hp11 hle
  simp only [Bool.or_eq_true, beq_iff_eq] at hg
  rcases hg with hg | hg
  · omega
  obtain ⟨q, r, hq, hr, hqr, hsum⟩ := good_sound hg
  refine ⟨q * r, Nat.mul_pos hq.pos hr.pos, ?_⟩
  rw [sum_pd_mul hq hr hqr.ne]
  omega
