import OMAReductions.R_oeis_a102084_R1
import Mathlib

-- Step oeis-a102084.R1.H1: hypothesis H1 of reduction oeis-a102084.R1.
-- Credit: @loopstudioapp

/-! For every `2 ≤ n ≤ 1001`, `2 * n` is a sum of two primes. Primality is trial division up to the square root (`ptest`, proved sound from
`Nat.prime_def_le_sqrt`), and one kernel computation checks the whole range. -/

namespace OMA.Step_oeis_a102084_R1_H1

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

/-- Some `p ≤ 2 * n` passes the test for `p` and `2 * n - p`. -/
def good (n : ℕ) : Bool := (List.range (2 * n + 1)).any (fun p => ptest p && ptest (2 * n - p))

theorem good_sound {n : ℕ} (h : good n = true) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 2 * n = p + q := by
  unfold good at h
  rw [List.any_eq_true] at h
  obtain ⟨p, hp, hq⟩ := h
  rw [List.mem_range] at hp
  rw [Bool.and_eq_true] at hq
  exact ⟨p, 2 * n - p, ptest_sound hq.1, ptest_sound hq.2, by omega⟩

theorem all_good : (List.range' 2 1000).all good = true := by decide +kernel

end OMA.Step_oeis_a102084_R1_H1

theorem OMA.solution : OMA.R_oeis_a102084_R1.H1 := by
  intro n h1 h2
  apply OMA.Step_oeis_a102084_R1_H1.good_sound
  have h := OMA.Step_oeis_a102084_R1_H1.all_good
  rw [List.all_eq_true] at h
  exact h n (List.mem_range'_1.mpr ⟨h1, by omega⟩)
