import OMAReductions.R_oeis_a243956_R1
import Mathlib

-- Step oeis-a243956.R1.H1: hypothesis H1 of reduction oeis-a243956.R1.
-- Credit: @loopstudioapp

/-! For every `701 < n ≤ 1701` there are `i + j = n` with `6i ± 1` and `6j ± 1` all prime.
Primality is trial division up to the square root (`ptest`, proved sound from
`Nat.prime_def_le_sqrt`), and one kernel computation checks the whole range. -/

namespace OMA.Step_oeis_a243956_R1_H1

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

/-- `6i - 1` and `6i + 1` both pass the test. -/
def tw (i : ℕ) : Bool := ptest (6 * i - 1) && ptest (6 * i + 1)

/-- Some `0 < i < n` has `tw i` and `tw (n - i)`. -/
def good (n : ℕ) : Bool := (List.range' 1 (n - 1)).any (fun i => tw i && tw (n - i))

theorem good_sound {n : ℕ} (h : good n = true) :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = n ∧
        (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧
        (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  unfold good at h
  rw [List.any_eq_true] at h
  obtain ⟨i, hi, hp⟩ := h
  rw [List.mem_range'_1] at hi
  unfold tw at hp
  simp only [Bool.and_eq_true] at hp
  exact ⟨i, n - i, by omega, by omega, by omega, ptest_sound hp.1.1, ptest_sound hp.1.2,
    ptest_sound hp.2.1, ptest_sound hp.2.2⟩

theorem all_good : (List.range' 702 1000).all good = true := by decide +kernel

end OMA.Step_oeis_a243956_R1_H1

theorem OMA.solution : OMA.R_oeis_a243956_R1.H1 := by
  intro n h1 h2
  apply OMA.Step_oeis_a243956_R1_H1.good_sound
  have h := OMA.Step_oeis_a243956_R1_H1.all_good
  rw [List.all_eq_true] at h
  exact h n (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
