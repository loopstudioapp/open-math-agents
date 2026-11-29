import OMAReductions.R_oeis_a154800_R1
import Mathlib

-- Step oeis-a154800.R1.H1: hypothesis H1 of reduction oeis-a154800.R1.
-- Credit: @loopstudioapp

/-! For every `4 ≤ n ≤ 1003` some `0 < d < n` has `n - d` and `n + d` both prime. Primality is trial division up to the square root (`ptest`, proved sound from
`Nat.prime_def_le_sqrt`), and one kernel computation checks the whole range. -/

namespace OMA.Step_oeis_a154800_R1_H1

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

/-- Some `0 < d < n` passes the test for `n - d` and `n + d`. -/
def good (n : ℕ) : Bool := (List.range' 1 (n - 1)).any (fun d => ptest (n - d) && ptest (n + d))

theorem good_sound {n : ℕ} (h : good n = true) :
    ∃ d : ℕ, 0 < d ∧ d < n ∧ (n - d).Prime ∧ (n + d).Prime := by
  unfold good at h
  rw [List.any_eq_true] at h
  obtain ⟨d, hm, hp⟩ := h
  rw [List.mem_range'_1] at hm
  rw [Bool.and_eq_true] at hp
  exact ⟨d, by omega, by omega, ptest_sound hp.1, ptest_sound hp.2⟩

theorem all_good : (List.range' 4 1000).all good = true := by decide +kernel

end OMA.Step_oeis_a154800_R1_H1

theorem OMA.solution : OMA.R_oeis_a154800_R1.H1 := by
  intro n h1 h2
  apply OMA.Step_oeis_a154800_R1_H1.good_sound
  have h := OMA.Step_oeis_a154800_R1_H1.all_good
  rw [List.all_eq_true] at h
  exact h n (List.mem_range'_1.mpr ⟨h1, by omega⟩)
