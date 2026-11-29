import OMAReductions.R_oeis_a002620_R1
import Mathlib

-- Step oeis-a002620.R1.H1: hypothesis H1 of reduction oeis-a002620.R1.
-- Credit: @loopstudioapp

/-! For every `2 < n ≤ 1500` there is a prime strictly between `⌊n²/4⌋` and `⌊(n+1)²/4⌋`.
Primality is trial division up to the square root (`ptest`, proved sound from
`Nat.prime_def_le_sqrt`), and three kernel computations check the range. -/

namespace OMA.Step_oeis_a002620_R1_H1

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

/-- Some `p` with `⌊n²/4⌋ < p < ⌊(n+1)²/4⌋` passes the test. -/
def good (n : ℕ) : Bool :=
  (List.range' (n ^ 2 / 4 + 1) ((n + 1) ^ 2 / 4 - n ^ 2 / 4 - 1)).any ptest

theorem good_sound {n : ℕ} (h : good n = true) :
    ∃ p : ℕ, p.Prime ∧ n ^ 2 / 4 < p ∧ p < (n + 1) ^ 2 / 4 := by
  unfold good at h
  rw [List.any_eq_true] at h
  obtain ⟨p, hm, hp⟩ := h
  rw [List.mem_range'_1] at hm
  exact ⟨p, ptest_sound hp, by omega, by omega⟩

theorem c1 : (List.range' 3 498).all good = true := by decide +kernel

theorem c2 : (List.range' 501 500).all good = true := by decide +kernel

theorem c3 : (List.range' 1001 500).all good = true := by decide +kernel

theorem all_good {n : ℕ} (h1 : 2 < n) (h2 : n ≤ 1500) : good n = true := by
  rcases (show n < 501 ∨ (501 ≤ n ∧ n < 1001) ∨ 1001 ≤ n by omega) with h | h | h
  · exact List.all_eq_true.mp c1 n (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  · exact List.all_eq_true.mp c2 n (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  · exact List.all_eq_true.mp c3 n (List.mem_range'_1.mpr ⟨by omega, by omega⟩)

end OMA.Step_oeis_a002620_R1_H1

theorem OMA.solution : OMA.R_oeis_a002620_R1.H1 := by
  intro n h1 h2
  exact OMA.Step_oeis_a002620_R1_H1.good_sound (OMA.Step_oeis_a002620_R1_H1.all_good h1 h2)
