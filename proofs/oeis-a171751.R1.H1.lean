import OMAReductions.R_oeis_a171751_R1
import Mathlib

-- Step oeis-a171751.R1.H1: hypothesis H1 of reduction oeis-a171751.R1.
-- Credit: @loopstudioapp

/-! For every `1 ≤ n ≤ 1000` some `1 ≤ k ≤ n` makes `n * k + 1` prime. One kernel computation
searches `k` for each `n`; primality is trial division up to the square root (`ptest`, proved
sound from `Nat.prime_def_le_sqrt`). -/

namespace OMA.Step_oeis_a171751_R1_H1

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

/-- Some `1 ≤ k ≤ n` passes the primality test for `n * k + 1`. -/
def good (n : ℕ) : Bool := (List.range' 1 n).any (fun k => ptest (n * k + 1))

theorem good_sound {n : ℕ} (h : good n = true) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ (n * k + 1).Prime := by
  unfold good at h
  rw [List.any_eq_true] at h
  obtain ⟨k, hk, hp⟩ := h
  rw [List.mem_range'_1] at hk
  exact ⟨k, hk.1, by omega, ptest_sound hp⟩

theorem all_good : (List.range' 1 1000).all good = true := by decide +kernel

end OMA.Step_oeis_a171751_R1_H1

theorem OMA.solution : OMA.R_oeis_a171751_R1.H1 := by
  intro n h1 h2
  apply OMA.Step_oeis_a171751_R1_H1.good_sound
  have h := OMA.Step_oeis_a171751_R1_H1.all_good
  rw [List.all_eq_true] at h
  exact h n (List.mem_range'_1.mpr ⟨h1, by omega⟩)
