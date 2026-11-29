import OMAReductions.R_oeis_a083414_R1
import Mathlib

-- Step oeis-a083414.R1.H1: hypothesis H1 of reduction oeis-a083414.R1.
-- Credit: @loopstudioapp

/-! For every `2 ≤ n ≤ 150` and every `1 ≤ k ≤ n` coprime to `n`, some `i < n` makes
`i * n + k` prime. Primality is trial division up to the square root (`ptest`, proved sound
from `Nat.prime_def_le_sqrt`), and one kernel computation checks the whole range. -/

namespace OMA.Step_oeis_a083414_R1_H1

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

/-- Column `k` of the `n × n` array has a prime, or `k` is not coprime to `n`. -/
def col (n k : ℕ) : Bool :=
  Nat.gcd k n != 1 || (List.range n).any (fun i => ptest (i * n + k))

/-- Every column of the `n × n` array passes. -/
def good (n : ℕ) : Bool := (List.range' 1 n).all (fun k => col n k)

theorem col_sound {n k : ℕ} (h : col n k = true) (hc : Nat.Coprime k n) :
    ∃ i : ℕ, i < n ∧ Nat.Prime (i * n + k) := by
  unfold col at h
  rw [Bool.or_eq_true, List.any_eq_true] at h
  rcases h with h | ⟨i, hi, hp⟩
  · exact absurd hc (by simpa [Nat.Coprime] using h)
  · exact ⟨i, List.mem_range.mp hi, ptest_sound hp⟩

theorem good0 : (List.range' 2 23).all good = true := by decide +kernel
theorem good1 : (List.range' 25 25).all good = true := by decide +kernel
theorem good2 : (List.range' 50 25).all good = true := by decide +kernel
theorem good3 : (List.range' 75 25).all good = true := by decide +kernel
theorem good4 : (List.range' 100 25).all good = true := by decide +kernel
theorem good5 : (List.range' 125 26).all good = true := by decide +kernel

theorem good_of_le {n : ℕ} (h1 : 1 < n) (h2 : n ≤ 150) : good n = true := by
  rcases Nat.lt_or_ge n 25 with h0 | h0
  · exact (List.all_eq_true.mp good0) n (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  rcases Nat.lt_or_ge n 50 with h1 | h1
  · exact (List.all_eq_true.mp good1) n (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  rcases Nat.lt_or_ge n 75 with h2 | h2
  · exact (List.all_eq_true.mp good2) n (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  rcases Nat.lt_or_ge n 100 with h3 | h3
  · exact (List.all_eq_true.mp good3) n (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  rcases Nat.lt_or_ge n 125 with h4 | h4
  · exact (List.all_eq_true.mp good4) n (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  exact (List.all_eq_true.mp good5) n (List.mem_range'_1.mpr ⟨by omega, by omega⟩)

end OMA.Step_oeis_a083414_R1_H1

open OMA.Step_oeis_a083414_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a083414_R1.H1 := by
  intro n h1 h2 k hk1 hk2 hc
  have hn := good_of_le h1 h2
  unfold good at hn
  rw [List.all_eq_true] at hn
  exact col_sound (hn k (List.mem_range'_1.mpr ⟨hk1, by omega⟩)) hc
