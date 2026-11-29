import OMAReductions.R_oeis_a240232_R1
import Mathlib

-- Step oeis-a240232.R1.H1: hypothesis H1 of reduction oeis-a240232.R1.
-- Credit: @loopstudioapp

/-! For every prime `p ≤ 5000` some `1 ≤ a < 601` makes `p + a` and `p + a^2` prime.
Primality is trial division up to the square root (`ptest`), proved sound from
`Nat.prime_def_le_sqrt` and complete for primes; five kernel computations cover the range. -/

namespace OMA.Step_oeis_a240232_R1_H1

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

theorem ptest_complete {n : ℕ} (h : n.Prime) : ptest n = true := by
  unfold ptest
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range'_1,
    bne_iff_ne, ne_eq]
  refine ⟨h.two_le, fun d hd hmod => ?_⟩
  have hs := Nat.sqrt_lt_self h.one_lt
  rcases h.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hmod) with h1 | h1 <;> omega

/-- Some `1 ≤ a ≤ 600` passes both tests. -/
def good (p : ℕ) : Bool :=
  (List.range' 1 600).any (fun a => ptest (p + a) && ptest (p + a ^ 2))

theorem good_sound {p : ℕ} (h : good p = true) :
    ∃ a : ℕ, 0 < a ∧ Nat.Prime (p + a) ∧ Nat.Prime (p + a ^ 2) := by
  unfold good at h
  simp only [List.any_eq_true, List.mem_range'_1, Bool.and_eq_true] at h
  obtain ⟨a, ha, h1, h2⟩ := h
  exact ⟨a, by omega, ptest_sound h1, ptest_sound h2⟩

theorem c1 : (List.range' 2 999).all (fun p => !ptest p || good p) = true := by
  decide +kernel

theorem c2 : (List.range' 1001 1000).all (fun p => !ptest p || good p) = true := by
  decide +kernel

theorem c3 : (List.range' 2001 1000).all (fun p => !ptest p || good p) = true := by
  decide +kernel

theorem c4 : (List.range' 3001 1000).all (fun p => !ptest p || good p) = true := by
  decide +kernel

theorem c5 : (List.range' 4001 1000).all (fun p => !ptest p || good p) = true := by
  decide +kernel

theorem all_good {p : ℕ} (h2 : 2 ≤ p) (hN : p ≤ 5000) : (!ptest p || good p) = true := by
  rcases (show p < 1001 ∨ (1001 ≤ p ∧ p < 2001) ∨ (2001 ≤ p ∧ p < 3001) ∨ (3001 ≤ p ∧ p < 4001) ∨ 4001 ≤ p by omega) with h | h | h | h | h
  · exact List.all_eq_true.mp c1 p (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  · exact List.all_eq_true.mp c2 p (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  · exact List.all_eq_true.mp c3 p (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  · exact List.all_eq_true.mp c4 p (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  · exact List.all_eq_true.mp c5 p (List.mem_range'_1.mpr ⟨by omega, by omega⟩)

end OMA.Step_oeis_a240232_R1_H1

open OMA.Step_oeis_a240232_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a240232_R1.H1 := by
  intro p hp hle
  have hg := all_good hp.two_le hle
  rw [ptest_complete hp] at hg
  exact good_sound (by simpa using hg)
