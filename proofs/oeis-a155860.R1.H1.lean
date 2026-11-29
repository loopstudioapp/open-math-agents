import OMAReductions.R_oeis_a155860_R1
import Mathlib

-- Step oeis-a155860.R1.H1: hypothesis H1 of reduction oeis-a155860.R1.
-- Credit: @loopstudioapp

/-! For every odd `11 ≤ m ≤ 10000` some `1 ≤ x, y ≤ 14` has `m - 2^x - 3 * 2^y ≥ 3` prime.
Primality is trial division up to the square root (`ptest`, proved sound from
`Nat.prime_def_le_sqrt`); four kernel computations cover the range. -/

namespace OMA.Step_oeis_a155860_R1_H1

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

/-- Some `1 ≤ x, y ≤ 14` leaves a tested prime `m - 2^x - 3 * 2^y ≥ 3`. -/
def good (m : ℕ) : Bool :=
  (List.range' 1 14).any (fun x => (List.range' 1 14).any (fun y =>
    decide (2 ^ x + 3 * 2 ^ y + 3 ≤ m) && ptest (m - 2 ^ x - 3 * 2 ^ y)))

theorem good_sound {m : ℕ} (h : good m = true) :
    ∃ p x y : ℕ, p.Prime ∧ p ≠ 2 ∧ 1 ≤ x ∧ 1 ≤ y ∧ p + 2 ^ x + 3 * 2 ^ y = m := by
  unfold good at h
  simp only [List.any_eq_true, List.mem_range'_1, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨x, hx, y, hy, hle, hp⟩ := h
  refine ⟨m - 2 ^ x - 3 * 2 ^ y, x, y, ptest_sound hp, ?_, by omega, by omega, ?_⟩
  · generalize 2 ^ x = A at hle
    generalize 2 ^ y = B at hle
    omega
  · generalize 2 ^ x = A at hle ⊢
    generalize 2 ^ y = B at hle ⊢
    omega

theorem c1 : (List.range' 11 2490).all (fun m => m % 2 == 0 || good m) = true := by
  decide +kernel

theorem c2 : (List.range' 2501 2500).all (fun m => m % 2 == 0 || good m) = true := by
  decide +kernel

theorem c3 : (List.range' 5001 2500).all (fun m => m % 2 == 0 || good m) = true := by
  decide +kernel

theorem c4 : (List.range' 7501 2500).all (fun m => m % 2 == 0 || good m) = true := by
  decide +kernel

theorem all_good {m : ℕ} (h1 : 11 ≤ m) (h2 : m ≤ 10000) : (m % 2 == 0 || good m) = true := by
  rcases (show m < 2501 ∨ (2501 ≤ m ∧ m < 5001) ∨ (5001 ≤ m ∧ m < 7501) ∨ 7501 ≤ m by omega)
    with h | h | h | h
  · exact List.all_eq_true.mp c1 m (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  · exact List.all_eq_true.mp c2 m (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  · exact List.all_eq_true.mp c3 m (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  · exact List.all_eq_true.mp c4 m (List.mem_range'_1.mpr ⟨by omega, by omega⟩)

end OMA.Step_oeis_a155860_R1_H1

open OMA.Step_oeis_a155860_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a155860_R1.H1 := by
  intro m hm h10 hle
  have hg := all_good (m := m) (by omega) hle
  have hodd : m % 2 = 1 := Nat.odd_iff.mp hm
  simp only [Bool.or_eq_true, beq_iff_eq] at hg
  rcases hg with hg | hg
  · omega
  · exact good_sound hg
