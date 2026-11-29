import OMAReductions.R_oeis_a071681_R1
import Mathlib

-- Step oeis-a071681.R1.H1: hypothesis H1 of reduction oeis-a071681.R1.
-- Credit: @loopstudioapp

/-! For every prime `5 ≤ p < 10000` some prime `q < p` has `2 * p - q` prime. One kernel
computation scans `p`; primality is trial division up to the square root (`ptest`), proved
sound and complete from `Nat.prime_def_le_sqrt`. -/

namespace OMA.Step_oeis_a071681_R1_H1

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
  have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero hmod
  have hlt : Nat.sqrt n < n := Nat.sqrt_lt_self h.one_lt
  rcases h.eq_one_or_self_of_dvd d hdvd with h1 | h1 <;> omega

/-- `p` is not prime, or some `q < p` passes the test together with `2 * p - q`. -/
def good (p : ℕ) : Bool :=
  !(ptest p) || (List.range' 2 (p - 2)).any (fun q => ptest q && ptest (2 * p - q))

theorem good_sound {p : ℕ} (hp : p.Prime) (h : good p = true) :
    ∃ q : ℕ, q < p ∧ q.Prime ∧ (2 * p - q).Prime := by
  unfold good at h
  rw [ptest_complete hp, Bool.not_true, Bool.false_or, List.any_eq_true] at h
  obtain ⟨q, hq, hpq⟩ := h
  rw [List.mem_range'_1] at hq
  rw [Bool.and_eq_true] at hpq
  exact ⟨q, by omega, ptest_sound hpq.1, ptest_sound hpq.2⟩

theorem all_good : (List.range' 5 (10000 - 5)).all good = true := by decide +kernel

end OMA.Step_oeis_a071681_R1_H1

theorem OMA.solution : OMA.R_oeis_a071681_R1.H1 := by
  intro p hp h5 hlt
  apply OMA.Step_oeis_a071681_R1_H1.good_sound hp
  have h := OMA.Step_oeis_a071681_R1_H1.all_good
  rw [List.all_eq_true] at h
  exact h p (List.mem_range'_1.mpr ⟨h5, by omega⟩)
