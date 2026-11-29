import OMAReductions.R_oeis_a005843_R1
import Mathlib

-- Step oeis-a005843.R1.H1: hypothesis H1 of reduction oeis-a005843.R1.
-- Credit: @loopstudioapp

/-! Closed forms of the alternating sums: `S(2m) = -2m` and `S(2m+1) = 2m+2`, by induction on
`m`. Both identities of `H1` follow by splitting `n` by parity. -/

namespace OMA.Step_oeis_a005843_R1_H1

open OMA.S_oeis_a005843

theorem alt_succ (n : ℕ) :
    altSum (n + 1) = altSum n + (-1 : ℤ) ^ n * (2 * ((n : ℤ) + 1)) := by
  unfold altSum
  rw [Finset.sum_Icc_succ_top (by omega)]
  simp [a]

theorem alt_closed (m : ℕ) :
    altSum (2 * m) = -(2 * (m : ℤ)) ∧ altSum (2 * m + 1) = 2 * (m : ℤ) + 2 := by
  induction m with
  | zero =>
    refine ⟨by simp [altSum], ?_⟩
    rw [alt_succ]
    simp [altSum]
  | succ m ih =>
    have e1 : 2 * (m + 1) = (2 * m + 1) + 1 := by ring
    have h1 : altSum (2 * (m + 1)) = -(2 * ((m + 1 : ℕ) : ℤ)) := by
      rw [e1, alt_succ, ih.2, pow_succ, pow_mul]
      push_cast
      ring
    refine ⟨h1, ?_⟩
    rw [alt_succ, h1, pow_mul]
    push_cast
    ring

end OMA.Step_oeis_a005843_R1_H1

open OMA.S_oeis_a005843 OMA.Step_oeis_a005843_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a005843_R1.H1 := by
  refine ⟨fun n _ => ?_, fun n _ => ?_⟩
  · rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · rw [(alt_closed m).1]
      have : (2 * m + 1) / 2 = m := by omega
      simp only [A052928, this, pow_succ, pow_mul]
      push_cast
      ring
    · rw [(alt_closed m).2]
      have : (2 * m + 1 + 1) / 2 = m + 1 := by omega
      simp only [A052928, this, pow_succ, pow_mul]
      push_cast
      ring
  · rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · rw [(alt_closed m).1]
      have : (2 * m + 1) / 2 = m := by omega
      simp only [A002378, A008794, this]
      push_cast
      ring
    · rw [(alt_closed m).2]
      have : (2 * m + 1 + 1) / 2 = m + 1 := by omega
      simp only [A002378, A008794, this]
      push_cast
      ring
