import OMAStatements.S_oeis_a263977
import Mathlib

-- Reduction oeis-a263977.R1 of A263977: for every even k > 0 there is a prime p with k^2 + p^2 prime
-- Credit: @loopstudioapp
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
The cases `k ≤ 1000` are settled here by explicit witnesses (the prime `p`, found by a computer search
and checked by `norm_num`). What remains is split into two hypotheses.
-/

namespace OMA.R_oeis_a263977_R1

/-- `k > 1000` with `k % 4 = 0`. -/
def H1 : Prop :=
  ∀ k : ℕ, 0 < k → Even k → 1000 < k → k % 4 = 0 →
    ∃ p : ℕ, p.Prime ∧ (k ^ 2 + p ^ 2).Prime

/-- `k > 1000` with `k % 4 = 2`. -/
def H2 : Prop :=
  ∀ k : ℕ, 0 < k → Even k → 1000 < k → k % 4 = 2 →
    ∃ p : ℕ, p.Prime ∧ (k ^ 2 + p ^ 2).Prime

/-- Every `k ≤ 1000`, by explicit witnesses. -/
theorem small : ∀ k : ℕ, 0 < k → Even k → k ≤ 1000 →
    ∃ p : ℕ, p.Prime ∧ (k ^ 2 + p ^ 2).Prime := by
  intro k hlo heven hs
  interval_cases k
  · exact absurd heven (by decide)
  · exact ⟨3, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨5, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨5, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨3, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨3, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨7, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨11, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨5, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨5, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨3, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨5, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨5, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨5, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨5, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨11, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨3, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨5, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨5, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨3, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨3, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨5, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨19, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨5, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨13, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨7, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨3, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨11, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨11, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨3, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨13, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨3, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨11, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨29, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨5, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨3, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨5, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨5, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨5, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨7, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨7, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨3, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨11, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨11, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨3, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨11, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨7, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨5, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨5, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨3, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨3, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨5, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨11, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨5, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨5, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨3, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨3, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨59, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨11, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨3, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨7, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨13, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨5, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨5, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨7, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨11, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨5, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨5, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨5, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨5, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨3, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨3, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨11, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨5, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨5, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨7, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨23, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨5, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨19, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨5, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨3, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨7, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨5, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨5, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨13, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨3, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨7, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨19, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨19, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨17, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨13, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨5, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨19, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨29, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨3, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨3, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨7, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨19, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨59, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨5, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨3, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨3, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨5, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨5, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨7, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨11, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨3, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨5, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨5, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨3, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨3, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨7, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨31, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨11, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨5, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨13, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨5, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨11, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨5, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨13, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨7, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨3, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨5, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨11, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨7, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨7, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨17, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨19, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨11, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨13, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨19, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨5, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨29, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨11, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨5, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨7, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨37, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨19, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨19, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨17, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨13, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨5, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨5, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨31, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨17, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨11, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨7, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨5, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨5, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨3, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨11, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨5, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨29, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨19, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨3, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨7, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨5, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨5, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨5, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨5, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨3, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨43, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨11, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨11, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨5, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨7, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨3, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨5, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨5, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨5, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨13, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨5, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨5, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨19, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨23, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨3, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨7, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨61, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨5, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨3, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨13, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨13, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨19, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨5, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨3, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨7, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨7, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨5, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨11, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨13, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨3, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨3, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨5, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨5, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨17, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨17, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨5, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨101, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨5, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨5, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨3, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨13, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨11, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨79, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨47, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨3, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨3, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨11, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨5, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨5, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨11, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨3, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨5, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨5, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨17, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨7, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨5, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨59, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨5, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨13, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨7, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨5, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨5, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨5, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨3, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨7, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨5, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨11, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨11, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨5, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨17, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨13, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨11, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨19, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨17, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨11, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨3, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨11, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨5, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨5, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨7, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨3, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨5, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨31, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨13, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨3, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨37, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨11, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨41, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨17, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨7, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨3, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨5, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨29, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨7, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨13, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨3, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨5, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨5, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨13, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨17, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨7, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨11, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨31, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨5, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨3, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨13, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨19, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨5, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨3, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨7, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨3, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨5, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨11, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨17, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨23, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨5, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨5, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨29, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨13, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨11, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨7, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨19, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨11, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨3, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨7, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨3, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨11, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨5, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨3, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨11, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨7, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨71, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨11, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨5, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨7, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨67, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨29, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨59, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨3, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨7, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨5, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨11, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨5, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨3, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨7, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨13, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨5, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨19, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨5, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨43, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨17, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨5, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨31, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨3, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨23, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨3, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨5, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨41, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨23, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨3, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨5, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨11, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨11, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨5, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨7, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨13, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨29, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨19, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨5, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨7, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨3, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨19, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨19, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨7, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨19, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨5, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨19, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨5, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨37, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨3, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨3, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨5, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨5, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨3, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨37, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨7, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨19, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨19, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨3, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨11, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨7, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨41, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨5, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨37, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨7, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨7, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨19, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨19, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨13, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨11, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨5, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨5, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨61, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨23, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨7, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨5, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨11, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨5, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨13, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨3, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨13, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨5, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨41, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨3, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨11, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨7, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨5, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨11, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨13, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨11, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨7, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨19, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨19, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨7, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨19, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨5, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨89, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨5, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨5, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨11, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨5, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨29, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨11, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨13, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨7, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨13, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨19, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨31, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨5, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨3, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨3, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨11, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨5, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨7, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨11, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨3, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨19, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨29, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨3, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨11, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨17, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨41, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨19, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨5, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨11, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨5, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨5, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨41, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨5, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨13, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨5, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨19, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨41, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨7, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨3, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨5, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨29, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨5, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨37, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨7, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨5, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨31, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨11, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨43, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨23, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨7, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨5, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨41, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨5, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨23, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨17, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨5, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨19, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨5, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨3, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨7, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨29, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨41, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨7, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨7, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨3, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨11, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨11, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨5, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨3, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨5, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨5, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨29, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨23, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨17, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨3, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨29, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨29, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨13, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨13, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨13, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨5, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨5, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨17, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨11, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨13, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨5, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨19, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨7, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨13, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨3, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨5, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨29, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨3, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨17, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨5, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨11, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨31, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨3, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨7, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨7, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨11, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨19, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨43, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨11, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨3, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨11, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨5, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨7, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨7, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨17, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨5, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨29, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨13, by norm_num⟩
  · exact absurd heven (by decide)
  · exact ⟨11, by norm_num⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a263977.main := by
  intro h1 h2 k hlo heven
  rcases Nat.lt_or_ge 1000 k with hl | hs
  ·
    have hpar := Nat.even_iff.mp heven
    rcases (show k % 4 = 0 ∨ k % 4 = 2 by omega) with hc | hc
    · exact h1 k hlo heven hl hc
    · exact h2 k hlo heven hl hc
  · exact small k hlo heven hs

end OMA.R_oeis_a263977_R1
