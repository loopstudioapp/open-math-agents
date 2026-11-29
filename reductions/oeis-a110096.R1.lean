import OMAStatements.S_oeis_a110096
-- Reduction oeis-a110096.R1 of A110096 (some k > 0 with k + 2^1, ..., k + 2^n all prime).
-- Credit: @loopstudioapp
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-! # Finite range and tail for the A110096 conjecture
H1 is the finite range `n ≤ 9`, H2 is the open tail `n > 9`. -/

namespace OMA.R_oeis_a110096_R1

open OMA.S_oeis_a110096

/-- The range `1 ≤ n ≤ 9`. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n ≤ 9 → 0 < a n

/-- The range `n > 9`. -/
def H2 : Prop := ∀ n : ℕ, 9 < n → 0 < a n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a110096.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 9
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a110096_R1
