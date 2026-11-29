import OMAStatements.S_oeis_a002620

-- Reduction oeis-a002620.R1 of A002620 (quarter-squares, prime between a(n) and a(n+1)).
-- Credit: @loopstudioapp
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Finite range and tail for the quarter-squares prime gap conjecture

H1 is the range 2 < n ≤ 1500, a finite check. H2 is the open tail n > 1500.
-/

namespace OMA.R_oeis_a002620_R1

open OMA.S_oeis_a002620

def H1 : Prop :=
  ∀ n : ℕ, 2 < n → n ≤ 1500 → ∃ p : ℕ, p.Prime ∧ n ^ 2 / 4 < p ∧ p < (n + 1) ^ 2 / 4

def H2 : Prop :=
  ∀ n : ℕ, 1500 < n → ∃ p : ℕ, p.Prime ∧ n ^ 2 / 4 < p ∧ p < (n + 1) ^ 2 / 4

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a002620.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 1500
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a002620_R1
