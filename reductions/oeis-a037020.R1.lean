import OMAStatements.S_oeis_a037020

-- Reduction oeis-a037020.R1 of A037020 (primes that are a sum of proper divisors).
-- Credit: @loopstudioapp
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Finite range and tail for A037020

H1 is the finite range `p ≤ 3000`, H2 is the open tail `p > 3000`.
-/

namespace OMA.R_oeis_a037020_R1

def H1 : Prop :=
  ∀ p : ℕ, Nat.Prime p → p ≠ 2 → p ≠ 5 → p ≤ 3000 →
    ∃ n : ℕ, 0 < n ∧ ∑ d ∈ n.properDivisors, d = p

def H2 : Prop :=
  ∀ p : ℕ, Nat.Prime p → 3000 < p →
    ∃ n : ℕ, 0 < n ∧ ∑ d ∈ n.properDivisors, d = p

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a037020.main := by
  intro h1 h2 p hp h2' h5
  by_cases h : p ≤ 3000
  · exact h1 p hp h2' h5 h
  · exact h2 p hp (by omega)

end OMA.R_oeis_a037020_R1
