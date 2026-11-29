import OMAStatements.S_oeis_a230668
-- Reduction oeis-a230668.R1 of A230668 (five consecutive odd primes or base-2 pseudoprimes).
-- Credit: @loopstudioapp
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-! # Finite range and tail for the A230668 conjecture
H1 is the finite range `m ≤ 30000`, H2 is the open tail `m > 30000`. -/

namespace OMA.R_oeis_a230668_R1

open OMA.S_oeis_a230668

/-- The range `m ≤ 30000`. -/
def H1 : Prop :=
  ∀ m : ℕ, Odd m → m ≤ 30000 → (∀ i : ℕ, i < 5 → Good (m + 2 * i)) → m % 10 = 1

/-- The range `m > 30000`. -/
def H2 : Prop :=
  ∀ m : ℕ, Odd m → 30000 < m → (∀ i : ℕ, i < 5 → Good (m + 2 * i)) → m % 10 = 1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a230668.main := by
  intro h1 h2 m hm hg
  by_cases h : m ≤ 30000
  · exact h1 m hm h hg
  · exact h2 m hm (by omega) hg

end OMA.R_oeis_a230668_R1
