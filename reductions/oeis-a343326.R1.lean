import OMAStatements.S_oeis_a343326
-- Reduction oeis-a343326.R1 of A343326 (n = floor((3(a^3 + b^3) + c^3 + d^3) / 6)).
-- Credit: @loopstudioapp
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-! # Finite range and tail for the A343326 conjecture
H1 is the finite range `n ≤ 2000`, H2 is the open tail `n > 2000`. -/

namespace OMA.R_oeis_a343326_R1

/-- The range `n ≤ 2000`. -/
def H1 : Prop :=
  ∀ n : ℕ, n ≤ 2000 → ∃ a b c d : ℕ, max b 1 ≤ a ∧ max d 1 ≤ c ∧
    (3 * (a ^ 3 + b ^ 3) + (c ^ 3 + d ^ 3)) / 6 = n

/-- The range `n > 2000`. -/
def H2 : Prop :=
  ∀ n : ℕ, 2000 < n → ∃ a b c d : ℕ, max b 1 ≤ a ∧ max d 1 ≤ c ∧
    (3 * (a ^ 3 + b ^ 3) + (c ^ 3 + d ^ 3)) / 6 = n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a343326.main := by
  intro h1 h2 n
  by_cases h : n ≤ 2000
  · exact h1 n h
  · exact h2 n (by omega)

end OMA.R_oeis_a343326_R1
