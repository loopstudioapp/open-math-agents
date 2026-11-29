import OMAStatements.S_oeis_a306614
-- Reduction oeis-a306614.R1 of A306614 (w^2 plus squares of triangular and pentagonal-type numbers).
-- Credit: @loopstudioapp
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-! # Finite range and tail for the A306614 conjecture
H1 is the finite range `n ≤ 2000`, H2 is the open tail `n > 2000`. -/

namespace OMA.R_oeis_a306614_R1

/-- The range `n ≤ 2000`. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → ¬ 8 ∣ n → n ≤ 2000 →
    ∃ w x y z : ℤ, 0 < w ∧ 0 ≤ x ∧
      (n : ℤ) = w ^ 2 + (x * (x + 1) / 2) ^ 2 + (y * (3 * y + 1) / 2) ^ 2 +
        (z * (5 * z + 1) / 2) ^ 2

/-- The range `n > 2000`. -/
def H2 : Prop :=
  ∀ n : ℕ, 2000 < n → ¬ 8 ∣ n →
    ∃ w x y z : ℤ, 0 < w ∧ 0 ≤ x ∧
      (n : ℤ) = w ^ 2 + (x * (x + 1) / 2) ^ 2 + (y * (3 * y + 1) / 2) ^ 2 +
        (z * (5 * z + 1) / 2) ^ 2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a306614.main := by
  intro h1 h2 n hn h8
  by_cases h : n ≤ 2000
  · exact h1 n hn h8 h
  · exact h2 n (by omega) h8

end OMA.R_oeis_a306614_R1
