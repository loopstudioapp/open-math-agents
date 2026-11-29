import OMAStatements.S_oeis_a291635
-- Reduction oeis-a291635.R1 of A291635 (four squares with x + 2y + 5z - 2, +0, +4, +10 all prime).
-- Credit: @loopstudioapp
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-! # Finite range and tail for the A291635 conjecture
H1 is the finite range `n ≤ 2000`, H2 is the open tail `n > 2000`. -/

namespace OMA.R_oeis_a291635_R1

/-- The range `n ≤ 2000`. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → ¬ 4 ∣ n → n ≤ 2000 →
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧ Nat.Prime (x + 2 * y + 5 * z) ∧
      Nat.Prime (x + 2 * y + 5 * z - 2) ∧ Nat.Prime (x + 2 * y + 5 * z + 4) ∧
      Nat.Prime (x + 2 * y + 5 * z + 10)

/-- The range `n > 2000`. -/
def H2 : Prop :=
  ∀ n : ℕ, 2000 < n → ¬ 4 ∣ n →
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧ Nat.Prime (x + 2 * y + 5 * z) ∧
      Nat.Prime (x + 2 * y + 5 * z - 2) ∧ Nat.Prime (x + 2 * y + 5 * z + 4) ∧
      Nat.Prime (x + 2 * y + 5 * z + 10)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a291635.main := by
  intro h1 h2 n hn h4
  by_cases h : n ≤ 2000
  · exact h1 n hn h4 h
  · exact h2 n (by omega) h4

end OMA.R_oeis_a291635_R1
