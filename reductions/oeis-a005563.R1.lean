import OMAStatements.S_oeis_a005563

/-!
# Reduction R1 for oeis-a005563 (Brocard's problem)

The right-to-left direction is a direct computation.
The left-to-right direction is split at `k = 100`: `H1` is the finite range `k < 100`,
`H2` says `k ! + 1` is never a square for `k ≥ 100`.
-/

namespace OMA.R_oeis_a005563_R1

/-- Below `k = 100`, the only solutions are `(5, 4)`, `(11, 5)` and `(71, 7)`. -/
def H1 : Prop :=
  ∀ n k : ℕ, k < 100 → n ^ 2 = k.factorial + 1 →
    n = 5 ∧ k = 4 ∨ n = 11 ∧ k = 5 ∨ n = 71 ∧ k = 7

/-- For `k ≥ 100`, `k ! + 1` is not a perfect square. -/
def H2 : Prop :=
  ∀ n k : ℕ, 100 ≤ k → n ^ 2 ≠ k.factorial + 1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a005563.main := by
  intro h1 h2 n k
  constructor
  · intro h
    by_cases hk : k < 100
    · exact h1 n k hk h
    · exact absurd h (h2 n k (by omega))
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide

end OMA.R_oeis_a005563_R1
