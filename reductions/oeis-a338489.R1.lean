import OMAStatements.S_oeis_a338489

-- Reduction oeis-a338489.R1 of A338489: n! is triangular only for n = 0, 1, 3, 5.
-- Credit: @loopstudioapp
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Finite range and tail for A338489
Credit: @loopstudioapp

H1 is the statement for `n < 500` (checked by computation in its own step). H2 is the open
tail: no factorial `n!` with `n ≥ 500` is triangular.
-/

namespace OMA.R_oeis_a338489_R1

/-- The finite range `n < 500`. -/
def H1 : Prop :=
  ∀ n : ℕ, n < 500 →
    ((∃ k : ℕ, n.factorial = k * (k + 1) / 2) ↔ n = 0 ∨ n = 1 ∨ n = 3 ∨ n = 5)

/-- The open tail `n ≥ 500`. -/
def H2 : Prop :=
  ∀ n : ℕ, 500 ≤ n → ¬ ∃ k : ℕ, n.factorial = k * (k + 1) / 2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a338489.main := by
  intro h1 h2 n
  rcases lt_or_ge n 500 with h | h
  · exact h1 n h
  · constructor
    · intro hk
      exact absurd hk (h2 n h)
    · intro hn
      omega

end OMA.R_oeis_a338489_R1
