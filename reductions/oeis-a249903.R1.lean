import OMAStatements.S_oeis_a249903

/-!
# Reduction R1 for oeis-a249903

Split at `n = 3000`: `H1` is the finite range `n < 3000` (both directions),
`H2` says that for `n ≥ 3000` the numbers `2n - 1`, `2n + 1` and `σ(n)` are never all prime.
-/

namespace OMA.R_oeis_a249903_R1

/-- The statement for `n < 3000`. -/
def H1 : Prop :=
  ∀ n : ℕ, n < 3000 →
    ((2 * n - 1).Prime ∧ (2 * n + 1).Prime ∧ (ArithmeticFunction.sigma 1 n).Prime ↔ (n = 2 ∨ n = 9))

/-- For `n ≥ 3000`, the three numbers are not all prime. -/
def H2 : Prop :=
  ∀ n : ℕ, 3000 ≤ n →
    ¬ ((2 * n - 1).Prime ∧ (2 * n + 1).Prime ∧ (ArithmeticFunction.sigma 1 n).Prime)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a249903.main := by
  intro h1 h2 n
  by_cases hlt : n < 3000
  · exact h1 n hlt
  · have := h2 n (by omega)
    constructor
    · intro h; exact absurd h this
    · intro h; omega

end OMA.R_oeis_a249903_R1
