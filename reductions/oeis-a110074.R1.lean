import OMAStatements.S_oeis_a110074

/-!
# Reduction R1 for oeis-a110074

Split at `n = 400`: `H1` is the finite range `1 < n < 400` (both directions),
`H2` says no composite `n ≥ 400` satisfies `σ(n) = 2n - 3 φ(φ(n))`.
-/

namespace OMA.R_oeis_a110074_R1

open OMA.S_oeis_a110074

/-- The statement for `1 < n < 400`. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → n < 400 → ¬ n.Prime → (P n ↔ n = 369)

/-- No composite `n ≥ 400` satisfies the equation. -/
def H2 : Prop :=
  ∀ n : ℕ, 400 ≤ n → ¬ n.Prime → ¬ P n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a110074.main := by
  intro h1 h2 n hn hnp
  by_cases hlt : n < 400
  · exact h1 n hn hlt hnp
  · have := h2 n (by omega) hnp
    constructor
    · intro hP; exact absurd hP this
    · intro h; omega

end OMA.R_oeis_a110074_R1
