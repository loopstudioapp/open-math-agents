import OMAStatements.S_oeis_a263204

/-!
# Reduction R1 for oeis-a263204

Split at `n = 300`: `H1` is the finite range `1 ≤ n < 300` (both directions),
`H2` says there is a twin prime pair strictly between `n ^ 2` and `(n + 2) ^ 2`
for every `n ≥ 300`.
-/

namespace OMA.R_oeis_a263204_R1

open OMA.S_oeis_a263204

/-- The statement for `1 ≤ n < 300`. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n < 300 → (HasTwinPairBetween n ↔ n ≠ 26)

/-- For `n ≥ 300` there is a twin prime pair between `n ^ 2` and `(n + 2) ^ 2`. -/
def H2 : Prop :=
  ∀ n : ℕ, 300 ≤ n → HasTwinPairBetween n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a263204.main := by
  intro h1 h2 n hn
  by_cases hlt : n < 300
  · exact h1 n hn hlt
  · have := h2 n (by omega)
    exact ⟨fun _ => by omega, fun _ => this⟩

end OMA.R_oeis_a263204_R1
