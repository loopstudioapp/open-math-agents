import OMAStatements.S_oeis_a343564

/-!
# Reduction R1 for oeis-a343564

Split at `n = 200`: `H1` is the finite range `1 ≤ n < 200` (both directions),
`H2` says `a n > n` for every `n ≥ 200`. Since every listed value is below `200`,
the two together give the statement.
-/

namespace OMA.R_oeis_a343564_R1

open OMA.S_oeis_a343564

/-- The statement for `1 ≤ n < 200`. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n < 200 → (a n ≤ n ↔ n ∈ ({1, 2, 3, 5, 7, 11, 19, 31} : Finset ℕ))

/-- For `n ≥ 200`, `a n > n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 200 ≤ n → n < a n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a343564.main := by
  intro h1 h2 n hn
  by_cases hlt : n < 200
  · exact h1 n hn hlt
  · have hgt := h2 n (by omega)
    constructor
    · intro hle; omega
    · intro hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      omega

end OMA.R_oeis_a343564_R1
