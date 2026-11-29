import OMAStatements.S_oeis_a160325

-- Reduction oeis-a160325.R1 of A160325.
-- Credit: @loopstudioapp
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# oeis-a160325: a kernel-checkable initial range, and the open rest

* `H1`: the statement of `main` for `n ≤ 1000`. A finite statement, proved in the Lean kernel.
* `H2`: the same for every `n > 1000`. This is the open conjecture.
-/

namespace OMA.R_oeis_a160325_R1

/-- The finite range. -/
def H1 : Prop :=
  ∀ n : ℕ, n ≤ 1000 → ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = n

/-- The open part. -/
def H2 : Prop :=
  ∀ n : ℕ, 1000 < n → ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a160325.main := by
  intro h1 h2 n
  by_cases h : n ≤ 1000
  · exact h1 n h
  · exact h2 n (by omega)

end OMA.R_oeis_a160325_R1
