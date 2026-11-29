import OMAStatements.S_oeis_a083414

-- Reduction oeis-a083414.R1 of A083414: every column of the n x n array of 1..n^2 that is
-- coprime to n contains a prime.
-- Credit: @loopstudioapp
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# oeis-a083414: a kernel-checkable initial range, and the open rest

* `H1`: the statement of `main` for `n ≤ 150`. A finite statement, checked in the Lean kernel.
* `H2`: the same for every `n > 150`. This is the open conjecture.
-/

namespace OMA.R_oeis_a083414_R1

/-- The finite range. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → n ≤ 150 → ∀ k : ℕ, 1 ≤ k → k ≤ n → Nat.Coprime k n →
    ∃ i : ℕ, i < n ∧ Nat.Prime (i * n + k)

/-- The open part. -/
def H2 : Prop :=
  ∀ n : ℕ, 150 < n → ∀ k : ℕ, 1 ≤ k → k ≤ n → Nat.Coprime k n →
    ∃ i : ℕ, i < n ∧ Nat.Prime (i * n + k)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a083414.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 150
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a083414_R1
