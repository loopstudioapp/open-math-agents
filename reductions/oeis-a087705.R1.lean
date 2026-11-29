import OMAStatements.S_oeis_a087705

-- Reduction oeis-a087705.R1 of A087705: iterating x ↦ (5/3)⌊x⌋ from n ≥ 2 reaches an integer
-- larger than n.
-- Credit: @loopstudioapp
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# oeis-a087705: a kernel-checkable initial range, and the open rest

* `H1`: the statement of `main` for `n ≤ 2000`. A finite statement, checked in the Lean kernel.
* `H2`: the same for every `n > 2000`. This is the open conjecture.
-/

namespace OMA.R_oeis_a087705_R1

open OMA.S_oeis_a087705

/-- The finite range. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → n ≤ 2000 → ∃ m : ℕ, (f^[m] n).den = 1 ∧ (n : ℚ) < f^[m] n

/-- The open part. -/
def H2 : Prop :=
  ∀ n : ℕ, 2000 < n → ∃ m : ℕ, (f^[m] n).den = 1 ∧ (n : ℚ) < f^[m] n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a087705.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 2000
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a087705_R1
