import OMAStatements.S_oeis_a083514

-- Reduction oeis-a083514.R1 of A083514: iterating x ↦ (4/3)⌈x⌉ from 3n+1 reaches an integer
-- larger than 3n+1.
-- Credit: @loopstudioapp
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# oeis-a083514: a kernel-checkable initial range, and the open rest

* `H1`: the statement of `main` for `n ≤ 2000`. A finite statement, checked in the Lean kernel.
* `H2`: the same for every `n > 2000`. This is the open conjecture.
-/

namespace OMA.R_oeis_a083514_R1

open OMA.S_oeis_a083514

/-- The finite range. -/
def H1 : Prop :=
  ∀ n : ℕ, n ≤ 2000 → ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ,
    f^[k] ((3 * n + 1 : ℕ) : ℚ) = (m : ℚ) ∧ ((3 * n + 1 : ℕ) : ℤ) < m

/-- The open part. -/
def H2 : Prop :=
  ∀ n : ℕ, 2000 < n → ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ,
    f^[k] ((3 * n + 1 : ℕ) : ℚ) = (m : ℚ) ∧ ((3 * n + 1 : ℕ) : ℤ) < m

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a083514.main := by
  intro h1 h2 n
  by_cases h : n ≤ 2000
  · exact h1 n h
  · exact h2 n (by omega)

end OMA.R_oeis_a083514_R1
