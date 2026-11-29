import OMAStatements.S_oeis_a351206

-- Reduction oeis-a351206.R1 of A351206: every n has m > 0 and y ≤ z with m^4 n = m^4 x^4 + y^4 + z^4 + 7 w^2
-- Credit: @loopstudioapp
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
The cases `n < 250` are settled here by explicit witnesses `(m, x, y, z, w)` (found by a computer
search, with `m ≤ 10`, and checked by `norm_num`). What remains is split by the parity of `n`.
-/

namespace OMA.R_oeis_a351206_R1

/-- Even `n ≥ 250`. -/
def H1 : Prop :=
  ∀ n : ℕ, 250 ≤ n → Even n → ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧
    m ^ 4 * n = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2

/-- Odd `n ≥ 250`. -/
def H2 : Prop :=
  ∀ n : ℕ, 250 ≤ n → Odd n → ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧
    m ^ 4 * n = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2

/-- Every `n < 250`, by explicit witnesses. -/
theorem small : ∀ n : ℕ, n < 250 → ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧
    m ^ 4 * n = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 := by
  intro n hn
  interval_cases n
  · exact ⟨1, 0, 0, 0, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 0, 1, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 1, 1, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 1, 1, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 0, 0, 1, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 0, 1, 2, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 1, 2, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 0, 0, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 0, 1, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 1, 1, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 1, 1, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 0, 0, 1, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 0, 1, 2, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 1, 2, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 0, 0, 7, 13, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 0, 2, 2, 13, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 0, 2, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 1, 2, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 1, 2, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 0, 8, 11, 29, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 0, 1, 4, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 1, 4, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 2, 2, 13, 67, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 0, 2, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 1, 2, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 1, 2, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 3, 4, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 0, 1, 4, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 0, 0, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 0, 1, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 1, 1, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 1, 1, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 2, 2, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 2, 2, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 4, 5, 16, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 1, 6, 9, 11, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 1, 4, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 1, 2, 5, 35, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 0, 13, 24, 53, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 2, 2, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 2, 2, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 3, 4, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 1, 5, 6, 35, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 0, 0, 5, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 0, 2, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 1, 2, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 1, 2, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 5, 7, 10, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 2, 2, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 4, 5, 16, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 0, 0, 5, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 0, 2, 5, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 2, 5, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 0, 0, 1, 11, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 0, 1, 2, 11, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 2, 2, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 2, 8, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 2, 5, 6, 35, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 0, 0, 3, 11, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 0, 4, 5, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 2, 2, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 2, 2, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 5, 7, 10, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 0, 0, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 0, 1, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 1, 1, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 1, 1, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 4, 5, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 0, 9, 10, 11, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 0, 1, 4, 11, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 1, 4, 11, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 2, 8, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 1, 10, 11, 195, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 2, 14, 17, 253, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 0, 3, 4, 11, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 0, 1, 2, 13, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 2, 2, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 0, 14, 21, 277, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2, 3, 13, 38, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 0, 2, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 1, 2, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 0, 3, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 1, 3, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 1, 3, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 2, 9, 10, 11, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 0, 1, 6, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 1, 6, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 2, 10, 11, 195, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 0, 3, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 1, 3, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 1, 3, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 3, 6, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 0, 1, 6, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 0, 2, 5, 11, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 2, 5, 11, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 2, 2, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 2, 2, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 2, 3, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 2, 3, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 0, 7, 10, 43, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 1, 7, 10, 43, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 1, 6, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 0, 7, 26, 283, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 1, 7, 26, 283, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 2, 3, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 2, 3, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 3, 6, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 0, 18, 31, 77, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 0, 4, 5, 11, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 0, 3, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 1, 3, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 1, 3, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 0, 0, 4, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 0, 1, 4, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 1, 1, 4, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 1, 1, 4, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 0, 7, 12, 403, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 3, 2, 5, 35, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 0, 6, 19, 387, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 1, 6, 19, 387, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 2, 3, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 7, 7, 23, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 3, 5, 6, 35, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 1, 16, 115, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 0, 5, 6, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 2, 3, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 2, 3, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 5, 7, 10, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 0, 2, 4, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 1, 2, 4, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 1, 2, 4, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 0, 5, 6, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 5, 6, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 1, 17, 26, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 0, 1, 6, 11, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 1, 6, 11, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 2, 8, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 0, 3, 17, 17, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1, 3, 17, 17, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 0, 3, 6, 11, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 3, 6, 11, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 2, 3, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 1, 14, 31, 253, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3, 3, 13, 38, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 0, 3, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 1, 3, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 1, 3, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 5, 6, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 2, 17, 26, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 0, 0, 13, 37, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 1, 6, 11, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 1, 4, 13, 37, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 0, 1, 12, 103, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 0, 1, 5, 41, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 0, 0, 7, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 0, 2, 7, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 2, 7, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1, 2, 2, 118, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 0, 0, 1, 19, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 0, 1, 2, 19, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 2, 3, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 2, 3, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 3, 3, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 3, 3, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 0, 2, 3, 19, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 2, 3, 19, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 1, 6, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 0, 2, 13, 45, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 1, 2, 13, 45, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 3, 3, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 3, 3, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 4, 7, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 0, 6, 13, 45, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 0, 5, 6, 11, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 0, 1, 4, 19, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 0, 0, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 0, 1, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 1, 1, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 1, 1, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 0, 3, 4, 19, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 3, 4, 19, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 1, 2, 11, 67, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 1, 19, 36, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 2, 2, 13, 45, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 0, 4, 11, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 3, 3, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 4, 7, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 1, 5, 14, 35, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 2, 6, 13, 45, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 5, 6, 11, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 3, 3, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 0, 2, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 1, 2, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 0, 3, 4, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 1, 3, 4, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 1, 3, 4, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 2, 2, 11, 67, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 0, 0, 5, 19, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 0, 2, 5, 19, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 0, 2, 3, 21, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 2, 3, 21, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 1, 11, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 1, 4, 5, 85, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 0, 0, 7, 11, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 0, 2, 7, 11, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 2, 7, 11, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 3, 3, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 2, 2, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 2, 2, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 2, 3, 4, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 2, 3, 4, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 0, 0, 11, 75, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 5, 6, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 0, 4, 5, 19, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 0, 3, 4, 21, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 3, 4, 21, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 0, 5, 8, 85, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 1, 5, 8, 85, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3, 3, 17, 17, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 0, 4, 7, 11, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 4, 7, 11, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 7, 8, 38, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 2, 10, 13, 45, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 2, 2, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 0, 0, 7, 13, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 3, 3, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 3, 3, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 1, 5, 40, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 1, 8, 11, 75, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 4, 5, 19, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 3, 4, 21, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 1, 12, 13, 37, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 0, 0, 5, 21, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 0, 2, 5, 21, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 2, 5, 21, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 0, 6, 7, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 6, 7, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3, 2, 2, 118, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 3, 13, 16, 125, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 0, 1, 6, 19, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 0, 4, 7, 13, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 3, 3, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 0, 6, 7, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 3, 3, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 0, 3, 6, 19, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 3, 6, 19, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 0, 7, 10, 85, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 0, 10, 10, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 0, 4, 5, 21, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 4, 5, 21, by norm_num, by norm_num, by norm_num⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a351206.main := by
  intro h1 h2 n
  rcases Nat.lt_or_ge n 250 with hn | hn
  · exact small n hn
  · rcases Nat.even_or_odd n with he | ho
    · exact h1 n hn he
    · exact h2 n hn ho

end OMA.R_oeis_a351206_R1
