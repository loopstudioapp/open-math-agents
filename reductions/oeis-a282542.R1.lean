import OMAStatements.S_oeis_a282542

-- Reduction oeis-a282542.R1 of A282542: every n is x^2 + y^2 + z^2 + w^2 with x + 3*y + 5*z a square and one of y, z, w a square
-- Credit: @loopstudioapp
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
The cases `n < 200` are settled here by explicit witnesses (found by a computer search and
checked by `norm_num`). What remains is split by the parity of `n`.
-/

namespace OMA.R_oeis_a282542_R1

/-- Even `n ≥ 200`. -/
def H1 : Prop :=
  ∀ n : ℕ, 200 ≤ n → Even n → ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
    IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare y ∨ IsSquare z ∨ IsSquare w)

/-- Odd `n ≥ 200`. -/
def H2 : Prop :=
  ∀ n : ℕ, 200 ≤ n → Odd n → ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
    IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare y ∨ IsSquare z ∨ IsSquare w)

/-- Every `n < 200`, by explicit witnesses. -/
theorem small : ∀ n : ℕ, n < 200 → ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
    IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare y ∨ IsSquare z ∨ IsSquare w) := by
  intro n hn
  interval_cases n
  · exact ⟨0, 0, 0, 0, by norm_num, ⟨0, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨1, 0, 0, 0, by norm_num, ⟨1, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨1, 0, 0, 1, by norm_num, ⟨1, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨1, 1, 0, 1, by norm_num, ⟨2, by norm_num⟩, Or.inl ⟨1, by norm_num⟩⟩
  · exact ⟨0, 0, 0, 2, by norm_num, ⟨0, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨1, 0, 0, 2, by norm_num, ⟨1, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨1, 1, 0, 2, by norm_num, ⟨2, by norm_num⟩, Or.inl ⟨1, by norm_num⟩⟩
  · exact ⟨1, 1, 1, 2, by norm_num, ⟨3, by norm_num⟩, Or.inl ⟨1, by norm_num⟩⟩
  · exact ⟨0, 2, 2, 0, by norm_num, ⟨4, by norm_num⟩, Or.inr (Or.inr ⟨0, by norm_num⟩)⟩
  · exact ⟨0, 0, 0, 3, by norm_num, ⟨0, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨1, 0, 0, 3, by norm_num, ⟨1, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨1, 0, 3, 1, by norm_num, ⟨4, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨1, 1, 1, 3, by norm_num, ⟨3, by norm_num⟩, Or.inl ⟨1, by norm_num⟩⟩
  · exact ⟨3, 2, 0, 0, by norm_num, ⟨3, by norm_num⟩, Or.inr (Or.inl ⟨0, by norm_num⟩)⟩
  · exact ⟨1, 0, 3, 2, by norm_num, ⟨4, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨3, 1, 2, 1, by norm_num, ⟨4, by norm_num⟩, Or.inl ⟨1, by norm_num⟩⟩
  · exact ⟨4, 0, 0, 0, by norm_num, ⟨2, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨4, 0, 0, 1, by norm_num, ⟨2, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨4, 0, 1, 1, by norm_num, ⟨3, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨1, 0, 3, 3, by norm_num, ⟨4, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨4, 0, 0, 2, by norm_num, ⟨2, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨4, 0, 1, 2, by norm_num, ⟨3, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨2, 1, 4, 1, by norm_num, ⟨5, by norm_num⟩, Or.inl ⟨1, by norm_num⟩⟩
  · exact ⟨3, 1, 2, 3, by norm_num, ⟨4, by norm_num⟩, Or.inl ⟨1, by norm_num⟩⟩
  · exact ⟨0, 2, 2, 4, by norm_num, ⟨4, by norm_num⟩, Or.inr (Or.inr ⟨2, by norm_num⟩)⟩
  · exact ⟨4, 0, 0, 3, by norm_num, ⟨2, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨1, 0, 0, 5, by norm_num, ⟨1, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨1, 1, 0, 5, by norm_num, ⟨2, by norm_num⟩, Or.inl ⟨1, by norm_num⟩⟩
  · exact ⟨1, 1, 1, 5, by norm_num, ⟨3, by norm_num⟩, Or.inl ⟨1, by norm_num⟩⟩
  · exact ⟨0, 0, 5, 2, by norm_num, ⟨5, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨3, 1, 2, 4, by norm_num, ⟨4, by norm_num⟩, Or.inl ⟨1, by norm_num⟩⟩
  · exact ⟨5, 2, 1, 1, by norm_num, ⟨4, by norm_num⟩, Or.inr (Or.inl ⟨1, by norm_num⟩)⟩
  · exact ⟨4, 0, 0, 4, by norm_num, ⟨2, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨4, 0, 1, 4, by norm_num, ⟨3, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨0, 0, 5, 3, by norm_num, ⟨5, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨1, 0, 3, 5, by norm_num, ⟨4, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨0, 0, 0, 6, by norm_num, ⟨0, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨1, 0, 0, 6, by norm_num, ⟨1, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨6, 1, 0, 1, by norm_num, ⟨3, by norm_num⟩, Or.inl ⟨1, by norm_num⟩⟩
  · exact ⟨1, 1, 1, 6, by norm_num, ⟨3, by norm_num⟩, Or.inl ⟨1, by norm_num⟩⟩
  · exact ⟨6, 0, 2, 0, by norm_num, ⟨4, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨4, 0, 0, 5, by norm_num, ⟨2, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨4, 0, 1, 5, by norm_num, ⟨3, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨1, 5, 4, 1, by norm_num, ⟨6, by norm_num⟩, Or.inr (Or.inl ⟨2, by norm_num⟩)⟩
  · exact ⟨6, 0, 2, 2, by norm_num, ⟨4, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨5, 0, 4, 2, by norm_num, ⟨5, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨1, 0, 3, 6, by norm_num, ⟨4, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨3, 1, 6, 1, by norm_num, ⟨6, by norm_num⟩, Or.inl ⟨1, by norm_num⟩⟩
  · exact ⟨4, 4, 0, 4, by norm_num, ⟨4, by norm_num⟩, Or.inl ⟨2, by norm_num⟩⟩
  · exact ⟨0, 0, 0, 7, by norm_num, ⟨0, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨1, 0, 0, 7, by norm_num, ⟨1, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨1, 0, 7, 1, by norm_num, ⟨6, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨4, 0, 0, 6, by norm_num, ⟨2, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨4, 0, 1, 6, by norm_num, ⟨3, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨1, 0, 7, 2, by norm_num, ⟨6, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨3, 1, 6, 3, by norm_num, ⟨6, by norm_num⟩, Or.inl ⟨1, by norm_num⟩⟩
  · exact ⟨6, 0, 2, 4, by norm_num, ⟨4, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨5, 0, 4, 4, by norm_num, ⟨5, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨7, 3, 0, 0, by norm_num, ⟨4, by norm_num⟩, Or.inr (Or.inl ⟨0, by norm_num⟩)⟩
  · exact ⟨1, 0, 3, 7, by norm_num, ⟨4, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨7, 1, 3, 1, by norm_num, ⟨5, by norm_num⟩, Or.inl ⟨1, by norm_num⟩⟩
  · exact ⟨0, 0, 5, 6, by norm_num, ⟨5, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨6, 1, 0, 5, by norm_num, ⟨3, by norm_num⟩, Or.inl ⟨1, by norm_num⟩⟩
  · exact ⟨3, 1, 2, 7, by norm_num, ⟨4, by norm_num⟩, Or.inl ⟨1, by norm_num⟩⟩
  · exact ⟨0, 0, 0, 8, by norm_num, ⟨0, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨4, 0, 0, 7, by norm_num, ⟨2, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨4, 0, 1, 7, by norm_num, ⟨3, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨8, 1, 1, 1, by norm_num, ⟨4, by norm_num⟩, Or.inl ⟨1, by norm_num⟩⟩
  · exact ⟨7, 1, 3, 3, by norm_num, ⟨5, by norm_num⟩, Or.inl ⟨1, by norm_num⟩⟩
  · exact ⟨2, 4, 7, 0, by norm_num, ⟨7, by norm_num⟩, Or.inl ⟨2, by norm_num⟩⟩
  · exact ⟨8, 1, 1, 2, by norm_num, ⟨4, by norm_num⟩, Or.inl ⟨1, by norm_num⟩⟩
  · exact ⟨3, 1, 6, 5, by norm_num, ⟨6, by norm_num⟩, Or.inl ⟨1, by norm_num⟩⟩
  · exact ⟨6, 0, 6, 0, by norm_num, ⟨6, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨6, 0, 6, 1, by norm_num, ⟨6, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨1, 0, 3, 8, by norm_num, ⟨4, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨1, 0, 7, 5, by norm_num, ⟨6, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨6, 0, 2, 6, by norm_num, ⟨4, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨5, 0, 4, 6, by norm_num, ⟨5, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨3, 1, 2, 8, by norm_num, ⟨4, by norm_num⟩, Or.inl ⟨1, by norm_num⟩⟩
  · exact ⟨5, 2, 1, 7, by norm_num, ⟨4, by norm_num⟩, Or.inr (Or.inl ⟨1, by norm_num⟩)⟩
  · exact ⟨4, 0, 0, 8, by norm_num, ⟨2, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨9, 0, 0, 0, by norm_num, ⟨3, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨9, 0, 0, 1, by norm_num, ⟨3, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨1, 1, 0, 9, by norm_num, ⟨2, by norm_num⟩, Or.inl ⟨1, by norm_num⟩⟩
  · exact ⟨1, 1, 1, 9, by norm_num, ⟨3, by norm_num⟩, Or.inl ⟨1, by norm_num⟩⟩
  · exact ⟨9, 0, 0, 2, by norm_num, ⟨3, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨1, 0, 7, 6, by norm_num, ⟨6, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨1, 1, 9, 2, by norm_num, ⟨7, by norm_num⟩, Or.inl ⟨1, by norm_num⟩⟩
  · exact ⟨6, 0, 6, 4, by norm_num, ⟨6, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨6, 0, 2, 7, by norm_num, ⟨4, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨9, 0, 0, 3, by norm_num, ⟨3, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨1, 0, 3, 9, by norm_num, ⟨4, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨1, 1, 9, 3, by norm_num, ⟨7, by norm_num⟩, Or.inl ⟨1, by norm_num⟩⟩
  · exact ⟨3, 2, 8, 4, by norm_num, ⟨7, by norm_num⟩, Or.inr (Or.inr ⟨2, by norm_num⟩)⟩
  · exact ⟨8, 1, 5, 2, by norm_num, ⟨6, by norm_num⟩, Or.inl ⟨1, by norm_num⟩⟩
  · exact ⟨3, 1, 2, 9, by norm_num, ⟨4, by norm_num⟩, Or.inl ⟨1, by norm_num⟩⟩
  · exact ⟨4, 4, 0, 8, by norm_num, ⟨4, by norm_num⟩, Or.inl ⟨2, by norm_num⟩⟩
  · exact ⟨9, 0, 0, 4, by norm_num, ⟨3, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨4, 0, 1, 9, by norm_num, ⟨3, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨1, 0, 7, 7, by norm_num, ⟨6, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨0, 0, 0, 10, by norm_num, ⟨0, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨1, 0, 0, 10, by norm_num, ⟨1, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨1, 1, 0, 10, by norm_num, ⟨2, by norm_num⟩, Or.inl ⟨1, by norm_num⟩⟩
  · exact ⟨1, 1, 1, 10, by norm_num, ⟨3, by norm_num⟩, Or.inl ⟨1, by norm_num⟩⟩
  · exact ⟨6, 0, 2, 8, by norm_num, ⟨4, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨5, 0, 4, 8, by norm_num, ⟨5, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨9, 0, 0, 5, by norm_num, ⟨3, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨7, 3, 0, 7, by norm_num, ⟨4, by norm_num⟩, Or.inr (Or.inl ⟨0, by norm_num⟩)⟩
  · exact ⟨6, 0, 6, 6, by norm_num, ⟨6, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨10, 0, 3, 0, by norm_num, ⟨5, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨10, 0, 3, 1, by norm_num, ⟨5, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨5, 2, 1, 9, by norm_num, ⟨4, by norm_num⟩, Or.inr (Or.inl ⟨1, by norm_num⟩)⟩
  · exact ⟨4, 4, 4, 8, by norm_num, ⟨6, by norm_num⟩, Or.inl ⟨2, by norm_num⟩⟩
  · exact ⟨10, 0, 3, 2, by norm_num, ⟨5, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨1, 0, 7, 8, by norm_num, ⟨6, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨8, 1, 1, 7, by norm_num, ⟨4, by norm_num⟩, Or.inl ⟨1, by norm_num⟩⟩
  · exact ⟨4, 0, 0, 10, by norm_num, ⟨2, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨9, 0, 0, 6, by norm_num, ⟨3, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨10, 0, 3, 3, by norm_num, ⟨5, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨1, 1, 9, 6, by norm_num, ⟨7, by norm_num⟩, Or.inl ⟨1, by norm_num⟩⟩
  · exact ⟨10, 2, 0, 4, by norm_num, ⟨4, by norm_num⟩, Or.inr (Or.inl ⟨0, by norm_num⟩)⟩
  · exact ⟨0, 0, 0, 11, by norm_num, ⟨0, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨1, 0, 0, 11, by norm_num, ⟨1, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨11, 0, 1, 1, by norm_num, ⟨4, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨1, 1, 1, 11, by norm_num, ⟨3, by norm_num⟩, Or.inl ⟨1, by norm_num⟩⟩
  · exact ⟨10, 0, 3, 4, by norm_num, ⟨5, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨11, 0, 1, 2, by norm_num, ⟨4, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨3, 1, 6, 9, by norm_num, ⟨6, by norm_num⟩, Or.inl ⟨1, by norm_num⟩⟩
  · exact ⟨0, 8, 8, 0, by norm_num, ⟨8, by norm_num⟩, Or.inr (Or.inr ⟨0, by norm_num⟩)⟩
  · exact ⟨10, 2, 0, 5, by norm_num, ⟨4, by norm_num⟩, Or.inr (Or.inl ⟨0, by norm_num⟩)⟩
  · exact ⟨9, 0, 0, 7, by norm_num, ⟨3, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨11, 0, 1, 3, by norm_num, ⟨4, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨1, 1, 9, 7, by norm_num, ⟨7, by norm_num⟩, Or.inl ⟨1, by norm_num⟩⟩
  · exact ⟨4, 0, 9, 6, by norm_num, ⟨7, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨10, 0, 3, 5, by norm_num, ⟨5, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨3, 1, 2, 11, by norm_num, ⟨4, by norm_num⟩, Or.inl ⟨1, by norm_num⟩⟩
  · exact ⟨6, 0, 6, 8, by norm_num, ⟨6, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨4, 0, 0, 11, by norm_num, ⟨2, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨11, 0, 1, 4, by norm_num, ⟨4, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨8, 1, 5, 7, by norm_num, ⟨6, by norm_num⟩, Or.inl ⟨1, by norm_num⟩⟩
  · exact ⟨6, 0, 2, 10, by norm_num, ⟨4, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨5, 0, 4, 10, by norm_num, ⟨5, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨2, 1, 4, 11, by norm_num, ⟨5, by norm_num⟩, Or.inl ⟨1, by norm_num⟩⟩
  · exact ⟨1, 6, 9, 5, by norm_num, ⟨8, by norm_num⟩, Or.inr (Or.inl ⟨3, by norm_num⟩)⟩
  · exact ⟨0, 0, 0, 12, by norm_num, ⟨0, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨9, 0, 0, 8, by norm_num, ⟨3, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨11, 0, 5, 0, by norm_num, ⟨6, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨11, 0, 1, 5, by norm_num, ⟨4, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨4, 4, 4, 10, by norm_num, ⟨6, by norm_num⟩, Or.inl ⟨2, by norm_num⟩⟩
  · exact ⟨9, 0, 8, 2, by norm_num, ⟨7, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨11, 0, 5, 2, by norm_num, ⟨6, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨5, 2, 1, 11, by norm_num, ⟨4, by norm_num⟩, Or.inr (Or.inl ⟨1, by norm_num⟩)⟩
  · exact ⟨6, 6, 8, 4, by norm_num, ⟨8, by norm_num⟩, Or.inr (Or.inr ⟨2, by norm_num⟩)⟩
  · exact ⟨6, 0, 6, 9, by norm_num, ⟨6, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨1, 0, 3, 12, by norm_num, ⟨4, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨11, 0, 5, 3, by norm_num, ⟨6, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨10, 2, 4, 6, by norm_num, ⟨6, by norm_num⟩, Or.inr (Or.inl ⟨2, by norm_num⟩)⟩
  · exact ⟨3, 2, 0, 12, by norm_num, ⟨3, by norm_num⟩, Or.inr (Or.inl ⟨0, by norm_num⟩)⟩
  · exact ⟨11, 0, 1, 6, by norm_num, ⟨4, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨7, 1, 3, 10, by norm_num, ⟨5, by norm_num⟩, Or.inl ⟨1, by norm_num⟩⟩
  · exact ⟨4, 0, 0, 12, by norm_num, ⟨2, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨4, 0, 1, 12, by norm_num, ⟨3, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨9, 0, 0, 9, by norm_num, ⟨3, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨12, 3, 3, 1, by norm_num, ⟨6, by norm_num⟩, Or.inr (Or.inr ⟨1, by norm_num⟩)⟩
  · exact ⟨4, 0, 12, 2, by norm_num, ⟨8, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨12, 1, 2, 4, by norm_num, ⟨5, by norm_num⟩, Or.inl ⟨1, by norm_num⟩⟩
  · exact ⟨8, 1, 1, 10, by norm_num, ⟨4, by norm_num⟩, Or.inl ⟨1, by norm_num⟩⟩
  · exact ⟨3, 1, 6, 11, by norm_num, ⟨6, by norm_num⟩, Or.inl ⟨1, by norm_num⟩⟩
  · exact ⟨10, 2, 0, 8, by norm_num, ⟨4, by norm_num⟩, Or.inr (Or.inl ⟨0, by norm_num⟩)⟩
  · exact ⟨0, 0, 0, 13, by norm_num, ⟨0, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨1, 0, 0, 13, by norm_num, ⟨1, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨11, 0, 1, 7, by norm_num, ⟨4, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨6, 0, 6, 10, by norm_num, ⟨6, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨10, 0, 3, 8, by norm_num, ⟨5, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨13, 1, 0, 2, by norm_num, ⟨4, by norm_num⟩, Or.inl ⟨1, by norm_num⟩⟩
  · exact ⟨11, 1, 7, 2, by norm_num, ⟨7, by norm_num⟩, Or.inl ⟨1, by norm_num⟩⟩
  · exact ⟨4, 0, 12, 4, by norm_num, ⟨8, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨11, 6, 4, 2, by norm_num, ⟨7, by norm_num⟩, Or.inr (Or.inl ⟨2, by norm_num⟩)⟩
  · exact ⟨4, 0, 9, 9, by norm_num, ⟨7, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨1, 0, 3, 13, by norm_num, ⟨4, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨7, 1, 3, 11, by norm_num, ⟨5, by norm_num⟩, Or.inl ⟨1, by norm_num⟩⟩
  · exact ⟨9, 0, 0, 10, by norm_num, ⟨3, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨11, 0, 5, 6, by norm_num, ⟨6, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨3, 1, 2, 13, by norm_num, ⟨4, by norm_num⟩, Or.inl ⟨1, by norm_num⟩⟩
  · exact ⟨6, 0, 2, 12, by norm_num, ⟨4, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨4, 0, 0, 13, by norm_num, ⟨2, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨11, 0, 1, 8, by norm_num, ⟨4, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨8, 1, 1, 11, by norm_num, ⟨4, by norm_num⟩, Or.inl ⟨1, by norm_num⟩⟩
  · exact ⟨7, 9, 3, 7, by norm_num, ⟨7, by norm_num⟩, Or.inl ⟨3, by norm_num⟩⟩
  · exact ⟨13, 4, 0, 2, by norm_num, ⟨5, by norm_num⟩, Or.inl ⟨2, by norm_num⟩⟩
  · exact ⟨10, 0, 3, 9, by norm_num, ⟨5, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨10, 3, 9, 1, by norm_num, ⟨8, by norm_num⟩, Or.inr (Or.inl ⟨3, by norm_num⟩)⟩
  · exact ⟨4, 4, 4, 12, by norm_num, ⟨6, by norm_num⟩, Or.inl ⟨2, by norm_num⟩⟩
  · exact ⟨6, 0, 6, 11, by norm_num, ⟨6, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨0, 0, 5, 13, by norm_num, ⟨5, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨11, 0, 5, 7, by norm_num, ⟨6, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨0, 0, 0, 14, by norm_num, ⟨0, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨1, 0, 0, 14, by norm_num, ⟨1, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
  · exact ⟨1, 1, 0, 14, by norm_num, ⟨2, by norm_num⟩, Or.inl ⟨1, by norm_num⟩⟩
  · exact ⟨1, 1, 1, 14, by norm_num, ⟨3, by norm_num⟩, Or.inl ⟨1, by norm_num⟩⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a282542.main := by
  intro h1 h2 n
  rcases Nat.lt_or_ge n 200 with hn | hn
  · exact small n hn
  · rcases Nat.even_or_odd n with he | ho
    · exact h1 n hn he
    · exact h2 n hn ho

end OMA.R_oeis_a282542_R1
