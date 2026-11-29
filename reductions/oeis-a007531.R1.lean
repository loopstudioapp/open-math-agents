import OMAStatements.S_oeis_a007531

/-!
# Reduction R1 for oeis-a007531 (Pegg's conjecture)

The right-to-left direction is a direct computation (`k = 3, 4, 5, 6`).
The left-to-right direction is split at `k = 100`: `H1` is the finite range `k < 100`,
`H2` says `n ^ 3 - n` is never `k !` for `k ≥ 100`.
-/

namespace OMA.R_oeis_a007531_R1

open Nat

/-- Below `k = 100`, `n ^ 3 - n = k !` forces `n ∈ {2, 3, 5, 9}`. -/
def H1 : Prop :=
  ∀ n k : ℕ, k < 100 → n ^ 3 - n = k ! → n ∈ ({2, 3, 5, 9} : Finset ℕ)

/-- For `k ≥ 100`, `k !` is not of the form `n ^ 3 - n`. -/
def H2 : Prop :=
  ∀ n k : ℕ, 100 ≤ k → n ^ 3 - n ≠ k !

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a007531.main := by
  intro h1 h2 n
  constructor
  · rintro ⟨k, hk⟩
    by_cases hlt : k < 100
    · exact h1 n k hlt hk
    · exact absurd hk (h2 n k (by omega))
  · intro hn
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl | rfl | rfl
    · exact ⟨3, by decide⟩
    · exact ⟨4, by decide⟩
    · exact ⟨5, by decide⟩
    · exact ⟨6, by decide⟩

end OMA.R_oeis_a007531_R1
