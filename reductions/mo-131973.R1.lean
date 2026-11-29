import OMAStatements.S_mo_131973

/-!
# Reduction R1 for mo-131973

The right-to-left direction is a kernel computation for `p = 17` and `p = 19`.
The left-to-right direction is split at `500`: `H1` is the finite range `p < 500`,
`H2` says no prime `p ≥ 500` divides `∑ k ∈ Ico 1 p, k ^ k`.
-/

namespace OMA.R_mo_131973_R1

/-- Below `500`, only `17` and `19` divide the sum. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p < 500 → p ∣ ∑ k ∈ Finset.Ico 1 p, k ^ k → p = 17 ∨ p = 19

/-- No prime `p ≥ 500` divides the sum. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 500 ≤ p → ¬ p ∣ ∑ k ∈ Finset.Ico 1 p, k ^ k

theorem main : H1 → H2 → type_of% @OMA.S_mo_131973.main := by
  intro h1 h2 p hp
  constructor
  · intro hd
    by_cases hlt : p < 500
    · exact h1 p hp hlt hd
    · exact absurd hd (h2 p hp (by omega))
  · rintro (rfl | rfl)
    · decide +kernel
    · decide +kernel

end OMA.R_mo_131973_R1
