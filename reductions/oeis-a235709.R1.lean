import OMAStatements.S_oeis_a235709

-- Reduction oeis-a235709.R1 of A235709: for every prime p > 7 there is a prime q < p with 2^q - 1 a quadratic residue mod p
-- Credit: @loopstudioapp
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
The primes `7 < p ≤ 400` are settled here by explicit pairs `(q, x)` with `x ^ 2 ≡ 2 ^ q - 1 (mod p)`
(found by a computer search, checked by `norm_num`). The remaining primes are split by `p % 4`.
-/

namespace OMA.R_oeis_a235709_R1

open OMA.S_oeis_a235709

/-- Primes `p > 400` with `p ≡ 1 (mod 4)`. -/
def H1 : Prop :=
  ∀ p : ℕ, Nat.Prime p → 400 < p → p % 4 = 1 →
    ∃ q : ℕ, Nat.Prime q ∧ q < p ∧ IsQuadraticResidue (2 ^ q - 1) p

/-- Primes `p > 400` with `p ≡ 3 (mod 4)`. -/
def H2 : Prop :=
  ∀ p : ℕ, Nat.Prime p → 400 < p → p % 4 = 3 →
    ∃ q : ℕ, Nat.Prime q ∧ q < p ∧ IsQuadraticResidue (2 ^ q - 1) p

/-- Every prime `7 < p ≤ 400`, by explicit witnesses. -/
theorem small : ∀ p : ℕ, Nat.Prime p → 7 < p → p ≤ 400 →
    ∃ q : ℕ, Nat.Prime q ∧ q < p ∧ IsQuadraticResidue (2 ^ q - 1) p := by
  intro p hp h0 h1
  interval_cases p
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, by norm_num, by norm_num, by norm_num, 5, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · exact ⟨2, by norm_num, by norm_num, by norm_num, 4, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨7, by norm_num, by norm_num, by norm_num, 5, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · exact ⟨3, by norm_num, by norm_num, by norm_num, 8, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, by norm_num, by norm_num, by norm_num, 7, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3, by norm_num, by norm_num, by norm_num, 6, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · exact ⟨3, by norm_num, by norm_num, by norm_num, 10, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, by norm_num, by norm_num, by norm_num, 15, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨5, by norm_num, by norm_num, by norm_num, 20, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · exact ⟨5, by norm_num, by norm_num, by norm_num, 17, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, by norm_num, by norm_num, by norm_num, 12, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3, by norm_num, by norm_num, by norm_num, 22, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, by norm_num, by norm_num, by norm_num, 11, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · exact ⟨2, by norm_num, by norm_num, by norm_num, 8, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨7, by norm_num, by norm_num, by norm_num, 23, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, by norm_num, by norm_num, by norm_num, 28, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · exact ⟨2, by norm_num, by norm_num, by norm_num, 21, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨5, by norm_num, by norm_num, by norm_num, 30, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, by norm_num, by norm_num, by norm_num, 13, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨23, by norm_num, by norm_num, by norm_num, 1, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, by norm_num, by norm_num, by norm_num, 10, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨5, by norm_num, by norm_num, by norm_num, 43, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · exact ⟨3, by norm_num, by norm_num, by norm_num, 25, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, by norm_num, by norm_num, by norm_num, 18, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · exact ⟨2, by norm_num, by norm_num, by norm_num, 49, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3, by norm_num, by norm_num, by norm_num, 32, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨5, by norm_num, by norm_num, by norm_num, 44, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, by norm_num, by norm_num, by norm_num, 38, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3, by norm_num, by norm_num, by norm_num, 12, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · exact ⟨3, by norm_num, by norm_num, by norm_num, 29, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3, by norm_num, by norm_num, by norm_num, 56, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · exact ⟨5, by norm_num, by norm_num, by norm_num, 22, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, by norm_num, by norm_num, by norm_num, 72, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨11, by norm_num, by norm_num, by norm_num, 55, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, by norm_num, by norm_num, by norm_num, 62, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨5, by norm_num, by norm_num, by norm_num, 66, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, by norm_num, by norm_num, by norm_num, 19, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · exact ⟨2, by norm_num, by norm_num, by norm_num, 33, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, by norm_num, by norm_num, by norm_num, 24, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · exact ⟨2, by norm_num, by norm_num, by norm_num, 14, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3, by norm_num, by norm_num, by norm_num, 91, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · exact ⟨3, by norm_num, by norm_num, by norm_num, 87, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨11, by norm_num, by norm_num, by norm_num, 88, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3, by norm_num, by norm_num, by norm_num, 26, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, by norm_num, by norm_num, by norm_num, 50, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · exact ⟨2, by norm_num, by norm_num, by norm_num, 71, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3, by norm_num, by norm_num, by norm_num, 70, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, by norm_num, by norm_num, by norm_num, 106, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · exact ⟨2, by norm_num, by norm_num, by norm_num, 56, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, by norm_num, by norm_num, by norm_num, 76, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨5, by norm_num, by norm_num, by norm_num, 51, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, by norm_num, by norm_num, by norm_num, 23, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨7, by norm_num, by norm_num, by norm_num, 76, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · exact ⟨3, by norm_num, by norm_num, by norm_num, 121, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, by norm_num, by norm_num, by norm_num, 130, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3, by norm_num, by norm_num, by norm_num, 102, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · exact ⟨3, by norm_num, by norm_num, by norm_num, 63, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨5, by norm_num, by norm_num, by norm_num, 18, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3, by norm_num, by norm_num, by norm_num, 43, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, by norm_num, by norm_num, by norm_num, 25, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · exact ⟨2, by norm_num, by norm_num, by norm_num, 83, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3, by norm_num, by norm_num, by norm_num, 18, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨5, by norm_num, by norm_num, by norm_num, 32, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, by norm_num, by norm_num, by norm_num, 45, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, by norm_num, by norm_num, by norm_num, 95, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · exact ⟨2, by norm_num, by norm_num, by norm_num, 165, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨7, by norm_num, by norm_num, by norm_num, 132, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, by norm_num, by norm_num, by norm_num, 163, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3, by norm_num, by norm_num, by norm_num, 47, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, by norm_num, by norm_num, by norm_num, 131, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨7, by norm_num, by norm_num, by norm_num, 49, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, by norm_num, by norm_num, by norm_num, 159, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3, by norm_num, by norm_num, by norm_num, 120, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, by norm_num, by norm_num, by norm_num, 20, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a235709.main := by
  intro h1 h2 p hp h7
  rcases Nat.lt_or_ge 400 p with hl | hs
  · rcases hp.eq_two_or_odd with h2' | hodd
    · omega
    · rcases (show p % 4 = 1 ∨ p % 4 = 3 by omega) with h | h
      · exact h1 p hp hl h
      · exact h2 p hp hl h
  · exact small p hp h7 hs

end OMA.R_oeis_a235709_R1
