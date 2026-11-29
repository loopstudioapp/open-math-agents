import OMAStatements.S_oeis_a242425
import Mathlib

-- Reduction oeis-a242425.R1 of A242425: every prime p > 5 has 0 < k with k^2 < p and a prime q < p with k^2 q ≡ 1 (mod p)
-- Credit: @loopstudioapp
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
The cases `p ≤ 1000` are settled here by explicit witnesses (the pair `(k, q)`, found by a computer search
and checked by `norm_num`). What remains is split into two hypotheses.
-/

namespace OMA.R_oeis_a242425_R1

/-- `p > 1000` with `p % 4 = 1`. -/
def H1 : Prop :=
  ∀ p : ℕ, Nat.Prime p → 5 < p → 1000 < p → p % 4 = 1 →
    ∃ k q : ℕ, 0 < k ∧ k ^ 2 < p ∧ Nat.Prime q ∧ q < p ∧ k ^ 2 * q ≡ 1 [MOD p]

/-- `p > 1000` with `p % 4 = 3`. -/
def H2 : Prop :=
  ∀ p : ℕ, Nat.Prime p → 5 < p → 1000 < p → p % 4 = 3 →
    ∃ k q : ℕ, 0 < k ∧ k ^ 2 < p ∧ Nat.Prime q ∧ q < p ∧ k ^ 2 * q ≡ 1 [MOD p]

/-- Every `p ≤ 1000`, by explicit witnesses. -/
theorem small : ∀ p : ℕ, Nat.Prime p → 5 < p → p ≤ 1000 →
    ∃ k q : ℕ, 0 < k ∧ k ^ 2 < p ∧ Nat.Prime q ∧ q < p ∧ k ^ 2 * q ≡ 1 [MOD p] := by
  intro p hp hlo hs
  interval_cases p
  · norm_num at hp
  · exact ⟨2, 2, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, 3, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · exact ⟨3, 3, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, 13, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · exact ⟨2, 5, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨4, 13, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3, 13, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · exact ⟨3, 7, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨4, 7, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, 31, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · exact ⟨2, 11, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨4, 3, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨5, 17, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨6, 41, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · exact ⟨7, 5, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, 17, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨6, 2, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · exact ⟨6, 71, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨4, 5, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3, 37, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, 67, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, 73, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨4, 19, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · exact ⟨3, 23, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨6, 3, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · exact ⟨3, 97, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨8, 83, by norm_num [Nat.ModEq]⟩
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
  · exact ⟨3, 113, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨4, 41, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, 103, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · exact ⟨3, 31, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨6, 29, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · exact ⟨7, 37, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨10, 11, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, 41, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨8, 107, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨6, 149, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨5, 43, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · exact ⟨5, 29, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨5, 107, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · exact ⟨3, 43, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨4, 37, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · exact ⟨10, 2, by norm_num [Nat.ModEq]⟩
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
  · exact ⟨2, 53, by norm_num [Nat.ModEq]⟩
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
  · exact ⟨6, 31, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3, 101, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · exact ⟨4, 43, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨10, 7, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨15, 17, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · exact ⟨2, 181, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨5, 241, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, 193, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨8, 37, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨7, 11, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · exact ⟨3, 241, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨8, 13, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, 211, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · exact ⟨2, 71, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨5, 211, by norm_num [Nat.ModEq]⟩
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
  · exact ⟨12, 113, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨8, 277, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · exact ⟨4, 137, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨9, 227, by norm_num [Nat.ModEq]⟩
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
  · exact ⟨2, 83, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨6, 103, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨6, 241, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · exact ⟨6, 223, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3, 157, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨13, 17, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨4, 23, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3, 83, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3, 337, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨9, 331, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3, 173, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3, 353, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨7, 311, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, 307, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨4, 131, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · exact ⟨4, 79, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨9, 149, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · exact ⟨6, 421, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨5, 281, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3, 197, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, 337, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨9, 79, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨4, 317, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · exact ⟨3, 103, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨6, 13, by norm_num [Nat.ModEq]⟩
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
  · exact ⟨6, 173, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3, 433, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨9, 97, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨10, 5, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨4, 283, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨18, 11, by norm_num [Nat.ModEq]⟩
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
  · exact ⟨12, 199, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · exact ⟨2, 131, by norm_num [Nat.ModEq]⟩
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
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨10, 211, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, 137, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨4, 383, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨7, 23, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨9, 281, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · exact ⟨3, 127, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, 433, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨5, 47, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨6, 313, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨4, 337, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · exact ⟨4, 263, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨7, 223, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨12, 149, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, 463, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · exact ⟨4, 503, by norm_num [Nat.ModEq]⟩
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
  · exact ⟨5, 101, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨4, 601, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · exact ⟨5, 463, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨14, 307, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨4, 449, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3, 293, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · exact ⟨8, 31, by norm_num [Nat.ModEq]⟩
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
  · exact ⟨4, 631, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨4, 127, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨6, 19, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, 173, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨5, 673, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨15, 271, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨8, 191, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨4, 409, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3, 163, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨6, 349, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨10, 691, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3, 167, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3, 673, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, 571, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, 577, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨9, 439, by norm_num [Nat.ModEq]⟩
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
  · exact ⟨2, 197, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨8, 137, by norm_num [Nat.ModEq]⟩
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
  · exact ⟨2, 607, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · exact ⟨4, 659, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨8, 449, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · exact ⟨4, 463, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨5, 397, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · exact ⟨5, 199, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3, 373, by norm_num [Nat.ModEq]⟩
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
  · exact ⟨7, 383, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, 643, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · exact ⟨3, 191, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨22, 337, by norm_num [Nat.ModEq]⟩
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
  · exact ⟨5, 421, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, 661, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · exact ⟨11, 613, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨4, 499, by norm_num [Nat.ModEq]⟩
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
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, 227, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨18, 239, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨8, 359, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨5, 223, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨6, 911, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨4, 647, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3, 421, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨6, 503, by norm_num [Nat.ModEq]⟩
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
  · exact ⟨13, 103, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨18, 3, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, 733, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨10, 521, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3, 881, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨12, 907, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a242425.main := by
  intro h1 h2 p hp hlo
  rcases Nat.lt_or_ge 1000 p with hl | hs
  · rcases Nat.Prime.eq_two_or_odd hp with h2' | hodd
    · omega
    · rcases (show p % 4 = 1 ∨ p % 4 = 3 by omega) with hc | hc
      · exact h1 p hp hlo hl hc
      · exact h2 p hp hlo hl hc
  · exact small p hp hlo hs

end OMA.R_oeis_a242425_R1
