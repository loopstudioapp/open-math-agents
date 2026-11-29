import OMAStatements.S_oeis_a279756
import Mathlib

-- Reduction oeis-a279756.R1 of A279756: every prime q has a prime p with q ≤ p < q^2 and p ≡ 2 (mod q)
-- Credit: @loopstudioapp
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
The cases `q ≤ 1000` are settled here by explicit witnesses (the prime `p`, found by a computer search
and checked by `norm_num`). What remains is split into two hypotheses.
-/

namespace OMA.R_oeis_a279756_R1

/-- `q > 1000` with `q % 4 = 1`. -/
def H1 : Prop :=
  ∀ q : ℕ, Nat.Prime q → 1000 < q → q % 4 = 1 →
    ∃ p : ℕ, Nat.Prime p ∧ q ≤ p ∧ p ≡ 2 [MOD q] ∧ p < q ^ 2

/-- `q > 1000` with `q % 4 = 3`. -/
def H2 : Prop :=
  ∀ q : ℕ, Nat.Prime q → 1000 < q → q % 4 = 3 →
    ∃ p : ℕ, Nat.Prime p ∧ q ≤ p ∧ p ≡ 2 [MOD q] ∧ p < q ^ 2

/-- Every `q ≤ 1000`, by explicit witnesses. -/
theorem small : ∀ q : ℕ, Nat.Prime q → q ≤ 1000 →
    ∃ p : ℕ, Nat.Prime p ∧ q ≤ p ∧ p ≡ 2 [MOD q] ∧ p < q ^ 2 := by
  intro q hp hs
  interval_cases q
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, by norm_num [Nat.ModEq]⟩
  · exact ⟨5, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · exact ⟨7, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · exact ⟨23, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨13, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · exact ⟨41, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨19, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · exact ⟨59, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨71, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨31, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · exact ⟨157, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨113, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨43, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · exact ⟨131, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨331, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨373, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨61, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · exact ⟨307, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨337, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨73, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · exact ⟨367, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨239, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨251, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨269, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨293, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨103, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · exact ⟨311, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨109, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · exact ⟨547, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨1019, by norm_num [Nat.ModEq]⟩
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
  · exact ⟨383, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨919, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨139, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · exact ⟨419, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨151, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · exact ⟨757, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨787, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨491, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨503, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨521, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨181, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · exact ⟨907, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨193, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · exact ⟨967, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨199, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · exact ⟨599, by norm_num [Nat.ModEq]⟩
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
  · exact ⟨1901, by norm_num [Nat.ModEq]⟩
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
  · exact ⟨1117, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨229, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · exact ⟨2063, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨701, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨241, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · exact ⟨3617, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨1759, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨773, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3947, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨271, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · exact ⟨2441, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3049, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨283, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · exact ⟨2549, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨881, by norm_num [Nat.ModEq]⟩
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
  · exact ⟨6449, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨313, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · exact ⟨941, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨953, by norm_num [Nat.ModEq]⟩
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
  · exact ⟨1657, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨1013, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨349, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · exact ⟨1049, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨1061, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨5387, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨1103, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨1867, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3413, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨1151, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨5059, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨1193, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨7621, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨1229, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨421, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · exact ⟨6317, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨433, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · exact ⟨1301, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨1319, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3989, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨5839, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨1373, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨463, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · exact ⟨6947, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3271, by norm_num [Nat.ModEq]⟩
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
  · exact ⟨1439, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2437, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨4421, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨1499, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨1511, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨4583, by norm_num [Nat.ModEq]⟩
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
  · exact ⟨523, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · exact ⟨1571, by norm_num [Nat.ModEq]⟩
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
  · exact ⟨2707, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨11489, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨7243, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3943, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨571, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · exact ⟨2857, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨1733, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨4111, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨4153, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨601, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · exact ⟨16229, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨1823, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3067, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨619, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · exact ⟨5573, by norm_num [Nat.ModEq]⟩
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
  · exact ⟨9467, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨643, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · exact ⟨1931, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨17471, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨5879, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨661, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · exact ⟨3307, by norm_num [Nat.ModEq]⟩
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
  · exact ⟨11443, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨8803, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨4783, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3457, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨4909, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2129, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨6473, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3637, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨6599, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3697, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨6689, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨6761, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2273, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨14461, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2309, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨5413, by norm_num [Nat.ModEq]⟩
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
  · exact ⟨11807, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2393, by norm_num [Nat.ModEq]⟩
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
  · exact ⟨811, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · exact ⟨4057, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨823, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · exact ⟨12347, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨829, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · exact ⟨12437, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨10909, by norm_num [Nat.ModEq]⟩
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
  · exact ⟨14503, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨859, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · exact ⟨2579, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2591, by norm_num [Nat.ModEq]⟩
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
  · exact ⟨2633, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨883, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · exact ⟨7949, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2663, by norm_num [Nat.ModEq]⟩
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
  · exact ⟨37189, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨6379, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨4597, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2789, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨14057, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨17881, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2843, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2861, by norm_num [Nat.ModEq]⟩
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
  · exact ⟨2903, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨8741, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨6841, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨6883, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨4957, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨4987, by norm_num [Nat.ModEq]⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a279756.main := by
  intro h1 h2 q hp
  rcases Nat.lt_or_ge 1000 q with hl | hs
  · rcases Nat.Prime.eq_two_or_odd hp with h2' | hodd
    · omega
    · rcases (show q % 4 = 1 ∨ q % 4 = 3 by omega) with hc | hc
      · exact h1 q hp hl hc
      · exact h2 q hp hl hc
  · exact small q hp hs

end OMA.R_oeis_a279756_R1
