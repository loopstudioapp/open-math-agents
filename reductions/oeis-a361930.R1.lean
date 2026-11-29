import OMAStatements.S_oeis_a361930
import Mathlib

-- Reduction oeis-a361930.R1 of A361930: for every prime P ≥ 5, P^4 = p + q^2 + r^3 with p, q, r prime
-- Credit: @loopstudioapp
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
The cases `P ≤ 60` are settled here by explicit witnesses (the triple `(p, q, r)`, found by a computer search
and checked by `norm_num`). What remains is split into two hypotheses.
-/

namespace OMA.R_oeis_a361930_R1

/-- `P > 60` with `P % 4 = 1`. -/
def H1 : Prop :=
  ∀ P : ℕ, P.Prime → 5 ≤ P → 60 < P → P % 4 = 1 →
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q ^ 2 + r ^ 3 = P ^ 4

/-- `P > 60` with `P % 4 = 3`. -/
def H2 : Prop :=
  ∀ P : ℕ, P.Prime → 5 ≤ P → 60 < P → P % 4 = 3 →
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q ^ 2 + r ^ 3 = P ^ 4

/-- Every `P ≤ 60`, by explicit witnesses. -/
theorem small : ∀ P : ℕ, P.Prime → 5 ≤ P → P ≤ 60 →
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q ^ 2 + r ^ 3 = P ^ 4 := by
  intro P hp hlo hs
  interval_cases P
  · exact ⟨613, 2, 2, by norm_num⟩
  · norm_num at hp
  · exact ⟨2389, 2, 2, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨14629, 2, 2, by norm_num⟩
  · norm_num at hp
  · exact ⟨28549, 2, 2, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨83227, 13, 5, by norm_num⟩
  · norm_num at hp
  · exact ⟨130171, 5, 5, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨279707, 3, 5, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨707131, 5, 5, by norm_num⟩
  · norm_num at hp
  · exact ⟨923509, 2, 2, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨1873867, 13, 5, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2825749, 2, 2, by norm_num⟩
  · norm_num at hp
  · exact ⟨3418627, 7, 5, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨4879669, 2, 2, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨7890347, 3, 5, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨12116707, 23, 5, by norm_num⟩
  · norm_num at hp

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a361930.main := by
  intro h1 h2 P hp hlo
  rcases Nat.lt_or_ge 60 P with hl | hs
  · rcases Nat.Prime.eq_two_or_odd hp with h2' | hodd
    · omega
    · rcases (show P % 4 = 1 ∨ P % 4 = 3 by omega) with hc | hc
      · exact h1 P hp hlo hl hc
      · exact h2 P hp hlo hl hc
  · exact small P hp hlo hs

end OMA.R_oeis_a361930_R1
