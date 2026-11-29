import OMAReductions.R_OeisA261876_conjecture_1_R1_H2_R1

-- Reduction OeisA261876.conjecture_1.R1.H2.R1.H1.R1 of the prime case of Sun's conjecture (i)
-- in A261876. Each H becomes its own step once this file is accepted.

/-!
The witness x = 2k, y = z = k gives x^2 + y^2 + z^2 + w^2 = w^2 + 6 k^2 and
(5 x^2 + 7 y^2 + 9 z^2) y z = 36 k^4, a square. So every n = w^2 + 6 k^2 with k > 0 has
a n > 0, and k = 0 is impossible when n is 7 mod 8. A prime p congruent to 7 mod 8 is 7 or
23 mod 24. Primes 7 mod 24 are represented by the principal form w^2 + 6 k^2 of discriminant -24
(a classical theorem of Euler, H1, not yet in Mathlib). The open core is the class 23 mod 24 (H2).
-/

namespace OMA.R_OeisA261876_conjecture_1_R1_H2_R1_H1_R1

open OeisA261876 OMA.R_OeisA261876_conjecture_1_R1

/-- Euler: every prime congruent to 7 modulo 24 has the form w^2 + 6 k^2. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p % 24 = 7 → ∃ w k : ℕ, p = w ^ 2 + 6 * k ^ 2

/-- The open core: conjecture (i) for every prime congruent to 23 modulo 24. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → p % 24 = 23 → 0 < a p

lemma pos_of_form {n w k : ℕ} (h : n = w ^ 2 + 6 * k ^ 2) (hn : n % 8 = 7) : 0 < a n := by
  have hk : 0 < k := by
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk
      have hw : w ^ 2 % 8 = 7 := by rw [h] at hn; simpa using hn
      have : w % 8 < 8 := Nat.mod_lt _ (by omega)
      have h8 : w ^ 2 % 8 = (w % 8) ^ 2 % 8 := Nat.pow_mod _ _ _
      interval_cases hm : w % 8 <;> omega
    · exact hk
  apply pos_of_rep (x := 2 * k) (y := k) (z := k) (w := w)
  · rw [h]
    ring
  · exact hk
  · refine ⟨6 * k ^ 2, ?_⟩
    ring

theorem main : H1 → H2 → OMA.R_OeisA261876_conjecture_1_R1_H2_R1.H1 := by
  intro h1 h2 p hp h8
  have h3 : p % 3 ≠ 0 := by
    intro h0
    have hd : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
    rcases hp.eq_one_or_self_of_dvd 3 hd with h | h
    · omega
    · omega
  by_cases h24 : p % 24 = 7
  · obtain ⟨w, k, hwk⟩ := h1 p hp h24
    exact pos_of_form hwk h8
  · exact h2 p hp (by omega)

end OMA.R_OeisA261876_conjecture_1_R1_H2_R1_H1_R1
