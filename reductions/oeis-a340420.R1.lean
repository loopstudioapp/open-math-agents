import OMAStatements.S_oeis_a340420

/-!
Reduction oeis-a340420.R1 of A340420 (halve if even, 3m+1 if odd prime, else m-1).

Every start drops below itself within at most four steps except one family. Even m goes to
m/2 and odd composite m goes to m-1. An odd prime p = 1 (mod 4) goes p, 3p+1, (3p+1)/2,
(3p+1)/4 < p. An odd prime p = 3 (mod 4) goes to 3p+1 and then to the odd number
q = (3p+1)/2; if q is composite the orbit continues q-1, (3p-1)/4 < p. Strong induction
therefore leaves only primes p = 3 (mod 4) for which (3p+1)/2 is also prime, split by p mod 8
into H1 (p = 3 mod 8) and H2 (p = 7 mod 8).

Credit: @loopstudioapp
-/

namespace OMA.R_oeis_a340420_R1

open OMA.S_oeis_a340420

/-- Primes p = 3 (mod 8) with (3p+1)/2 prime. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → p % 8 = 3 → ((3 * p + 1) / 2).Prime →
  ∃ k : ℕ, step^[k] p = 1

/-- Primes p = 7 (mod 8) with (3p+1)/2 prime. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → p % 8 = 7 → ((3 * p + 1) / 2).Prime →
  ∃ k : ℕ, step^[k] p = 1

lemma step_even {m : ℕ} (h : m % 2 = 0) : step m = m / 2 := by
  simp [step, h]

lemma step_prime {m : ℕ} (h : m % 2 = 1) (hp : m.Prime) : step m = 3 * m + 1 := by
  simp [step, h, hp]

lemma step_comp {m : ℕ} (h : m % 2 = 1) (hp : ¬ m.Prime) : step m = m - 1 := by
  simp [step, h, hp]

lemma of_iter {x y j : ℕ} (e : step^[j] x = y) (h : ∃ k : ℕ, step^[k] y = 1) :
    ∃ k : ℕ, step^[k] x = 1 := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k + j, by rw [Function.iterate_add_apply, e]; exact hk⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a340420.main := by
  intro h1 h2 n
  induction n using Nat.strong_induction_on with
  | _ x ih =>
    intro hx
    rcases (show x = 1 ∨ 2 ≤ x by omega) with rfl | hx2
    · exact ⟨0, rfl⟩
    rcases (show x % 2 = 0 ∨ x % 2 = 1 by omega) with he | ho
    · exact of_iter (j := 1) (by simp only [Function.iterate_one]; exact step_even he)
        (ih (x / 2) (by omega) (by omega))
    by_cases hp : x.Prime
    · rcases (show x % 4 = 1 ∨ x % 4 = 3 by omega) with h4 | h4
      · have e : step^[3] x = (3 * x + 1) / 4 := by
          simp only [Function.iterate_succ_apply', Function.iterate_zero, id]
          rw [step_prime ho hp, step_even (m := 3 * x + 1) (by omega),
            step_even (m := (3 * x + 1) / 2) (by omega)]
          omega
        exact of_iter e (ih _ (by omega) (by omega))
      · by_cases hq : ((3 * x + 1) / 2).Prime
        · rcases (show x % 8 = 3 ∨ x % 8 = 7 by omega) with h8 | h8
          · exact h1 x hp h8 hq
          · exact h2 x hp h8 hq
        · have e : step^[4] x = (3 * x - 1) / 4 := by
            simp only [Function.iterate_succ_apply', Function.iterate_zero, id]
            rw [step_prime ho hp, step_even (m := 3 * x + 1) (by omega),
              step_comp (m := (3 * x + 1) / 2) (by omega) hq,
              step_even (m := (3 * x + 1) / 2 - 1) (by omega)]
            omega
          exact of_iter e (ih _ (by omega) (by omega))
    · exact of_iter (j := 1) (by simp only [Function.iterate_one]; exact step_comp ho hp)
        (ih (x - 1) (by omega) (by omega))

end OMA.R_oeis_a340420_R1
