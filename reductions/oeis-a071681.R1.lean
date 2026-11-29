import OMAStatements.S_oeis_a071681

-- Reduction oeis-a071681.R1 of A071681: every prime p > 3 is the mean of two other primes.
-- Credit: @loopstudioapp
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Finite range and tail for A071681
Credit: @loopstudioapp

With `p = prime n`, `0 < a n` says that some prime `q < p` has `2 * p - q` prime. For `n > 2`
the prime `p` is at least `5`. H1 is the finite range `p < 10000` (checked by computation in
its own step), H2 is the open tail `p ≥ 10000`.
-/

namespace OMA.R_oeis_a071681_R1

/-- The finite range `5 ≤ p < 10000`. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 5 ≤ p → p < 10000 → ∃ q : ℕ, q < p ∧ q.Prime ∧ (2 * p - q).Prime

/-- The open tail `p ≥ 10000`. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 10000 ≤ p → ∃ q : ℕ, q < p ∧ q.Prime ∧ (2 * p - q).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a071681.main := by
  intro h1 h2 n hn
  have hp : (OMA.S_oeis_a071681.prime n).Prime := Nat.prime_nth_prime _
  have h5 : 5 ≤ OMA.S_oeis_a071681.prime n := by
    unfold OMA.S_oeis_a071681.prime
    rw [← Nat.nth_prime_two_eq_five]
    exact (Nat.nth_strictMono Nat.infinite_setOf_prime).monotone (by omega)
  obtain ⟨q, hq, hqp, h2q⟩ : ∃ q : ℕ, q < OMA.S_oeis_a071681.prime n ∧ q.Prime ∧
      (2 * OMA.S_oeis_a071681.prime n - q).Prime := by
    rcases lt_or_ge (OMA.S_oeis_a071681.prime n) 10000 with h | h
    · exact h1 _ hp h5 h
    · exact h2 _ hp h
  unfold OMA.S_oeis_a071681.a
  apply Finset.card_pos.mpr
  exact ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hq, hqp, h2q⟩⟩

end OMA.R_oeis_a071681_R1
