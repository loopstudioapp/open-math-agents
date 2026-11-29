import OMAStatements.S_oeis_a278741
import Mathlib

/-!
Reduction oeis-a278741.R1 of A278741 (odd primes p with tau(p - 1) prime have sigma(p - 1)
prime).

Structure, proved below.  tau(n) is the product of e + 1 over the prime powers p^e of n, so
tau(n) prime forces n to be a prime power; n = p - 1 is even, so p - 1 = 2^e and tau = e + 1.
Since p = 2^e + 1 is prime, e = 2^m (Fermat), and since e + 1 = 2^m + 1 is prime, either m = 0
(p = 3) or m = 2^j.  Then p = F(2^j) and e + 1 = F(j) are both Fermat primes and
sigma(p - 1) = 2^(F(j)) - 1.  The cases j = 0, 1, 2 give 7, 31 and 131071, which are prime.
What is left is j at least 3: H1 for 3 <= j <= 32 (known to be vacuous: F(8) and F(16) are
composite, and F(j) is composite for 5 <= j <= 32, by known factors and, for j = 20 and 24,
by Pepin's test), and H2 for j >= 33, the open tail (F(33) is not known to be composite).
-/

namespace OMA.R_oeis_a278741_R1

open OMA.S_oeis_a278741

/-- The cases 3 <= j <= 32 (vacuous by known factors of Fermat numbers). -/
def H1 : Prop := ∀ j : ℕ, 3 ≤ j → j ≤ 32 → (2 ^ (2 ^ j) + 1).Prime →
  (2 ^ (2 ^ (2 ^ j)) + 1).Prime → (2 ^ (2 ^ (2 ^ j) + 1) - 1).Prime

/-- The open tail j >= 33. -/
def H2 : Prop := ∀ j : ℕ, 33 ≤ j → (2 ^ (2 ^ j) + 1).Prime →
  (2 ^ (2 ^ (2 ^ j)) + 1).Prime → (2 ^ (2 ^ (2 ^ j) + 1) - 1).Prime

lemma two_pow_of_tau_prime (n : ℕ) (hn : n ≠ 0) (he : 2 ∣ n)
    (ht : (n.divisors.card).Prime) : ∃ e : ℕ, n = 2 ^ e := by
  have h2 : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, he, hn⟩
  rw [Nat.card_divisors hn, ← Finset.mul_prod_erase _ _ h2] at ht
  have hA : 2 ≤ n.factorization 2 + 1 := by
    have := (Nat.Prime.factorization_pos_of_dvd Nat.prime_two hn he)
    omega
  have hB : ∏ x ∈ n.primeFactors.erase 2, (n.factorization x + 1) = 1 := by
    rcases Nat.prime_mul_iff.mp ht with ⟨_, h⟩ | ⟨_, h⟩
    · exact h
    · omega
  refine ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd hn ?_⟩
  intro d hd hdn
  by_contra hne
  have hmem : d ∈ n.primeFactors.erase 2 :=
    Finset.mem_erase.mpr ⟨hne, Nat.mem_primeFactors.mpr ⟨hd, hdn, hn⟩⟩
  have hdv := Finset.dvd_prod_of_mem (fun x => n.factorization x + 1) hmem
  rw [hB] at hdv
  have := Nat.le_of_dvd one_pos hdv
  have := hd.factorization_pos_of_dvd hn hdn
  omega

lemma tau_two_pow (e : ℕ) : tau (2 ^ e) = e + 1 := by
  unfold tau
  rw [Nat.divisors_prime_pow Nat.prime_two, Finset.card_map, Finset.card_range]

lemma sigma_two_pow (e : ℕ) : sigma (2 ^ e) = 2 ^ (e + 1) - 1 := by
  unfold sigma
  rw [Nat.sum_divisors_prime_pow Nat.prime_two, Nat.geomSum_eq (le_refl 2)]
  simp

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a278741.main := by
  intro h1 h2 p hp hodd ht
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    have : p ≠ 2 := by rintro rfl; norm_num at hodd
    omega
  have h2d : 2 ∣ p - 1 := by
    obtain ⟨k, hk⟩ := hodd
    exact ⟨k, by omega⟩
  obtain ⟨e, hpe⟩ := two_pow_of_tau_prime (p - 1) (by omega) h2d ht
  have hpe' : p = 2 ^ e + 1 := by omega
  rw [hpe, tau_two_pow] at ht
  rw [hpe, sigma_two_pow]
  have he0 : e ≠ 0 := by rintro h; rw [h] at ht; norm_num at ht
  obtain ⟨m, hm⟩ := Nat.pow_of_pow_add_prime (by norm_num) he0 (hpe' ▸ hp)
  rw [hm] at ht ⊢
  rw [hm] at hpe'
  by_cases hm0 : m = 0
  · subst hm0; norm_num
  obtain ⟨j, hj⟩ := Nat.pow_of_pow_add_prime (by norm_num) hm0 ht
  rw [hj] at ht hpe' ⊢
  have hpF : (2 ^ (2 ^ (2 ^ j)) + 1).Prime := hpe' ▸ hp
  rcases Nat.lt_or_ge j 3 with hlt | hge
  · interval_cases j <;> norm_num
  · rcases Nat.lt_or_ge j 33 with hlt | hge2
    · exact h1 j hge (by omega) ht hpF
    · exact h2 j hge2 ht hpF

end OMA.R_oeis_a278741_R1
