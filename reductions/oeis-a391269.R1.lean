import OMAStatements.S_oeis_a391269

/-!
Reduction oeis-a391269.R1 of A391269 (iterating x -> gpf(2x+1) reaches 3).

Write 2x+1 = q * c with q = gpf(2x+1). The cofactor c is odd, so either c = 1 or c is at
least 3, and then q is at most (2x+1)/3, which is below x for x at least 2. So the orbit
drops unless 2x+1 is prime, and strong induction settles every other start. When 2x+1 is
prime and x is 1 mod 3, 3 divides 2x+1, so x = 1, which maps straight to 3. The starts left
are those with 2x+1 prime, split by x mod 3: H1 (x = 0 mod 3) and H2 (x = 2 mod 3).

Credit: @loopstudioapp
-/

namespace OMA.R_oeis_a391269_R1

open OMA.S_oeis_a391269

/-- Starts x = 0 (mod 3) for which 2x+1 is prime. -/
def H1 : Prop := ∀ x : ℕ, 0 < x → x % 3 = 0 → (2 * x + 1).Prime → ∃ k : ℕ, g^[k] x = 3

/-- Starts x = 2 (mod 3) for which 2x+1 is prime. -/
def H2 : Prop := ∀ x : ℕ, 0 < x → x % 3 = 2 → (2 * x + 1).Prime → ∃ k : ℕ, g^[k] x = 3

lemma gpf_spec (m : ℕ) (hm : 2 ≤ m) : (gpf m).Prime ∧ gpf m ∣ m := by
  have hne : m.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
  obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image m.primeFactors id hne
  have hsup : gpf m = a := by
    unfold gpf
    exact le_antisymm (Finset.sup_le fun b hb => hmax b hb) (Finset.le_sup (f := id) ha)
  rw [hsup]
  have := Nat.mem_primeFactors.mp ha
  exact ⟨this.1, this.2.1⟩

lemma g_one : g 1 = 3 := by
  unfold g gpf
  rw [show (2 * 1 + 1 : ℕ) = 3 by norm_num, Nat.Prime.primeFactors Nat.prime_three]
  simp

lemma g_cases (x : ℕ) (hx : 2 ≤ x) : (2 * x + 1).Prime ∨ (1 ≤ g x ∧ g x < x) := by
  obtain ⟨hq, hdvd⟩ := gpf_spec (2 * x + 1) (by omega)
  have hg : g x = gpf (2 * x + 1) := rfl
  rw [hg]
  obtain ⟨c, hc⟩ := hdvd
  set q := gpf (2 * x + 1)
  have q2 := hq.two_le
  have hc2 : c ≠ 2 := by
    rintro rfl
    omega
  have hc0 : c ≠ 0 := by
    rintro rfl
    omega
  rcases (show c = 1 ∨ 3 ≤ c by omega) with h | h
  · left
    subst h
    rw [hc, mul_one]
    exact hq
  · right
    refine ⟨by omega, ?_⟩
    have : q * 3 ≤ q * c := Nat.mul_le_mul_left q h
    omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a391269.main := by
  intro h1 h2 n
  induction n using Nat.strong_induction_on with
  | _ x ih =>
    intro hx
    rcases (show x = 1 ∨ 2 ≤ x by omega) with rfl | hx2
    · exact ⟨1, by simp [g_one]⟩
    rcases g_cases x hx2 with hp | ⟨hlo, hlt⟩
    · rcases (show x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 by omega) with h | h | h
      · exact h1 x hx h hp
      · exfalso
        have h3 : 3 ∣ 2 * x + 1 := by omega
        have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h3
        omega
      · exact h2 x hx h hp
    · obtain ⟨k, hk⟩ := ih (g x) hlt hlo
      exact ⟨k + 1, by rw [Function.iterate_succ_apply]; exact hk⟩

end OMA.R_oeis_a391269_R1
