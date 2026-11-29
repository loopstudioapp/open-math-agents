import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H2_R1

/-!
Branch where the Fermat-type prime 274177 is a repeated prime of n. Let e be its
exponent. The product of the shifted prime powers 1 + p^(v_p(n)) is 2n, so every odd
prime factor of 274177^d + 1 divides n whenever e is an odd multiple of d.
This rules out four dyadic levels of e:
* e an odd multiple of 2: 5 divides 274177^2 + 1 and also 1 + 19, so 25 divides n,
  but primes below 2100 are simple.
* e an odd multiple of 16: 97 divides 274177^16 + 1, and 97 is excluded.
* e an odd multiple of 32: 193 divides n, it is simple, so 97 divides n.
* e an odd multiple of 64: 257 divides n, it is simple, so 43 divides n.
The four remaining levels (odd, 4, 8 and multiples of 128) are left as hypotheses.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H2_R1_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (prod_eq_two_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 (adm_ge_2100)

/-- The exponent e of 274177 is odd. Then 137089 divides n, and it must be repeated: if it were simple, 5 would divide both 1 + 137089 and 1 + 19. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) →
    223 ∣ n → padicValNat 2 n % 128 = 64 →
    274177 ∈ S →
    n.factorization 274177 % 2 = 1 → 137089 ∈ S →
    padicValNat 2 n ≤ A

/-- The exponent e of 274177 is an odd multiple of 4. Then 2617 divides n, and it must be repeated: if it were simple, 11 would divide 1 + 2617. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) →
    223 ∣ n → padicValNat 2 n % 128 = 64 →
    274177 ∈ S →
    n.factorization 274177 % 8 = 4 → 2617 ∈ S →
    padicValNat 2 n ≤ A

/-- The exponent e of 274177 is an odd multiple of 8. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) →
    223 ∣ n → padicValNat 2 n % 128 = 64 →
    274177 ∈ S →
    n.factorization 274177 % 16 = 8 →
    padicValNat 2 n ≤ A

/-- The exponent e of 274177 is divisible by 128. -/
def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) →
    223 ∣ n → padicValNat 2 n % 128 = 64 →
    274177 ∈ S →
    128 ∣ n.factorization 274177 →
    padicValNat 2 n ≤ A

lemma dvd_shift_of_class {p e d r : ℕ} (he : e % (2 * d) = d)
    (hr : r ∣ p ^ d + 1) : r ∣ 1 + p ^ e := by
  let k := e / (2 * d)
  have eqn : e = d * (2 * k + 1) := by
    calc
      e = e % (2 * d) + (2 * d) * k := (Nat.mod_add_div ..).symm
      _ = d * (2 * k + 1) := by rw [he]; ring
  have h := Odd.nat_add_dvd_pow_add_pow (p ^ d) 1 (show Odd (2 * k + 1) from ⟨k, rfl⟩)
  rw [one_pow, ← pow_mul, ← eqn, Nat.add_comm (p ^ e) 1] at h
  exact hr.trans h

lemma shift_divisor {n p r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ n.primeFactors) (hodd : r.Coprime 2)
    (hr : r ∣ 1 + p ^ n.factorization p) : r ∣ n := by
  apply hodd.dvd_of_dvd_mul_left
  rw [← prod_eq_two_mul hn]
  exact hr.trans (Finset.dvd_prod_of_mem _ hp)

lemma square_of_two_shifts {n p q r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ n.primeFactors) (hq : q ∈ n.primeFactors) (hne : q ≠ p)
    (hodd : (r ^ 2).Coprime 2)
    (hrp : r ∣ 1 + p ^ n.factorization p) (hrq : r ∣ 1 + q ^ n.factorization q) :
    r ^ 2 ∣ n := by
  apply hodd.dvd_of_dvd_mul_left
  rw [← prod_eq_two_mul hn, ← Finset.mul_prod_erase _ _ hp, pow_two]
  exact Nat.mul_dvd_mul hrp (hrq.trans (Finset.dvd_prod_of_mem
    (fun t => 1 + t ^ n.factorization t) (Finset.mem_erase.mpr ⟨hne, hq⟩)))

lemma exponent_one {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) (hd : p ∣ n)
    (hs : ¬ p ^ 2 ∣ n) : n.factorization p = 1 := by
  have hpos := hp.factorization_pos_of_dvd hn hd
  have hlt : ¬ 2 ≤ n.factorization p := fun h => hs ((hp.pow_dvd_iff_le_factorization hn).mpr h)
  omega

lemma even_exponent_of_forbidden_shift {n p r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ n.primeFactors) (hc : r.Coprime 2) (hd : r ∣ p + 1) (hr : ¬ r ∣ n) :
    Even (n.factorization p) := by
  rcases Nat.even_or_odd (n.factorization p) with h | ⟨k, hk⟩
  · exact h
  · exfalso
    apply hr (shift_divisor hn hp hc _)
    exact dvd_shift_of_class (d := 1) (by omega) (by simpa using hd)

lemma double_dvd {e d : ℕ} (hd : d ∣ e) (miss : e % (2 * d) ≠ d) : 2 * d ∣ e := by
  obtain ⟨k, rfl⟩ := hd
  rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
  · exact ⟨j, by ring⟩
  · exfalso
    apply miss
    rw [show d * (2 * j + 1) = d + 2 * d * j by ring, Nat.add_mul_mod_self_left]
    rcases Nat.eq_zero_or_pos d with rfl | h
    · decide
    · exact Nat.mod_eq_of_lt (by omega)

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H2_R1.H1 := by
  rintro ⟨A₁, h₁⟩ ⟨A₂, h₂⟩ ⟨A₃, h₃⟩ ⟨A₄, h₄⟩
  refine ⟨max (max A₁ A₂) (max A₃ A₄), ?_⟩
  intro n hn hns S hS hsize hprod h4 h3 h5 h7 h19 hres h16 h32 h31 hsmall h223 ha hP
  have geS := adm_ge_2100 (N := S) (fun p hp => ⟨((hS p).mp hp).1, hsize p hp⟩) hprod
  have mem {p : ℕ} (hp : p.Prime) (hd : p ∣ n) : p ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, hd, hn.2.ne'⟩
  have absent {p : ℕ} (hp : p.Prime) (hlt : p < 152)
      (hne : ¬ (p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 19 ∨ p = 31)) : ¬ p ∣ n :=
    fun hd => hne (hsmall p hp hd hlt)
  have noSquare {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (hlt : p < 2100) : ¬ p ^ 2 ∣ n :=
    fun hd => (Nat.not_le_of_lt hlt) (geS p ((hS p).mpr ⟨hp, h2, hd⟩))
  have smallOne {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (hlt : p < 2100) (hd : p ∣ n) :
      n.factorization p = 1 := exponent_one hn.2.ne' hp hd (noSquare hp h2 hlt)
  have hPpf := mem ((hS _).mp hP).1
    ((dvd_pow_self 274177 (by decide : 2 ≠ 0)).trans ((hS _).mp hP).2.2)
  let e := n.factorization 274177
  have forced {d r : ℕ} (he : e % (2 * d) = d) (hodd : r.Coprime 2)
      (hcert : r ∣ 274177 ^ d + 1) : r ∣ n :=
    shift_divisor hn hPpf hodd (dvd_shift_of_class he hcert)
  have successor {p r : ℕ} (hp : p.Prime) (hd : p ∣ n) (he : n.factorization p = 1)
      (hc : r.Coprime 2) (hr : r ∣ 1 + p) : r ∣ n :=
    shift_divisor hn (mem hp hd) hc (by simpa only [he, pow_one] using hr)
  have notTwo : e % 4 ≠ 2 := by
    intro h
    apply noSquare (p := 5) (by norm_num) (by decide) (by decide)
    exact square_of_two_shifts hn hPpf (mem (by norm_num) h19) (by decide) (by decide)
      (dvd_shift_of_class (d := 2) h (by decide))
      (by rw [smallOne (by norm_num) (by decide) (by decide) h19]; decide)
  have notSixteen : e % 32 ≠ 16 := fun h =>
    absent (p := 97) (by norm_num) (by decide) (by decide) (forced (d := 16) h (by decide) (by decide))
  have not32 : e % 64 ≠ 32 := by
    intro h
    have h193 : 193 ∣ n := forced (d := 32) h (by decide) (by decide)
    exact absent (p := 97) (by norm_num) (by decide) (by decide)
      (successor (by norm_num) h193 (smallOne (by norm_num) (by decide) (by decide) h193)
        (by decide) (by decide))
  have not64 : e % 128 ≠ 64 := by
    intro h
    have h257 : 257 ∣ n := forced (d := 64) h (by decide) (by decide)
    exact absent (p := 43) (by norm_num) (by decide) (by decide)
      (successor (by norm_num) h257 (smallOne (by norm_num) (by decide) (by decide) h257)
        (by decide) (by decide))
  have cases : e % 2 = 1 ∨ e % 8 = 4 ∨ e % 16 = 8 ∨ 128 ∣ e := by
    by_cases h1 : e % 2 = 1
    · exact Or.inl h1
    have two : 2 ∣ e := double_dvd (d := 1) (one_dvd _) h1
    have four : 4 ∣ e := double_dvd two notTwo
    by_cases h8 : e % 8 = 4
    · exact Or.inr (Or.inl h8)
    have eight : 8 ∣ e := double_dvd four h8
    by_cases h16 : e % 16 = 8
    · exact Or.inr (Or.inr (Or.inl h16))
    exact Or.inr (Or.inr (Or.inr
      (double_dvd (double_dvd (double_dvd (double_dvd eight h16) notSixteen) not32) not64)))
  rcases cases with h | h | h | h
  · have hq : 137089 ∣ n := forced (d := 1) h (by decide) (by decide)
    have hqS : 137089 ∈ S := by
      by_contra hx
      have one : n.factorization 137089 = 1 := exponent_one hn.2.ne' (by norm_num) hq
        (fun sq => hx ((hS _).mpr ⟨by norm_num, by decide, sq⟩))
      apply noSquare (p := 5) (by norm_num) (by decide) (by decide)
      exact square_of_two_shifts hn (mem (by norm_num) hq) (mem (by norm_num) h19) (by decide)
        (by decide) (by rw [one]; decide)
        (by rw [smallOne (by norm_num) (by decide) (by decide) h19]; decide)
    exact (h₁ n hn hns S hS hsize hprod h4 h3 h5 h7 h19 hres h16 h32 h31 hsmall h223 ha hP h hqS).trans
      ((le_max_left A₁ A₂).trans (le_max_left ..))
  · have hq : 2617 ∣ n := forced (d := 4) h (by decide) (by decide)
    have hqS : 2617 ∈ S := by
      by_contra hx
      have one : n.factorization 2617 = 1 := exponent_one hn.2.ne' (by norm_num) hq
        (fun sq => hx ((hS _).mpr ⟨by norm_num, by decide, sq⟩))
      exact absent (p := 11) (by norm_num) (by decide) (by decide)
        (successor (by norm_num) hq one (by decide) (by decide))
    exact (h₂ n hn hns S hS hsize hprod h4 h3 h5 h7 h19 hres h16 h32 h31 hsmall h223 ha hP h hqS).trans
      ((le_max_right A₁ A₂).trans (le_max_left ..))
  · exact (h₃ n hn hns S hS hsize hprod h4 h3 h5 h7 h19 hres h16 h32 h31 hsmall h223 ha hP h).trans
      ((le_max_left A₃ A₄).trans (le_max_right ..))
  · exact (h₄ n hn hns S hS hsize hprod h4 h3 h5 h7 h19 hres h16 h32 h31 hsmall h223 ha hP h).trans
      ((le_max_right A₃ A₄).trans (le_max_right ..))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H2_R1_H1_R1
