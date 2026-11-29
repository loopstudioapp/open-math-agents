import OMAReductions.R_oeis_a087677_R1

/-!
# Reduction oeis-a087677.R1.H1.R1

The step covers 32 classes mod 729 with n = 1 mod 3. The parent shows the orbit is n * e(m) / 3 with
e(0) = 1 and e(m+1) = floor(n * e(m) / 3), and that e(m) mod 3 depends only on n mod 3^(m+1). So for
m < 12 whether 3 divides e(m) depends only on n mod 3^12, and when it does the m-th iterate is an
integer. This settles 21280 of the 23328 lifted classes mod 3^12. Left are the classes where none of
e(0), ..., e(11) is divisible by 3 (2048 classes mod 3^12), split by n mod 9 (1024 each).
-/

namespace OMA.R_oeis_a087677_R1_H1_R1

/-- The classes of the step with `n ≡ 4 (mod 9)` on which none of `e_0, ..., e_11` at `n mod 3^12`
is divisible by 3. -/
def H1 : Prop := ∀ n : ℕ, 6 ≤ n →
  n % 729 ∈ [4, 13, 34, 40, 61, 124, 193, 196, 202, 247, 256, 274, 277, 313, 328, 337, 385,
    439, 445, 448, 475, 517, 526, 547, 556, 571, 580, 610, 628, 679, 691, 718] → n % 9 = 4 →
  (∀ m < 12, ((fun x : ℕ => (n % 531441) * x / 3)^[m] 1) % 3 ≠ 0) →
  ∃ m : ℕ, ((fun x : ℚ => ((n : ℚ) / 3) * ⌊x⌋)^[m] ((n : ℚ) / 3)).den = 1

/-- The classes of the step with `n ≡ 7 (mod 9)` on which none of `e_0, ..., e_11` at `n mod 3^12`
is divisible by 3. -/
def H2 : Prop := ∀ n : ℕ, 6 ≤ n →
  n % 729 ∈ [4, 13, 34, 40, 61, 124, 193, 196, 202, 247, 256, 274, 277, 313, 328, 337, 385,
    439, 445, 448, 475, 517, 526, 547, 556, 571, 580, 610, 628, 679, 691, 718] → n % 9 = 7 →
  (∀ m < 12, ((fun x : ℕ => (n % 531441) * x / 3)^[m] 1) % 3 ≠ 0) →
  ∃ m : ℕ, ((fun x : ℚ => ((n : ℚ) / 3) * ⌊x⌋)^[m] ((n : ℚ) / 3)).den = 1

theorem reach12 (n m : ℕ) (hm : m < 12)
    (h : ((fun x : ℕ => (n % 531441) * x / 3)^[m] 1) % 3 = 0) :
    ∃ m : ℕ, ((fun x : ℚ => ((n : ℚ) / 3) * ⌊x⌋)^[m] ((n : ℚ) / 3)).den = 1 := by
  refine ⟨m, ?_⟩
  rw [OMA.R_oeis_a087677_R1.orbit_eq]
  apply OMA.R_oeis_a087677_R1.den_one
  have hmod : n ≡ n % 531441 [MOD 3 ^ (1 + m)] := by
    have hd : 3 ^ (1 + m) ∣ 531441 := by
      rw [show (531441 : ℕ) = 3 ^ 12 by norm_num]; exact pow_dvd_pow 3 (by omega)
    exact Nat.ModEq.of_dvd hd (Nat.mod_modEq n 531441).symm
  have he := OMA.R_oeis_a087677_R1.e_modEq m 1 n (n % 531441) hmod
  unfold Nat.ModEq at he
  rw [pow_one] at he
  apply Dvd.dvd.mul_left
  omega

theorem main : H1 → H2 → OMA.R_oeis_a087677_R1.H1 := by
  intro h1 h2
  unfold OMA.R_oeis_a087677_R1.H1
  intro n hn hmem
  by_cases hall : ∀ m < 12, ((fun x : ℕ => (n % 531441) * x / 3)^[m] 1) % 3 ≠ 0
  · have h9 : n % 9 = 4 ∨ n % 9 = 7 := by
      have hm : n % 729 % 9 = n % 9 := Nat.mod_mod_of_dvd n (by norm_num)
      rw [← hm]
      generalize n % 729 = s at hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> norm_num
    rcases h9 with h | h
    · exact h1 n hn hmem h hall
    · exact h2 n hn hmem h hall
  · push Not at hall
    obtain ⟨m, hm, hdiv⟩ := hall
    exact reach12 n m hm hdiv

end OMA.R_oeis_a087677_R1_H1_R1
