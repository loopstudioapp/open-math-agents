import OMAStatements.S_oeis_a369375
import Mathlib

/-!
Reduction oeis-a369375.R1 of A369375: for `n > 5` and `m > 0`, `|2^(2^n-1) - 1 - 2^m|` is not
prime.

Proved here: every `m` with `m % 64 ≠ 63`. Put `L = 2^64 - 1 = 3 · 5 · 17 · 257 · 65537 · 641 ·
6700417`. Since `2^64 ≡ 1 (mod L)` and `2^n - 1 ≡ 63 (mod 64)` for `n ≥ 6`, the number
`X = 2^(2^n-1) - 1 - 2^m` is congruent mod `L` to `c(r) = 2^63 - 1 - 2^r` with `r = m % 64`.
For each `r < 63` one of the primes `3, 5, 17, 257, 65537, 641` divides `c(r)` (the Fermat
primes cover `r` even, `r ≡ 1 (4)`, `3 (8)`, `7 (16)`, `15 (32)`, and `641 ∣ F_5` covers
`r ≡ 31 (64)`), so it divides `X`. And `X ≠ ±q`, because `c(r)` is not `±q` mod `L`
(one kernel computation checks all of this). So `|X|` has a proper prime factor.

Left open: the class `m ≡ 63 (mod 64)`, split as H1 (`m ≡ 63 mod 128`) and H2
(`m ≡ 127 mod 128`).
-/

namespace OMA.R_oeis_a369375_R1

open OMA.S_oeis_a369375

/-- The class `m ≡ 63 (mod 128)` (for `n ≥ 7` the factor `274177` of `F_6` is the natural next
prime to try). -/
def H1 : Prop :=
  ∀ n : ℕ, 5 < n → ∀ m : ℕ, 0 < m → m % 128 = 63 → ¬ Nat.Prime (D n m)

/-- The class `m ≡ 127 (mod 128)`. -/
def H2 : Prop :=
  ∀ n : ℕ, 5 < n → ∀ m : ℕ, 0 < m → m % 128 = 127 → ¬ Nat.Prime (D n m)

/-- For each `r < 63` a prime `q ∣ 2^64 - 1` divides `c(r) = 2^63 - 1 - 2^r`, and `c(r)` is not
`± q` mod `2^64 - 1`. -/
theorem cover : (List.range 63).all
    (fun r => ([3, 5, 17, 257, 65537, 641] : List ℕ).any (fun q =>
      decide (1 < q) && ((2 ^ 63 - 1 - 2 ^ r : ℤ) % (q : ℤ) == 0) &&
        ((2 ^ 64 - 1 : ℤ) % (q : ℤ) == 0) &&
        ((2 ^ 63 - 1 - 2 ^ r : ℤ) % (2 ^ 64 - 1) != (q : ℤ) % (2 ^ 64 - 1)) &&
        ((2 ^ 63 - 1 - 2 ^ r : ℤ) % (2 ^ 64 - 1) != (-(q : ℤ)) % (2 ^ 64 - 1)))) = true := by
  decide +kernel

lemma pow_mod_L (k : ℕ) : (2 : ℤ) ^ k ≡ 2 ^ (k % 64) [ZMOD 2 ^ 64 - 1] := by
  have h1 : (2 : ℤ) ^ 64 ≡ 1 [ZMOD 2 ^ 64 - 1] := by
    rw [Int.modEq_iff_dvd]
    exact ⟨-1, by ring⟩
  have h := (h1.pow (k / 64)).mul_right (2 ^ (k % 64))
  rw [one_pow, one_mul, ← pow_mul, ← pow_add, Nat.div_add_mod] at h
  exact h

lemma exp_mod (n : ℕ) (hn : 5 < n) : (2 ^ n - 1) % 64 = 63 := by
  have h : 2 ^ n = 2 ^ (n - 6) * 64 := by
    rw [show (64 : ℕ) = 2 ^ 6 by norm_num, ← pow_add]
    congr 1
    omega
  have ht : 0 < 2 ^ (n - 6) := by positivity
  rw [h]
  generalize 2 ^ (n - 6) = t at ht
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a369375.main := by
  intro h1 h2 n hn m hm
  by_cases h63 : m % 64 = 63
  · rcases (show m % 128 = 63 ∨ m % 128 = 127 by omega) with h | h
    · exact h1 n hn m hm h
    · exact h2 n hn m hm h
  have hr : m % 64 < 63 := by omega
  have hX : (2 : ℤ) ^ (2 ^ n - 1) - 1 - 2 ^ m ≡ 2 ^ 63 - 1 - 2 ^ (m % 64) [ZMOD 2 ^ 64 - 1] := by
    have hM := pow_mod_L (2 ^ n - 1)
    rw [exp_mod n hn] at hM
    exact (hM.sub_right 1).sub (pow_mod_L m)
  have hc := List.all_eq_true.mp cover (m % 64) (List.mem_range.mpr hr)
  obtain ⟨q, -, hq⟩ := List.any_eq_true.mp hc
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne, ne_eq] at hq
  obtain ⟨⟨⟨⟨hq1, hcq⟩, hLq⟩, hne1⟩, hne2⟩ := hq
  intro hp
  -- `q` divides `X`.
  have hdvdX : (q : ℤ) ∣ (2 : ℤ) ^ (2 ^ n - 1) - 1 - 2 ^ m := by
    have hXq := hX.of_dvd (Int.dvd_of_emod_eq_zero hLq)
    apply Int.dvd_of_emod_eq_zero
    rw [hXq]
    exact hcq
  have hqD : q ∣ D n m := Int.natCast_dvd.mp hdvdX
  rcases hp.eq_one_or_self_of_dvd q hqD with h | h
  · omega
  · -- then `|X| = q`, so `X = q` or `X = -q`, contradicting the residue of `X`.
    have hX' := hX
    unfold Int.ModEq at hX'
    have habs : ((D n m : ℕ) : ℤ) = q := by rw [← h]
    rcases Int.natAbs_eq ((2 : ℤ) ^ (2 ^ n - 1) - 1 - 2 ^ m) with he | he
    · rw [he] at hX'
      exact hne1 (by rw [← hX']; unfold D at habs; rw [habs])
    · rw [he] at hX'
      exact hne2 (by rw [← hX']; unfold D at habs; rw [habs])

end OMA.R_oeis_a369375_R1
