import OMAStatements.S_oeis_a080289
import Mathlib

/-!
Reduction oeis-a080289.R1 of A080289: every even `n > 210` is `a + b` with `a, b > 1`
composite and coprime.

Proved here: every even `n > 210` covered by the following residue test on
`r = n mod 30030 = n mod (2·3·5·7·11·13)`: some squarefree odd composite `a ∣ 15015` with
`a ≤ 195` (15, 21, 33, 35, 39, 55, 65, 77, 91, 105, 143, 165, 195) has `gcd(a, r) = 1`, and some
prime `s ≤ 13` divides `r + 30030 - a`. Then `b = n - a ≥ 16` is a multiple of `s` (so
composite), and `gcd(a, b) = gcd(a, n) = gcd(a, r) = 1` because `a ∣ 30030`. The test passes for
12997 of the 15015 even residues mod 30030 (about 87% of even `n`); the 2018 failing residues
include `0`, `30`, `60`, `70`, `78`, `84`, ...

Left open: the even `n > 210` that fail the test, for `n ≡ 0 (mod 4)` (H1) and
`n ≡ 2 (mod 4)` (H2).
-/

namespace OMA.R_oeis_a080289_R1

/-- `n ≡ 0 (mod 4)` failing the residue test. -/
def H1 : Prop :=
  ∀ n : ℕ, 210 < n → n % 4 = 0 →
    (([15, 21, 33, 35, 39, 55, 65, 77, 91, 105, 143, 165, 195] : List ℕ).any (fun a =>
      Nat.gcd a (n % 30030) == 1 &&
        ([3, 5, 7, 11, 13] : List ℕ).any (fun s => (n % 30030 + 30030 - a) % s == 0))) = false →
    ∃ a b : ℕ, 1 < a ∧ ¬ Nat.Prime a ∧ 1 < b ∧ ¬ Nat.Prime b ∧ Nat.Coprime a b ∧ a + b = n

/-- `n ≡ 2 (mod 4)` failing the residue test. -/
def H2 : Prop :=
  ∀ n : ℕ, 210 < n → n % 4 = 2 →
    (([15, 21, 33, 35, 39, 55, 65, 77, 91, 105, 143, 165, 195] : List ℕ).any (fun a =>
      Nat.gcd a (n % 30030) == 1 &&
        ([3, 5, 7, 11, 13] : List ℕ).any (fun s => (n % 30030 + 30030 - a) % s == 0))) = false →
    ∃ a b : ℕ, 1 < a ∧ ¬ Nat.Prime a ∧ 1 < b ∧ ¬ Nat.Prime b ∧ Nat.Coprime a b ∧ a + b = n

lemma witness {n r a s : ℕ} (hn : 210 < n) (hr : n % 30030 = r) (ha30 : a ∣ 30030)
    (hs30 : s ∣ 30030) (ha1 : 1 < a) (hapr : ¬ a.Prime) (hale : a ≤ 195) (hs2 : 2 ≤ s)
    (hs13 : s ≤ 13) (hg : Nat.gcd a r = 1) (hm : (r + 30030 - a) % s = 0) :
    ∃ a b : ℕ, 1 < a ∧ ¬ Nat.Prime a ∧ 1 < b ∧ ¬ Nat.Prime b ∧ Nat.Coprime a b ∧ a + b = n := by
  refine ⟨a, n - a, ha1, hapr, by omega, ?_, ?_, by omega⟩
  · have hmod : n ≡ r [MOD s] := by
      have h := (Nat.mod_modEq n 30030).symm.of_dvd hs30
      rwa [hr] at h
    have h30 : r + 30030 ≡ r + 0 [MOD s] := Nat.ModEq.add_left r (Nat.modEq_zero_iff_dvd.mpr hs30)
    have h2 : (n - a) + a ≡ (r + 30030 - a) + a [MOD s] := by
      rw [Nat.sub_add_cancel (by omega), Nat.sub_add_cancel (by omega)]
      exact hmod.trans (by simpa using h30.symm)
    have h3 := Nat.ModEq.add_right_cancel' a h2
    have hdvd : s ∣ n - a := by
      apply Nat.dvd_of_mod_eq_zero
      unfold Nat.ModEq at h3
      rw [h3, hm]
    exact Nat.not_prime_of_dvd_of_lt hdvd hs2 (by omega)
  · rw [Nat.coprime_sub_self_right (by omega)]
    have hmod : n ≡ r [MOD a] := by
      have h := (Nat.mod_modEq n 30030).symm.of_dvd ha30
      rwa [hr] at h
    unfold Nat.Coprime
    rw [Nat.gcd_comm, Nat.ModEq.gcd_eq hmod, Nat.gcd_comm]
    exact hg

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a080289.main := by
  intro h1 h2 n hn hev
  obtain ⟨k, hk⟩ := hev
  cases hcov : (([15, 21, 33, 35, 39, 55, 65, 77, 91, 105, 143, 165, 195] : List ℕ).any (fun a =>
      Nat.gcd a (n % 30030) == 1 &&
        ([3, 5, 7, 11, 13] : List ℕ).any (fun s => (n % 30030 + 30030 - a) % s == 0))) with
  | false =>
    rcases (show n % 4 = 0 ∨ n % 4 = 2 by omega) with h | h
    · exact h1 n hn h hcov
    · exact h2 n hn h hcov
  | true =>
    obtain ⟨a, ha, hga⟩ := List.any_eq_true.mp hcov
    simp only [Bool.and_eq_true, beq_iff_eq] at hga
    obtain ⟨hg, hs⟩ := hga
    obtain ⟨s, hsS, hm⟩ := List.any_eq_true.mp hs
    simp only [beq_iff_eq] at hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hsS
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rcases hsS with rfl | rfl | rfl | rfl | rfl <;>
      exact witness hn rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) hg hm

end OMA.R_oeis_a080289_R1
