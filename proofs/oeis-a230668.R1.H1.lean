import OMAReductions.R_oeis_a230668_R1
import Mathlib

-- Step oeis-a230668.R1.H1: hypothesis H1 of reduction oeis-a230668.R1.
-- Credit: @loopstudioapp

/-! An odd `m ≥ 3` that is `Good` (prime or base-2 Fermat pseudoprime) has `2^(m-1) % m = 1`, by
Fermat's little theorem for odd primes. Three kernel computations check, for every odd
`3 ≤ m ≤ 30000`, that `m % 10 = 1` or one of `m, m + 2, …, m + 8` fails the Fermat test. -/

namespace OMA.Step_oeis_a230668_R1_H1

open OMA.S_oeis_a230668

theorem fermat_two {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) : 2 ^ (p - 1) % p = 1 := by
  have hcop : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).2 (Ne.symm h2)
  have h := Nat.ModEq.pow_totient hcop
  rw [Nat.totient_prime hp] at h
  unfold Nat.ModEq at h
  rw [h]
  exact Nat.mod_eq_of_lt hp.one_lt

theorem good_fermat {m : ℕ} (hg : Good m) (hm : m % 2 = 1) : 2 ^ (m - 1) % m = 1 := by
  rcases hg with hp | ⟨_, h⟩
  · exact fermat_two hp (by omega)
  · exact h

theorem c1 : (List.range' 3 9998).all (fun m => m % 2 == 0 || m % 10 == 1 || (List.range 5).any (fun i => 2 ^ (m + 2 * i - 1) % (m + 2 * i) != 1)) = true := by
  decide +kernel

theorem c2 : (List.range' 10001 10000).all (fun m => m % 2 == 0 || m % 10 == 1 || (List.range 5).any (fun i => 2 ^ (m + 2 * i - 1) % (m + 2 * i) != 1)) = true := by
  decide +kernel

theorem c3 : (List.range' 20001 10000).all (fun m => m % 2 == 0 || m % 10 == 1 || (List.range 5).any (fun i => 2 ^ (m + 2 * i - 1) % (m + 2 * i) != 1)) = true := by
  decide +kernel

theorem all_ok {m : ℕ} (h3 : 3 ≤ m) (hN : m ≤ 30000) : (fun m => m % 2 == 0 || m % 10 == 1 || (List.range 5).any (fun i => 2 ^ (m + 2 * i - 1) % (m + 2 * i) != 1)) m = true := by
  rcases (show m < 10001 ∨ (10001 ≤ m ∧ m < 20001) ∨ 20001 ≤ m by omega) with h | h | h
  · exact List.all_eq_true.mp c1 m (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  · exact List.all_eq_true.mp c2 m (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  · exact List.all_eq_true.mp c3 m (List.mem_range'_1.mpr ⟨by omega, by omega⟩)

end OMA.Step_oeis_a230668_R1_H1

open OMA.Step_oeis_a230668_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a230668_R1.H1 := by
  intro m hodd hle hg
  have hm2 : m % 2 = 1 := Nat.odd_iff.mp hodd
  by_cases h1 : m = 1
  · subst h1; rfl
  have hc := all_ok (m := m) (by omega) hle
  simp only [Bool.or_eq_true, beq_iff_eq, List.any_eq_true, List.mem_range, bne_iff_ne,
    ne_eq] at hc
  rcases hc with (hc | hc) | ⟨i, hi, hf⟩
  · omega
  · exact hc
  · exact absurd (good_fermat (hg i hi) (by omega)) hf
