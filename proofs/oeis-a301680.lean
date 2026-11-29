import OMAStatements.S_oeis_a301680
import Mathlib

namespace OMA.H301680
open PowerSeries OMA.S_oeis_a301680

noncomputable def N : PowerSeries ℚ := 1 + 3 * X + 5 * X ^ 2 + 6 * X ^ 3 + 5 * X ^ 4 + 6 * X ^ 5 + 6 * X ^ 6 + 3 * X ^ 7 +
    X ^ 8 + X ^ 9 - X ^ 11

noncomputable def D : PowerSeries ℚ := X ^ 8 - X ^ 7 - X + 1

lemma key : PowerSeries.mk a * D = N := by
  have h1 : PowerSeries.mk a = N * D⁻¹ := by
    ext n; simp [a, N, D]
  have hD : constantCoeff D ≠ 0 := by simp [D]
  rw [h1, mul_assoc, PowerSeries.inv_mul_cancel _ hD, mul_one]

lemma rec (n : ℕ) : a (n + 8) = a (n + 7) + a (n + 1) - a n + coeff (n + 8) N := by
  have h := congrArg (coeff (n + 8)) key
  simp only [D, mul_add, mul_sub, mul_one, map_add, map_sub] at h
  rw [show n + 8 = n + 7 + 1 from rfl] at h
  simp only [coeff_mul_X_pow', coeff_mk, coeff_succ_mul_X] at h
  simp at h
  rw [show n + 7 + 1 = n + 8 from rfl] at h
  linarith


lemma gen (k : ℕ) : coeff k N = a k - (if 1 ≤ k then a (k - 1) else 0) - (if 7 ≤ k then a (k - 7) else 0)
    + (if 8 ≤ k then a (k - 8) else 0) := by
  rw [← key]
  simp only [D, mul_add, mul_sub, mul_one, map_add, map_sub, coeff_mul_X_pow', coeff_mk]
  rcases k with _ | k
  · simp
  · simp only [coeff_succ_mul_X, coeff_mk]
    split_ifs <;> first | omega | (simp; ring_nf)

lemma N0 (m : ℕ) (hm : 4 ≤ m) : coeff (m + 8) N = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 4 := ⟨m - 4, by omega⟩
  simp [N, ← map_ofNat (C (R := ℚ)), coeff_X_pow, coeff_one, coeff_C_mul_X_pow, coeff_X]

lemma bper (m : ℕ) : b (m + 7) = b m := by
  have : (m + 7) % 7 = m % 7 := by omega
  simp only [b, this]

lemma vals : a 0 = 1 ∧ a 1 = 4 ∧ a 2 = 9 ∧ a 3 = 15 ∧ a 4 = 20 ∧ a 5 = 26 ∧ a 6 = 32 ∧ a 7 = 36 ∧
    a 8 = 40 ∧ a 9 = 46 ∧ a 10 = 52 ∧ a 11 = 56 := by
  have g := gen
  have e0 := g 0; have e1 := g 1; have e2 := g 2; have e3 := g 3; have e4 := g 4; have e5 := g 5
  have e6 := g 6; have e7 := g 7; have e8 := g 8; have e9 := g 9; have e10 := g 10; have e11 := g 11
  simp [N, ← map_ofNat (C (R := ℚ)), coeff_X_pow, coeff_one, coeff_C_mul_X_pow, coeff_X] at e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

end OMA.H301680

open OMA.S_oeis_a301680 OMA.H301680 in
theorem OMA.solution : type_of% @OMA.S_oeis_a301680.main := by
  intro n hn
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11⟩ := vals
    rcases (show n < 12 ∨ 12 ≤ n by omega) with h | h
    · interval_cases n <;> simp [b, v4, v5, v6, v7, v8, v9, v10, v11] <;> norm_num
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 8 := ⟨n - 8, by omega⟩
      rw [rec m, N0 m (by omega)]
      have h1 := ih (m + 7) (by omega) (by omega)
      have h2 := ih (m + 1) (by omega) (by omega)
      have h3 := ih m (by omega) (by omega)
      have hb1 : b (m + 8) = b (m + 1) := bper (m + 1)
      have hb2 : b (m + 7) = b m := bper m
      rw [hb1]; rw [hb2] at h1
      push_cast at h1 h2 h3 ⊢
      linarith
