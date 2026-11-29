import OMAReductions.R_oeis_a220097_R1

/-! Step H2 of reduction oeis-a220097.R1: each term of the terminating 2F1, multiplied by
`Catalan(2n)`, equals `(-1)^k C(n,k) Catalan(2n-k)` (induction on `k` using the Pochhammer,
binomial and Catalan ratio recurrences); reflecting the index gives the alternating sum. -/

namespace OMA.A220097H2

open OMA.S_oeis_a220097 Finset

lemma poch_succ (x : ℚ) (k : ℕ) : poch x (k + 1) = poch x k * (x + k) := by
  unfold poch
  rw [ascPochhammer_succ_eval]

lemma poch_half_ne (n k : ℕ) : poch (1 / 2 - 2 * n) k ≠ 0 := by
  induction k with
  | zero => simp [poch]
  | succ k ih =>
    rw [poch_succ]
    refine mul_ne_zero ih ?_
    intro h
    have h2 : (2 * k + 1 : ℚ) = 4 * n := by linarith
    have h3 : (2 * k + 1 : ℕ) = 4 * n := by exact_mod_cast h2
    omega

lemma catalan_step (m : ℕ) :
    ((m : ℚ) + 2) * (catalan (m + 1) : ℚ) = 2 * (2 * m + 1) * (catalan m : ℚ) := by
  have h1 : ((m + 1 + 1 : ℕ) : ℚ) * (catalan (m + 1) : ℚ) = ((m + 1).centralBinom : ℚ) := by
    exact_mod_cast succ_mul_catalan_eq_centralBinom (m + 1)
  have h2 : ((m + 1 : ℕ) : ℚ) * (catalan m : ℚ) = (m.centralBinom : ℚ) := by
    exact_mod_cast succ_mul_catalan_eq_centralBinom m
  have h3 : ((m + 1 : ℕ) : ℚ) * ((m + 1).centralBinom : ℚ) = 2 * (2 * m + 1) * (m.centralBinom : ℚ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ m
  push_cast at h1 h2 h3
  have hm : (m : ℚ) + 1 ≠ 0 := by positivity
  apply mul_left_cancel₀ hm
  calc ((m : ℚ) + 1) * (((m : ℚ) + 2) * (catalan (m + 1) : ℚ))
      = ((m : ℚ) + 1) * ((m + 1).centralBinom : ℚ) := by rw [← h1]; ring
    _ = 2 * (2 * m + 1) * (m.centralBinom : ℚ) := h3
    _ = ((m : ℚ) + 1) * (2 * (2 * m + 1) * (catalan m : ℚ)) := by rw [← h2]; ring

/-- The `k`-th hypergeometric term times `Catalan(2n)` is `(-1)^k C(n,k) Catalan(2n-k)`. -/
lemma term (n : ℕ) : ∀ k, k ≤ n →
    (catalan (2 * n) : ℚ) * (poch (-1 - 2 * n) k * poch (-(n : ℚ)) k /
      (poch (1 / 2 - 2 * n) k * k.factorial) * (1 / 4) ^ k) =
      (-1) ^ k * (n.choose k : ℚ) * (catalan (2 * n - k) : ℚ) := by
  intro k
  induction k with
  | zero => intro _; simp [poch]
  | succ k ih =>
    intro hk
    have ih := ih (by omega)
    obtain ⟨m, hm⟩ : ∃ m, 2 * n - k = m + 1 := ⟨2 * n - k - 1, by omega⟩
    have hm' : 2 * n - (k + 1) = m := by omega
    have hmq : (m : ℚ) = 2 * n - k - 1 := by
      have : m + k + 1 = 2 * n := by omega
      have : ((m + k + 1 : ℕ) : ℚ) = ((2 * n : ℕ) : ℚ) := by rw [this]
      push_cast at this; linarith
    rw [hm] at ih
    rw [hm']
    have hc := catalan_step m
    have hch : ((n.choose (k + 1) : ℕ) : ℚ) * ((k : ℚ) + 1) = (n.choose k : ℚ) * ((n : ℚ) - k) := by
      have := Nat.choose_succ_right_eq n k
      have h' : ((n.choose (k + 1) * (k + 1) : ℕ) : ℚ) = ((n.choose k * (n - k) : ℕ) : ℚ) := by
        rw [this]
      push_cast [Nat.cast_sub (show k ≤ n by omega)] at h'
      linarith
    have hP := poch_half_ne n k
    have hK : (k.factorial : ℚ) ≠ 0 := by positivity
    have hk1 : (k : ℚ) + 1 ≠ 0 := by positivity
    have hh : (1 / 2 - 2 * (n : ℚ) + k) ≠ 0 := by
      intro h
      have h2 : (2 * k + 1 : ℚ) = 4 * n := by linarith
      have h3 : (2 * k + 1 : ℕ) = 4 * n := by exact_mod_cast h2
      omega
    have hm2 : (m : ℚ) + 2 ≠ 0 := by positivity
    rw [poch_succ, poch_succ, poch_succ, Nat.factorial_succ]
    push_cast
    -- express catalan m via catalan (m+1)
    have hcm : (catalan m : ℚ) = ((m : ℚ) + 2) * (catalan (m + 1) : ℚ) / (2 * (2 * m + 1)) := by
      have : (2 * (2 * (m : ℚ) + 1)) ≠ 0 := by positivity
      field_simp
      linarith
    have hchq : (n.choose (k + 1) : ℚ) = (n.choose k : ℚ) * ((n : ℚ) - k) / ((k : ℚ) + 1) := by
      field_simp
      linarith
    rw [hcm, hchq]
    have h2m : (2 * (2 * (m : ℚ) + 1)) ≠ 0 := by positivity
    generalize poch (-1 - 2 * n) k = A at ih ⊢
    generalize poch (-(n : ℚ)) k = B at ih ⊢
    generalize poch (1 / 2 - 2 * n) k = C at ih hP ⊢
    generalize (k.factorial : ℚ) = F at ih hK ⊢
    generalize (catalan (2 * n) : ℚ) = X at ih ⊢
    have e : X * (A * (-1 - 2 * n + k) * (B * (-(n : ℚ) + k)) /
        (C * (1 / 2 - 2 * n + k) * (((k : ℚ) + 1) * F)) * (1 / 4) ^ (k + 1)) =
        (X * (A * B / (C * F) * (1 / 4) ^ k)) *
          ((-1 - 2 * n + k) * (-(n : ℚ) + k) / ((1 / 2 - 2 * n + k) * ((k : ℚ) + 1) * 4)) := by
      field_simp
      ring
    rw [e, ih]
    rw [show (1 / 2 - 2 * (n : ℚ) + k) = -(2 * (2 * n - k - 1) + 1) / 2 by ring]
    rw [show (-1 - 2 * (n : ℚ) + k) = -((2 * n - k - 1) + 2) by ring]
    rw [hmq] at h2m hm2 ⊢
    have h3 : (2 * (2 * (n : ℚ) - k - 1) + 1) ≠ 0 := fun h => h2m (by rw [h]; ring)
    field_simp
    ring

theorem key : ∀ n : ℕ, (catalan (2 * n) : ℚ) * hyp n =
    ∑ j ∈ Finset.range (n + 1), (-1 : ℚ) ^ (n - j) * (n.choose j : ℚ) * (catalan (n + j) : ℚ) := by
  intro n
  unfold hyp
  rw [Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun k hk => term n k (by simp at hk; omega))]
  rw [← Finset.sum_range_reflect]
  apply Finset.sum_congr rfl
  intro j hj
  simp at hj
  rw [show n + 1 - 1 - j = n - j by omega, Nat.choose_symm (by omega),
    show 2 * n - (n - j) = n + j by omega]

end OMA.A220097H2

theorem OMA.solution : OMA.R_oeis_a220097_R1.H2 := by
  unfold OMA.R_oeis_a220097_R1.H2
  exact OMA.A220097H2.key
