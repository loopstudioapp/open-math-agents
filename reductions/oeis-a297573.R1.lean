import OMAStatements.S_oeis_a297573

-- Reduction oeis-a297573.R1 of A297573: for every n > 0 there is m > 0 with m * n dividing Fibonacci(m + n)
-- Credit: @loopstudioapp
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
The cases `0 < n ≤ 120` are settled here by the least witnesses `m` (found by a computer search;
the largest is `m = 524975` for `n = 25`), each checked by `norm_num`. What remains is split by
whether `5` divides `n`: multiples of `5` need much larger witnesses.
-/

namespace OMA.R_oeis_a297573_R1

/-- `n > 120` not divisible by `5`. -/
def H1 : Prop :=
  ∀ n : ℕ, 120 < n → ¬ 5 ∣ n → ∃ m : ℕ, 0 < m ∧ m * n ∣ Nat.fib (m + n)

/-- `n > 120` divisible by `5`. -/
def H2 : Prop :=
  ∀ n : ℕ, 120 < n → 5 ∣ n → ∃ m : ℕ, 0 < m ∧ m * n ∣ Nat.fib (m + n)

/-- Every `0 < n ≤ 120`, by explicit witnesses. -/
theorem small : ∀ n : ℕ, 0 < n → n ≤ 120 → ∃ m : ℕ, 0 < m ∧ m * n ∣ Nat.fib (m + n) := by
  intro n h0 h1
  interval_cases n
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact ⟨14170, by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num, by norm_num⟩
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact ⟨136, by norm_num, by norm_num⟩
  · exact ⟨207, by norm_num, by norm_num⟩
  · exact ⟨28340, by norm_num, by norm_num⟩
  · exact ⟨979, by norm_num, by norm_num⟩
  · exact ⟨12, by norm_num, by norm_num⟩
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact ⟨322, by norm_num, by norm_num⟩
  · exact ⟨385, by norm_num, by norm_num⟩
  · exact ⟨368, by norm_num, by norm_num⟩
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact ⟨306, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by norm_num⟩
  · exact ⟨19780, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact ⟨68, by norm_num, by norm_num⟩
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact ⟨24, by norm_num, by norm_num⟩
  · exact ⟨524975, by norm_num, by norm_num⟩
  · exact ⟨58, by norm_num, by norm_num⟩
  · exact ⟨2889, by norm_num, by norm_num⟩
  · exact ⟨92, by norm_num, by norm_num⟩
  · exact ⟨13, by norm_num, by norm_num⟩
  · exact ⟨3570, by norm_num, by norm_num⟩
  · exact ⟨12749, by norm_num, by norm_num⟩
  · exact ⟨736, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact ⟨165, by norm_num, by norm_num⟩
  · exact ⟨612, by norm_num, by norm_num⟩
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact ⟨34, by norm_num, by norm_num⟩
  · exact ⟨633, by norm_num, by norm_num⟩
  · exact ⟨13160, by norm_num, by norm_num⟩
  · exact ⟨339, by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num, by norm_num⟩
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact ⟨1846, by norm_num, by norm_num⟩
  · exact ⟨5355, by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact ⟨336, by norm_num, by norm_num⟩
  · exact ⟨8183, by norm_num, by norm_num⟩
  · exact ⟨509950, by norm_num, by norm_num⟩
  · exact ⟨21, by norm_num, by norm_num⟩
  · exact ⟨116, by norm_num, by norm_num⟩
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact ⟨918, by norm_num, by norm_num⟩
  · exact ⟨4895, by norm_num, by norm_num⟩
  · exact ⟨184, by norm_num, by norm_num⟩
  · exact ⟨51, by norm_num, by norm_num⟩
  · exact ⟨26, by norm_num, by norm_num⟩
  · exact ⟨10207, by norm_num, by norm_num⟩
  · exact ⟨7140, by norm_num, by norm_num⟩
  · exact ⟨209, by norm_num, by norm_num⟩
  · exact ⟨658, by norm_num, by norm_num⟩
  · exact ⟨153, by norm_num, by norm_num⟩
  · exact ⟨3008, by norm_num, by norm_num⟩
  · exact ⟨45435, by norm_num, by norm_num⟩
  · exact ⟨114, by norm_num, by norm_num⟩
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact ⟨7130, by norm_num, by norm_num⟩
  · exact ⟨1189, by norm_num, by norm_num⟩
  · exact ⟨1224, by norm_num, by norm_num⟩
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact ⟨8362, by norm_num, by norm_num⟩
  · exact ⟨244925, by norm_num, by norm_num⟩
  · exact ⟨68, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num, by norm_num⟩
  · exact ⟨233, by norm_num, by norm_num⟩
  · exact ⟨172720, by norm_num, by norm_num⟩
  · exact ⟨8667, by norm_num, by norm_num⟩
  · exact ⟨1178, by norm_num, by norm_num⟩
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact ⟨12, by norm_num, by norm_num⟩
  · exact ⟨18815, by norm_num, by norm_num⟩
  · exact ⟨178, by norm_num, by norm_num⟩
  · exact ⟨249, by norm_num, by norm_num⟩
  · exact ⟨6152, by norm_num, by norm_num⟩
  · exact ⟨43, by norm_num, by norm_num⟩
  · exact ⟨10710, by norm_num, by norm_num⟩
  · exact ⟨21, by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num, by norm_num⟩
  · exact ⟨627, by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact ⟨1705, by norm_num, by norm_num⟩
  · exact ⟨672, by norm_num, by norm_num⟩
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact ⟨8134, by norm_num, by norm_num⟩
  · exact ⟨981, by norm_num, by norm_num⟩
  · exact ⟨284900, by norm_num, by norm_num⟩
  · exact ⟨6649, by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num, by norm_num⟩
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact ⟨232, by norm_num, by norm_num⟩
  · exact ⟨10695, by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact ⟨1836, by norm_num, by norm_num⟩
  · exact ⟨53, by norm_num, by norm_num⟩
  · exact ⟨340, by norm_num, by norm_num⟩
  · exact ⟨2701, by norm_num, by norm_num⟩
  · exact ⟨2576, by norm_num, by norm_num⟩
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact ⟨66, by norm_num, by norm_num⟩
  · exact ⟨1085, by norm_num, by norm_num⟩
  · exact ⟨52, by norm_num, by norm_num⟩
  · exact ⟨2907, by norm_num, by norm_num⟩
  · exact ⟨3188, by norm_num, by norm_num⟩
  · exact ⟨241, by norm_num, by norm_num⟩
  · exact ⟨14280, by norm_num, by norm_num⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a297573.main := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge 120 n with hl | hs
  · by_cases h5 : 5 ∣ n
    · exact h2 n hl h5
    · exact h1 n hl h5
  · exact small n hn hs

end OMA.R_oeis_a297573_R1
