import OMAStatements.S_oeis_a165125

/-!
# Reduction oeis-a165125.R1 (fixed points of the base-9 Kaprekar map)

Computer search (all digit multisets, n ≤ 56) shows that for n ≥ 2 the n-digit fixed points come in
three families, whose digit-difference vectors (descending digit minus ascending digit, position by
position) are 6^a 5^b 3^a 0^* (a ≥ 1, n = 5a + 3b), 7^a 6^b 5^a 3^(a+b) 2^a 0^* (a ≥ 1, n = 9a + 5b)
and 8^j 7^r 6^r 5^r 4^r 3^r 2^r 1^r 0^* (j, r ≥ 1, n = 2j + 15r). So a(n) should equal
#(5a+3b=n, a ≥ 1) + #(9a+5b=n, a ≥ 1) + #(2j+15r=n, j,r ≥ 1).

Proved here: this count implies both statements of `main`. With A, B, C the three counting series,
A·(1-x^5)(1-x^3) = x^5, B·(1-x^9)(1-x^5) = x^9, C·(1-x^2)(1-x^15) = x^17, and the denominator of the
g.f. is (1-x^5)(1-x^3)·P_A = (1-x^9)(1-x^5)·P_B = (1-x^2)(1-x^15)·P_C for explicit polynomials, so
the g.f. identity is a polynomial identity; the recurrence is its coefficient at n > 24.

What is left: the count is a lower bound for a(n) (H1: every family member gives a fixed point, and
distinct members give distinct ones) and an upper bound (H2: every fixed point is in a family).
-/

namespace OMA.R_oeis_a165125_R1

open OMA.S_oeis_a165125 Finset PowerSeries

/-- The three families give at least this many n-digit fixed points. -/
def H1 : Prop := ∀ n : ℕ, 2 ≤ n →
    ((range (n + 1)).filter (fun a => 1 ≤ a ∧ 5 * a ≤ n ∧ (n - 5 * a) % 3 = 0)).card
      + ((range (n + 1)).filter (fun a => 1 ≤ a ∧ 9 * a ≤ n ∧ (n - 9 * a) % 5 = 0)).card
      + ((range (n + 1)).filter (fun j => 1 ≤ j ∧ 2 * j + 15 ≤ n ∧ (n - 15 - 2 * j) % 15 = 0)).card ≤ OMA.S_oeis_a165125.a n

/-- Every n-digit fixed point lies in one of the three families. -/
def H2 : Prop := ∀ n : ℕ, 2 ≤ n →
    OMA.S_oeis_a165125.a n ≤ ((range (n + 1)).filter (fun a => 1 ≤ a ∧ 5 * a ≤ n ∧ (n - 5 * a) % 3 = 0)).card
      + ((range (n + 1)).filter (fun a => 1 ≤ a ∧ 9 * a ≤ n ∧ (n - 9 * a) % 5 = 0)).card
      + ((range (n + 1)).filter (fun j => 1 ≤ j ∧ 2 * j + 15 ≤ n ∧ (n - 15 - 2 * j) % 15 = 0)).card

theorem cnt_shift (p q s n : ℕ) (hp : 0 < p) :
    ((range (n + p + 1)).filter (fun a => 1 ≤ a ∧ p * a + s ≤ n + p ∧ (n + p - s - p * a) % q = 0)).card
      = ((range (n + 1)).filter (fun a => 1 ≤ a ∧ p * a + s ≤ n ∧ (n - s - p * a) % q = 0)).card
        + (if s ≤ n ∧ (n - s) % q = 0 then 1 else 0) := by
  have e1 : (range (n + p + 1)).filter (fun a => 1 ≤ a ∧ p * a + s ≤ n + p ∧ (n + p - s - p * a) % q = 0)
      = ((range (n + 1)).filter (fun a => 1 ≤ a ∧ p * a + s ≤ n ∧ (n - s - p * a) % q = 0)).map
          (addRightEmbedding 1) ∪
        (if s ≤ n ∧ (n - s) % q = 0 then {1} else ∅) := by
    ext x
    simp only [mem_filter, mem_range, mem_union, mem_map, addRightEmbedding_apply]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      by_cases hx : x = 1
      · right; subst hx
        have : n + p - s - p * 1 = n - s := by omega
        rw [this] at h4
        rw [if_pos ⟨by omega, h4⟩]; exact mem_singleton_self 1
      · left
        obtain ⟨y, rfl⟩ : ∃ y, x = y + 1 := ⟨x - 1, by omega⟩
        have h5 : p * (y + 1) = p * y + p := by ring
        have : y ≤ p * y := Nat.le_mul_of_pos_left _ hp
        refine ⟨y, ⟨by omega, by omega, by omega, ?_⟩, rfl⟩
        have : n - s - p * y = n + p - s - p * (y + 1) := by omega
        rw [this]; exact h4
    · rintro (⟨y, ⟨h1, h2, h3, h4⟩, rfl⟩ | h)
      · have h5 : p * (y + 1) = p * y + p := by ring
        refine ⟨?_, by omega, by omega, ?_⟩
        · have : y ≤ p * y := Nat.le_mul_of_pos_left _ hp
          omega
        · have : n + p - s - p * (y + 1) = n - s - p * y := by omega
          rw [this]; exact h4
      · split_ifs at h with hc
        · rw [mem_singleton] at h; subst h
          refine ⟨by omega, le_refl _, by omega, ?_⟩
          have : n + p - s - p * 1 = n - s := by omega
          rw [this]; exact hc.2
        · simp at h
  rw [e1, card_union_of_disjoint, card_map]
  · split_ifs <;> simp
  · rw [disjoint_left]
    intro x hx hx1
    split_ifs at hx1
    · rw [mem_singleton] at hx1; subst hx1
      simp only [mem_map, mem_filter, addRightEmbedding_apply] at hx
      obtain ⟨y, ⟨_, h1, _⟩, hy⟩ := hx
      omega
    · simp at hx1

theorem cnt_small (p q s n : ℕ) (hn : n < p + s) :
    ((range (n + 1)).filter (fun a => 1 ≤ a ∧ p * a + s ≤ n ∧ (n - s - p * a) % q = 0)).card = 0 := by
  rw [card_eq_zero, filter_eq_empty_iff]
  intro a _ ⟨h1, h2, _⟩
  have : p ≤ p * a := Nat.le_mul_of_pos_right _ h1
  omega

theorem ps_cnt (p q s : ℕ) (hp : 0 < p) (hq : 0 < q) :
    (PowerSeries.mk fun n => ((((range (n + 1)).filter
        (fun a => 1 ≤ a ∧ p * a + s ≤ n ∧ (n - s - p * a) % q = 0)).card : ℕ) : ℤ)) *
      ((1 - X ^ p) * (1 - X ^ q)) = X ^ (p + s) := by
  rw [← mul_assoc]
  have step1 : (PowerSeries.mk fun n => ((((range (n + 1)).filter
        (fun a => 1 ≤ a ∧ p * a + s ≤ n ∧ (n - s - p * a) % q = 0)).card : ℕ) : ℤ)) * (1 - X ^ p)
      = PowerSeries.mk fun n => if s + p ≤ n ∧ (n - s - p) % q = 0 then (1 : ℤ) else 0 := by
    ext n
    simp only [mul_sub, mul_one, map_sub, coeff_mul_X_pow', coeff_mk]
    by_cases h1 : p ≤ n
    · rw [if_pos h1]
      obtain ⟨m, rfl⟩ : ∃ m, n = m + p := ⟨n - p, by omega⟩
      rw [cnt_shift p q s m hp, Nat.add_sub_cancel]
      push_cast
      rw [add_sub_cancel_left]
      have e : m + p - s - p = m - s := by omega
      rw [e]
      by_cases hc : s ≤ m ∧ (m - s) % q = 0
      · rw [if_pos hc, if_pos ⟨by omega, hc.2⟩]
      · rw [if_neg hc, if_neg (fun h => hc ⟨by omega, h.2⟩)]
    · rw [if_neg h1, cnt_small p q s n (by omega), if_neg (by omega)]; simp
  rw [step1]
  ext n
  simp only [mul_sub, mul_one, map_sub, coeff_mul_X_pow', coeff_mk, coeff_X_pow]
  by_cases hA : s + p + q ≤ n
  · rw [if_pos (show q ≤ n by omega), if_neg (show n ≠ p + s by omega)]
    have e : n - s - p = (n - q - s - p) + q := by omega
    have e2 : n - q - s - p = n - q - s - p := rfl
    rw [e, Nat.add_mod_right]
    by_cases hc : (n - q - s - p) % q = 0
    · rw [if_pos ⟨by omega, hc⟩, if_pos ⟨by omega, by rw [show n - q - s - p = n - q - s - p from rfl]; omega⟩]; simp
    · rw [if_neg (fun h => hc h.2), if_neg (fun h => hc (by omega))]; simp
  · by_cases hB : s + p ≤ n
    · have hlt : n - s - p < q := by omega
      rw [Nat.mod_eq_of_lt hlt]
      have h0 : (if q ≤ n then (if s + p ≤ n - q ∧ (n - q - s - p) % q = 0 then (1 : ℤ) else 0) else 0) = 0 := by
        split_ifs with h3 h4 <;> first | rfl | omega
      rw [h0, sub_zero]
      by_cases he : n = p + s
      · rw [if_pos ⟨hB, by omega⟩, if_pos he]
      · rw [if_neg (by omega), if_neg he]
    · have h0 : (if q ≤ n then (if s + p ≤ n - q ∧ (n - q - s - p) % q = 0 then (1 : ℤ) else 0) else 0) = 0 := by
        split_ifs with h3 h4 <;> first | rfl | omega
      rw [h0, sub_zero, if_neg (by omega), if_neg (by omega)]


theorem alg (G1 G2 G3 : PowerSeries ℤ) (h1 : G1 * ((1 - X ^ 5) * (1 - X ^ 3)) = X ^ (5 + 0))
    (h2 : G2 * ((1 - X ^ 9) * (1 - X ^ 5)) = X ^ (9 + 0)) (h3 : G3 * ((1 - X ^ 2) * (1 - X ^ 15)) = X ^ (2 + 15)) :
    (X + G1 + G2 + G3) * (X ^ 23 - X ^ 21 + X ^ 20 - X ^ 18 + X ^ 17 - X ^ 15 - X ^ 8 + X ^ 6 - X ^ 5 + X ^ 3 - X ^ 2 + 1) = X * (X ^ 23 + X ^ 22 - X ^ 21 + X ^ 20 + 2 * X ^ 19 - X ^ 18 + X ^ 17 + 3 * X ^ 16 - 2 * X ^ 15
        + 3 * X ^ 13 - X ^ 12 + 2 * X ^ 10 - X ^ 9 + 2 * X ^ 7 - X ^ 5 + X ^ 4 + X ^ 3 - X ^ 2 + 1) := by
  linear_combination ((1 : PowerSeries ℤ) * X ^ 0 + (-1 : PowerSeries ℤ) * X ^ 2 + (2 : PowerSeries ℤ) * X ^ 3 + (-1 : PowerSeries ℤ) * X ^ 5 + (3 : PowerSeries ℤ) * X ^ 6 + (-1 : PowerSeries ℤ) * X ^ 7 + (-1 : PowerSeries ℤ) * X ^ 8 + (3 : PowerSeries ℤ) * X ^ 9 + (-1 : PowerSeries ℤ) * X ^ 10 + (2 : PowerSeries ℤ) * X ^ 12 + (-1 : PowerSeries ℤ) * X ^ 13 + (1 : PowerSeries ℤ) * X ^ 15) * h1 + ((1 : PowerSeries ℤ) * X ^ 0 + (-1 : PowerSeries ℤ) * X ^ 2 + (1 : PowerSeries ℤ) * X ^ 3 + (1 : PowerSeries ℤ) * X ^ 6 + (-1 : PowerSeries ℤ) * X ^ 7 + (1 : PowerSeries ℤ) * X ^ 9) * h2 + ((1 : PowerSeries ℤ) * X ^ 0 + (1 : PowerSeries ℤ) * X ^ 3 + (1 : PowerSeries ℤ) * X ^ 6) * h3

theorem rec_of_gf (f : ℕ → ℤ) (h : PowerSeries.mk f * (X ^ 23 - X ^ 21 + X ^ 20 - X ^ 18 + X ^ 17 - X ^ 15 - X ^ 8 + X ^ 6 - X ^ 5 + X ^ 3 - X ^ 2 + 1) = X * (X ^ 23 + X ^ 22 - X ^ 21 + X ^ 20 + 2 * X ^ 19 - X ^ 18 + X ^ 17 + 3 * X ^ 16 - 2 * X ^ 15
        + 3 * X ^ 13 - X ^ 12 + 2 * X ^ 10 - X ^ 9 + 2 * X ^ 7 - X ^ 5 + X ^ 4 + X ^ 3 - X ^ 2 + 1)) (n : ℕ) (hn : 24 < n) :
    f n = f (n - 2) - f (n - 3) + f (n - 5) - f (n - 6) + f (n - 8) + f (n - 15) - f (n - 17)
        + f (n - 18) - f (n - 20) + f (n - 21) - f (n - 23) := by
  have hc := congrArg (PowerSeries.coeff n) h
  have e : (PowerSeries.mk f * (X ^ 23 - X ^ 21 + X ^ 20 - X ^ 18 + X ^ 17 - X ^ 15 - X ^ 8 + X ^ 6 - X ^ 5 + X ^ 3 - X ^ 2 + 1)) = PowerSeries.mk f * X ^ 23 - PowerSeries.mk f * X ^ 21
      + PowerSeries.mk f * X ^ 20 - PowerSeries.mk f * X ^ 18 + PowerSeries.mk f * X ^ 17
      - PowerSeries.mk f * X ^ 15 - PowerSeries.mk f * X ^ 8 + PowerSeries.mk f * X ^ 6
      - PowerSeries.mk f * X ^ 5 + PowerSeries.mk f * X ^ 3 - PowerSeries.mk f * X ^ 2 + PowerSeries.mk f := by ring
  rw [e] at hc
  simp only [map_add, map_sub, coeff_mul_X_pow', coeff_mk] at hc
  have e2 : (PowerSeries.X : PowerSeries ℤ) * (X ^ 23 + X ^ 22 - X ^ 21 + X ^ 20 + 2 * X ^ 19 - X ^ 18 + X ^ 17 + 3 * X ^ 16 - 2 * X ^ 15
        + 3 * X ^ 13 - X ^ 12 + 2 * X ^ 10 - X ^ 9 + 2 * X ^ 7 - X ^ 5 + X ^ 4 + X ^ 3 - X ^ 2 + 1) = X ^ 24 + X ^ 23 - X ^ 22 + X ^ 21 + X ^ 20 + X ^ 20 - X ^ 19 + X ^ 18 + X ^ 17 + X ^ 17 + X ^ 17 - X ^ 16 - X ^ 16 + X ^ 14 + X ^ 14 + X ^ 14 - X ^ 13 + X ^ 11 + X ^ 11 - X ^ 10 + X ^ 8 + X ^ 8 - X ^ 6 + X ^ 5 + X ^ 4 - X ^ 3 + X ^ 1 := by ring
  rw [e2] at hc
  simp only [map_add, map_sub, coeff_X_pow] at hc
  simp (disch := omega) only [if_neg] at hc
  simp (disch := omega) only [if_pos] at hc
  linarith

theorem a_zero : OMA.S_oeis_a165125.a 0 = 0 := by decide

theorem a_one : OMA.S_oeis_a165125.a 1 = 1 := by decide

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a165125.main := by
  intro h1 h2
  have ha : ∀ n : ℕ, 2 ≤ n → (OMA.S_oeis_a165125.a n : ℤ) =
      ((((range (n + 1)).filter (fun a => 1 ≤ a ∧ 5 * a + 0 ≤ n ∧ (n - 0 - 5 * a) % 3 = 0)).card : ℕ) : ℤ)
      + ((((range (n + 1)).filter (fun a => 1 ≤ a ∧ 9 * a + 0 ≤ n ∧ (n - 0 - 9 * a) % 5 = 0)).card : ℕ) : ℤ)
      + ((((range (n + 1)).filter (fun a => 1 ≤ a ∧ 2 * a + 15 ≤ n ∧ (n - 15 - 2 * a) % 15 = 0)).card : ℕ) : ℤ) := by
    intro n hn
    have e := le_antisymm (h2 n hn) (h1 n hn)
    simp only [add_zero, Nat.sub_zero]
    rw [e]; push_cast; ring
  have key : (PowerSeries.mk fun n => if n = 0 then (0 : ℤ) else (OMA.S_oeis_a165125.a n : ℤ)) =
      X + (PowerSeries.mk fun n => ((((range (n + 1)).filter (fun a => 1 ≤ a ∧ 5 * a + 0 ≤ n ∧ (n - 0 - 5 * a) % 3 = 0)).card : ℕ) : ℤ)) + (PowerSeries.mk fun n => ((((range (n + 1)).filter (fun a => 1 ≤ a ∧ 9 * a + 0 ≤ n ∧ (n - 0 - 9 * a) % 5 = 0)).card : ℕ) : ℤ)) + (PowerSeries.mk fun n => ((((range (n + 1)).filter (fun a => 1 ≤ a ∧ 2 * a + 15 ≤ n ∧ (n - 15 - 2 * a) % 15 = 0)).card : ℕ) : ℤ)) := by
    ext n
    simp only [map_add, coeff_mk, coeff_X]
    rcases Nat.lt_or_ge n 2 with h | h
    · interval_cases n
      · rw [cnt_small 5 3 0 0 (by norm_num), cnt_small 9 5 0 0 (by norm_num), cnt_small 2 15 15 0 (by norm_num)]
        simp
      · rw [cnt_small 5 3 0 1 (by norm_num), cnt_small 9 5 0 1 (by norm_num), cnt_small 2 15 15 1 (by norm_num), a_one]
        simp
    · rw [if_neg (by omega), if_neg (by omega), ha n h]; ring
  have hgf : (PowerSeries.mk fun n => if n = 0 then (0 : ℤ) else (OMA.S_oeis_a165125.a n : ℤ)) *
      (X ^ 23 - X ^ 21 + X ^ 20 - X ^ 18 + X ^ 17 - X ^ 15 - X ^ 8 + X ^ 6 - X ^ 5 + X ^ 3 - X ^ 2 + 1) = X * (X ^ 23 + X ^ 22 - X ^ 21 + X ^ 20 + 2 * X ^ 19 - X ^ 18 + X ^ 17 + 3 * X ^ 16 - 2 * X ^ 15
        + 3 * X ^ 13 - X ^ 12 + 2 * X ^ 10 - X ^ 9 + 2 * X ^ 7 - X ^ 5 + X ^ 4 + X ^ 3 - X ^ 2 + 1) := by
    rw [key]
    exact alg _ _ _ (ps_cnt 5 3 0 (by norm_num) (by norm_num)) (ps_cnt 9 5 0 (by norm_num) (by norm_num))
      (ps_cnt 2 15 15 (by norm_num) (by norm_num))
  refine ⟨?_, ?_⟩
  · intro n hn
    have := rec_of_gf _ hgf n hn
    simp only [if_neg (show n ≠ 0 by omega), if_neg (show n - 2 ≠ 0 by omega), if_neg (show n - 3 ≠ 0 by omega),
      if_neg (show n - 5 ≠ 0 by omega), if_neg (show n - 6 ≠ 0 by omega), if_neg (show n - 8 ≠ 0 by omega),
      if_neg (show n - 15 ≠ 0 by omega), if_neg (show n - 17 ≠ 0 by omega), if_neg (show n - 18 ≠ 0 by omega),
      if_neg (show n - 20 ≠ 0 by omega), if_neg (show n - 21 ≠ 0 by omega), if_neg (show n - 23 ≠ 0 by omega)] at this
    exact this
  · exact hgf
end OMA.R_oeis_a165125_R1
