import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib.NumberTheory.LucasPrimality

/-!
The class `a ≡ 332 (mod 664)` is impossible when the exponent of 3 is 7. Here `2^332 + 1`
divides `2^a + 1`, and `2^332 + 1` has the prime factors `11953` and
`q = 14767689550320172808742174828062347720350769` (FactorDB). Both are simple primes of `n`.
`11953 + 1 = 2 * 43 * 139` makes `139` simple, and `5` divides both `139 + 1` and `q + 1`:
two sources for a simple prime, which the balance equation forbids (`facts`, third clause).
Primality of `q` is certified by a Lucas (Pratt) certificate, checked with a
fuel-based binary modular power evaluated by `decide +kernel`.
-/
namespace E1052Pratt

/-- Binary modular exponentiation with explicit fuel. -/
private def pm (m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1 % m
  | f + 1, b, e => if e = 0 then 1 % m else
      (if e % 2 = 1 then b % m else 1) * pm m f (b * b % m) (e / 2) % m

private theorem pm_eq (m : ℕ) : ∀ f b e : ℕ, e < 2 ^ f → pm m f b e = b ^ e % m := by
  intro f
  induction f with
  | zero =>
    intro b e he
    have : e = 0 := by simpa using he
    subst this; simp [pm]
  | succ f ih =>
    intro b e he
    by_cases h0 : e = 0
    · subst h0; simp [pm]
    · have he2 : e / 2 < 2 ^ f := by
        rw [pow_succ] at he; omega
      simp only [pm, h0, if_false]
      have hsplit : b ^ e = b ^ (e % 2) * (b * b) ^ (e / 2) := by
        rw [← pow_two, ← pow_mul, ← pow_add]; congr 1; omega
      rw [ih _ _ he2, hsplit, Nat.mul_mod (b ^ (e % 2)), Nat.pow_mod (b * b) (e / 2) m]
      by_cases h1 : e % 2 = 1
      · rw [if_pos h1, h1, pow_one]
      · rw [if_neg h1, show e % 2 = 0 by omega, pow_zero, Nat.mod_mul_mod]

private theorem mem_of_dvd_prod {q : ℕ} (hq : q.Prime) :
    ∀ L : List ℕ, (∀ x ∈ L, x.Prime) → q ∣ L.prod → q ∈ L := by
  intro L
  induction L with
  | nil => intro _ h; simp at h; exact absurd h hq.one_lt.ne'
  | cons x L ih =>
    intro hL h
    rw [List.prod_cons] at h
    rcases (Nat.Prime.dvd_mul hq).mp h with h | h
    · have := (Nat.prime_dvd_prime_iff_eq hq (hL x (by simp))).mp h
      simp [this]
    · exact List.mem_cons_of_mem _ (ih (fun y hy => hL y (List.mem_cons_of_mem _ hy)) h)

private theorem cast_eq_one {p k a : ℕ} (hp : 2 ≤ p) :
    ((a : ZMod p) ^ k = 1) ↔ a ^ k % p = 1 := by
  rw [← Nat.cast_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff', Nat.one_mod_eq_one.mpr (by omega)]

private theorem pratt (p a : ℕ) (L : List ℕ) (hp : 2 ≤ p) (hb : p < 2 ^ 200)
    (hL : L.prod = p - 1) (hLp : ∀ x ∈ L, x.Prime)
    (ha : pm p 200 a (p - 1) = 1) (hd : ∀ x ∈ L, pm p 200 a ((p - 1) / x) ≠ 1) : p.Prime := by
  apply lucas_primality p (a : ZMod p)
  · rw [cast_eq_one hp, ← pm_eq p 200 a (p - 1) (by omega)]
    exact ha
  · intro q hq hqd h
    have hqL : q ∈ L := mem_of_dvd_prod hq L hLp (hL ▸ hqd)
    apply hd q hqL
    rw [cast_eq_one hp] at h
    rw [pm_eq p 200 a _ (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))]
    exact h

private theorem p490520489 : Nat.Prime 490520489 := by
  refine pratt 490520489 3 [2, 2, 2, 5233, 11717] (by norm_num) (by norm_num) (by norm_num) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem p859638761 : Nat.Prime 859638761 := by
  refine pratt 859638761 3 [2, 2, 2, 5, 37, 580837] (by norm_num) (by norm_num) (by norm_num) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem p6877110089 : Nat.Prime 6877110089 := by
  refine pratt 6877110089 3 [2, 2, 2, 859638761] (by norm_num) (by norm_num) (by norm_num) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · norm_num
  · norm_num
  · norm_num
  · exact p859638761

private theorem p715219449257 : Nat.Prime 715219449257 := by
  refine pratt 715219449257 3 [2, 2, 2, 13, 6877110089] (by norm_num) (by norm_num) (by norm_num) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact p6877110089

private theorem p53807065687951 : Nat.Prime 53807065687951 := by
  refine pratt 53807065687951 6 [2, 3, 5, 5, 47, 131, 257, 226697] (by norm_num) (by norm_num) (by norm_num) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem p692709477974487648734443327 : Nat.Prime 692709477974487648734443327 := by
  refine pratt 692709477974487648734443327 3 [2, 3, 3, 715219449257, 53807065687951] (by norm_num) (by norm_num) (by norm_num) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl
  · norm_num
  · norm_num
  · norm_num
  · exact p715219449257
  · exact p53807065687951

private theorem p14767689550320172808742174828062347720350769 : Nat.Prime 14767689550320172808742174828062347720350769 := by
  refine pratt 14767689550320172808742174828062347720350769 7 [2, 2, 2, 2, 3, 83, 10909, 490520489, 692709477974487648734443327] (by norm_num) (by norm_num) (by norm_num) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact p490520489
  · exact p692709477974487648734443327

end E1052Pratt

open E1052Pratt in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  refine ⟨0, fun n h hiff he => ?_⟩
  intros
  exfalso
  have hn0 : n ≠ 0 := h.2.ne'
  have hsimple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun he' =>
      hr3 ((hiff r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr he'⟩)
    omega
  have h3n : 3 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩
  have ha : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  obtain ⟨hP, E⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.kernel_balance_one h h3pf (by norm_num) hsimple
  rw [he] at E
  have hK3 : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 7 → c ∈ ({3} : Finset ℕ) :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h' h'' => h' (Finset.mem_singleton.mp h'')
  obtain ⟨S1, S2, S3, -, -, -, -, -⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.facts hP hK3 E
  have hm : n.factorization 2 % (2 * 332) = 332 := by rw [ha]; omega
  have hd := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1.two_pow_add_one_dvd_of_odd_mul hm
  have R : ∀ x : ℕ, x ∣ 2 ^ 332 + 1 → x ∣ 2 ^ n.factorization 2 + 1 := fun x hx => hx.trans hd
  have g14767689550320172808742174828062347720350769 := S2 14767689550320172808742174828062347720350769 p14767689550320172808742174828062347720350769 (by norm_num) (hnz (by norm_num)) (R _ (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g11953 := S2 11953 (by norm_num) (by norm_num) (hnz (by norm_num)) (R _ (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g139 := S1 139 (by norm_num) (by norm_num) (hnz (by norm_num)) _ g11953 (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) _ g14767689550320172808742174828062347720350769 _ g139 (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (Nat.dvd_of_mod_eq_zero (by decide +kernel))) (by norm_num)

