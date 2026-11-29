import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
import Mathlib.NumberTheory.LucasPrimality

/-!
The class `a ≡ 488 (mod 976)` is impossible. Here `2^488 + 1` divides `2^a + 1`, and
`2^488 + 1 = 257 * q * Q` with `q = 1035817877926014488587133818491976759389034764353` prime
(FactorDB, fully factored). Then `q` is a simple prime of `n`, and `q + 1 = 2 * 3 * r` with
`r = 172636312987669081431188969748662793231505794059` prime, so `r` is simple too, and
`r + 1 = 4 * 3 * 5 * 11 * 28024637 * s`. On the other side `257 + 1 = 2 * 3 * 43` makes `43`
simple and `43 + 1 = 4 * 11`. So `11` divides both `43 + 1` and `r + 1`: two sources for a
simple prime, which the balance equation forbids (`facts`, third clause).
Primality of `q` and `r` is certified by Lucas (Pratt) certificates, checked with a
binary modular exponentiation evaluated by the kernel.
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

private theorem p23913791599 : Nat.Prime 23913791599 := by
  refine pratt 23913791599 3 [2, 3, 97, 41088989] (by norm_num) (by norm_num) (by norm_num) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem p30003977429 : Nat.Prime 30003977429 := by
  refine pratt 30003977429 2 [2, 2, 107, 1051, 66701] (by norm_num) (by norm_num) (by norm_num) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem p132025508897 : Nat.Prime 132025508897 := by
  refine pratt 132025508897 3 [2, 2, 2, 2, 2, 43, 1187, 80833] (by norm_num) (by norm_num) (by norm_num) ?_ (by decide +kernel) (by decide +kernel)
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

private theorem p29039512946627 : Nat.Prime 29039512946627 := by
  refine pratt 29039512946627 2 [2, 7, 13, 13, 7043, 1742677] (by norm_num) (by norm_num) (by norm_num) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem p39654649898881 : Nat.Prime 39654649898881 := by
  refine pratt 39654649898881 11 [2, 2, 2, 2, 2, 2, 2, 3, 5, 17, 103, 11795239] (by norm_num) (by norm_num) (by norm_num) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem p34905874893880942231853 : Nat.Prime 34905874893880942231853 := by
  refine pratt 34905874893880942231853 2 [2, 2, 11, 13, 20327, 22739, 132025508897] (by norm_num) (by norm_num) (by norm_num) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact p132025508897

private theorem p406910649418155548474076559 : Nat.Prime 406910649418155548474076559 := by
  refine pratt 406910649418155548474076559 3 [2, 3, 3, 19, 30003977429, 39654649898881] (by norm_num) (by norm_num) (by norm_num) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact p30003977429
  · exact p39654649898881

private theorem p981624360245576690649742817048370330199387 : Nat.Prime 981624360245576690649742817048370330199387 := by
  refine pratt 981624360245576690649742817048370330199387 2 [2, 3, 103, 1567, 29039512946627, 34905874893880942231853] (by norm_num) (by norm_num) (by norm_num) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact p29039512946627
  · exact p34905874893880942231853

private theorem p151170151477818810360060393825449030850705599 : Nat.Prime 151170151477818810360060393825449030850705599 := by
  refine pratt 151170151477818810360060393825449030850705599 11 [2, 7, 11, 981624360245576690649742817048370330199387] (by norm_num) (by norm_num) (by norm_num) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · norm_num
  · norm_num
  · norm_num
  · exact p981624360245576690649742817048370330199387

private theorem p172636312987669081431188969748662793231505794059 : Nat.Prime 172636312987669081431188969748662793231505794059 := by
  refine pratt 172636312987669081431188969748662793231505794059 2 [2, 571, 151170151477818810360060393825449030850705599] (by norm_num) (by norm_num) (by norm_num) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl|rfl|rfl
  · norm_num
  · norm_num
  · exact p151170151477818810360060393825449030850705599

private theorem p1035817877926014488587133818491976759389034764353 : Nat.Prime 1035817877926014488587133818491976759389034764353 := by
  refine pratt 1035817877926014488587133818491976759389034764353 3 [2, 2, 2, 2, 2, 2, 23, 29, 61, 40879, 23913791599, 406910649418155548474076559] (by norm_num) (by norm_num) (by norm_num) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact p23913791599
  · exact p406910649418155548474076559

end E1052Pratt

open E1052Pratt in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  refine ⟨0, fun n h hiff he b2 b3 hf hc hK b5 b7 b8 => ?_⟩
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
  have hK3 : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h' h'' => h' (Finset.mem_singleton.mp h'')
  obtain ⟨S1, S2, S3, -, -, -, -, -⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.facts hP hK3 E
  have hm : n.factorization 2 % (2 * 488) = 488 := by rw [ha]; omega
  have hd := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1.two_pow_add_one_dvd_of_odd_mul hm
  have R : ∀ x : ℕ, x ∣ 2 ^ 488 + 1 → x ∣ 2 ^ n.factorization 2 + 1 := fun x hx => hx.trans hd
  have g257 := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g43 := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
  have gq := S2 1035817877926014488587133818491976759389034764353 p1035817877926014488587133818491976759389034764353
    (by norm_num) (hnz (by norm_num)) (R _ (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have gr := S1 172636312987669081431188969748662793231505794059 p172636312987669081431188969748662793231505794059
    (by norm_num) (hnz (by norm_num)) _ gq (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) _ gr 43 g43
    (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (by norm_num)) (by norm_num)
