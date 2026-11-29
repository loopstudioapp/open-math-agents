import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
import Mathlib.NumberTheory.LucasPrimality

/-!
The class `a ≡ 424 (mod 848)` is impossible. Here `2^424 + 1` divides `2^a + 1`, and
`2^424 + 1 = 257 * 1697 * q` with `q` the 122-digit prime below (FactorDB, fully factored).
So `q` is a simple prime of `n`. `q + 1 = 2 * 3 * 1129 * m` makes `1129` simple,
`1129 + 1 = 2 * 5 * 113` makes `113` simple, and `113 + 1 = 2 * 3 * 19` makes `19` simple.
Now `5` divides both `1129 + 1` and `19 + 1`: two sources for a simple prime, which the
balance equation forbids (`facts`, third clause).
The primality of `q` is certified by a Lucas (Pratt) certificate (factorizations of the
`p - 1` from FactorDB), checked with a fuel-based binary modular power evaluated by `decide +kernel`.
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

private theorem pratt (p a : ℕ) (L : List ℕ) (hp : 2 ≤ p) (hb : p < 2 ^ 512)
    (hL : L.prod = p - 1) (hLp : ∀ x ∈ L, x.Prime)
    (ha : pm p 512 a (p - 1) = 1) (hd : ∀ x ∈ L, pm p 512 a ((p - 1) / x) ≠ 1) : p.Prime := by
  apply lucas_primality p (a : ZMod p)
  · rw [cast_eq_one hp, ← pm_eq p 512 a (p - 1) (by omega)]
    exact ha
  · intro q hq hqd h
    have hqL : q ∈ L := mem_of_dvd_prod hq L hLp (hL ▸ hqd)
    apply hd q hqL
    rw [cast_eq_one hp] at h
    rw [pm_eq p 512 a _ (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))]
    exact h

private theorem p59593691 : Nat.Prime 59593691 := by
  refine pratt 59593691 2 [2, 5, 13, 19, 23, 1049] (by norm_num) (by decide +kernel) (by norm_num) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem p212312431 : Nat.Prime 212312431 := by
  refine pratt 212312431 3 [2, 3, 3, 5, 11, 214457] (by norm_num) (by decide +kernel) (by norm_num) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem p205719441953 : Nat.Prime 205719441953 := by
  refine pratt 205719441953 3 [2, 2, 2, 2, 2, 2711, 2371351] (by norm_num) (by decide +kernel) (by norm_num) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem p7070469846317 : Nat.Prime 7070469846317 := by
  refine pratt 7070469846317 2 [2, 2, 85819, 20597041] (by norm_num) (by decide +kernel) (by norm_num) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem p195748758767437 : Nat.Prime 195748758767437 := by
  refine pratt 195748758767437 5 [2, 2, 3, 7, 77069, 30237091] (by norm_num) (by decide +kernel) (by norm_num) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem p4382485688481880477 : Nat.Prime 4382485688481880477 := by
  refine pratt 4382485688481880477 5 [2, 2, 3, 7, 7, 7, 47, 97, 3919, 59593691] (by norm_num) (by decide +kernel) (by norm_num) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact p59593691

private theorem p601209015715120237651 : Nat.Prime 601209015715120237651 := by
  refine pratt 601209015715120237651 3 [2, 3, 3, 5, 5, 127, 659, 647617, 24649357] (by norm_num) (by decide +kernel) (by norm_num) ?_ (by decide +kernel) (by decide +kernel)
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
  · norm_num
  · norm_num

private theorem p4664179543917902803696459 : Nat.Prime 4664179543917902803696459 := by
  refine pratt 4664179543917902803696459 3 [2, 3, 3, 431, 601209015715120237651] (by norm_num) (by decide +kernel) (by norm_num) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact p601209015715120237651

private theorem p6542463879821190980177083 : Nat.Prime 6542463879821190980177083 := by
  refine pratt 6542463879821190980177083 2 [2, 3, 3, 197, 421, 4382485688481880477] (by norm_num) (by decide +kernel) (by norm_num) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact p4382485688481880477

private theorem p143934205356066201563895827 : Nat.Prime 143934205356066201563895827 := by
  refine pratt 143934205356066201563895827 2 [2, 11, 6542463879821190980177083] (by norm_num) (by decide +kernel) (by norm_num) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl|rfl|rfl
  · norm_num
  · norm_num
  · exact p6542463879821190980177083

private theorem p248411481702484405280107514962673 : Nat.Prime 248411481702484405280107514962673 := by
  refine pratt 248411481702484405280107514962673 3 [2, 2, 2, 2, 31, 12437, 205719441953, 195748758767437] (by norm_num) (by decide +kernel) (by norm_num) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact p205719441953
  · exact p195748758767437

private theorem p364952804762350789652056388335706085906866537730605804378200398905343501574125893607188953728622142057 : Nat.Prime 364952804762350789652056388335706085906866537730605804378200398905343501574125893607188953728622142057 := by
  refine pratt 364952804762350789652056388335706085906866537730605804378200398905343501574125893607188953728622142057 3 [2, 2, 2, 7, 5527, 7070469846317, 4664179543917902803696459, 143934205356066201563895827, 248411481702484405280107514962673] (by norm_num) (by decide +kernel) (by norm_num) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact p7070469846317
  · exact p4664179543917902803696459
  · exact p143934205356066201563895827
  · exact p248411481702484405280107514962673

private theorem p99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602273 : Nat.Prime 99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602273 := by
  refine pratt 99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602273 3 [2, 2, 2, 2, 2, 53, 281, 2690041, 212312431, 364952804762350789652056388335706085906866537730605804378200398905343501574125893607188953728622142057] (by norm_num) (by decide +kernel) (by norm_num) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact p212312431
  · exact p364952804762350789652056388335706085906866537730605804378200398905343501574125893607188953728622142057
end E1052Pratt

open E1052Pratt in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have hK3 : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h' h'' => h' (Finset.mem_singleton.mp h'')
  obtain ⟨S1, S2, S3, -, -, S6, -, -⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.facts hP hK3 E
  have hm : n.factorization 2 % (2 * 424) = 424 := by rw [ha]; omega
  have hd := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1.two_pow_add_one_dvd_of_odd_mul hm
  have R : ∀ x : ℕ, x ∣ 2 ^ 424 + 1 → x ∣ 2 ^ n.factorization 2 + 1 := fun x hx => hx.trans hd
  have gq := S2 99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602273
    p99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602273
    (by norm_num) (hnz (by norm_num)) (R _ (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have g1129 := S1 1129 (by norm_num) (by norm_num) (hnz (by norm_num)) _ gq (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have g113 := S1 113 (by norm_num) (by norm_num) (hnz (by norm_num)) _ g1129 (by norm_num)
  have g19 := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) _ g113 (by norm_num)
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) _ g1129 _ g19 (by norm_num) (by norm_num)) (by norm_num)
