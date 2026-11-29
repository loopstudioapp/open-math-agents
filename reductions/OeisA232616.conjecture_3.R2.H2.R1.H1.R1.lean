import OMAReductions.R_OeisA232616_conjecture_3_R2_H2_R1

/-!
Reduction OeisA232616.conjecture_3.R2.H2.R1.H1.R1 of step OeisA232616.conjecture_3.R2.H2.R1.H1
(d^(n-2) a^n + t is never a square when n = d^2 t is odd).

Credit: @loopstudioapp

Here n = d^2 t is odd, so d and t are odd and n is at least 9. Work modulo 8. For odd u and odd
exponent e we have u^e = u (mod 8), because u^2 = 1 (mod 8). For even a we have a^n = 0 (mod 8).
Squares are 0, 1 or 4 mod 8.

* If a is even, the left side is t (mod 8). As t is odd, this forces t = 1 (mod 8) (H1).
* If a is odd, the left side is d a + t (mod 8). This is even, so it must be 0 or 4 mod 8,
  that is d a + t = 0 (mod 4) (H2).

All other residue classes are ruled out.
-/

namespace OMA.R_OeisA232616_conjecture_3_R2_H2_R1_H1_R1

/-- The surviving classes with a even: then t = 1 (mod 8). -/
def H1 : Prop := ∀ d a b t : ℕ, 1 < d → 0 < a → 0 < b → 0 < t →
  a.Coprime b → let n := d^2*t
  n.Coprime 2 → 2 ∣ a → t % 8 = 1 → d^(n-2)*a^n+t ≠ b^2

/-- The surviving classes with a odd: then d a + t = 0 (mod 4). -/
def H2 : Prop := ∀ d a b t : ℕ, 1 < d → 0 < a → 0 < b → 0 < t →
  a.Coprime b → let n := d^2*t
  n.Coprime 2 → a % 2 = 1 → (d*a+t) % 4 = 0 → d^(n-2)*a^n+t ≠ b^2

lemma odd_pow8 (d k : ℕ) (hd : d % 2 = 1) : d ^ (2*k+1) % 8 = d % 8 := by
  have h2 : d^2 % 8 = 1 := by
    have : d % 8 = 1 ∨ d % 8 = 3 ∨ d % 8 = 5 ∨ d % 8 = 7 := by omega
    rw [Nat.pow_mod]
    rcases this with h|h|h|h <;> rw [h]
  rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod, h2, one_pow]
  simp

lemma even_pow8 (a N : ℕ) (ha : 2 ∣ a) (hN : 3 ≤ N) : a ^ N % 8 = 0 := by
  apply Nat.mod_eq_zero_of_dvd
  have : (8:ℕ) = 2^3 := by norm_num
  rw [this]
  exact (pow_dvd_pow_of_dvd ha 3).trans (pow_dvd_pow a hN)

lemma sq8 (b : ℕ) : b^2 % 8 = 0 ∨ b^2 % 8 = 1 ∨ b^2 % 8 = 4 := by
  obtain ⟨r, hr, hbr⟩ : ∃ r, r < 8 ∧ b % 8 = r := ⟨_, Nat.mod_lt _ (by norm_num), rfl⟩
  rw [Nat.pow_mod, hbr]
  interval_cases r <;> decide

theorem main : H1 → H2 → OMA.R_OeisA232616_conjecture_3_R2_H2_R1.H1 := by
  intro h1 h2 d a b t hd ha hb ht hab
  dsimp only at h1 h2 ⊢
  intro hn heq
  have hnd : ¬ 2 ∣ d^2*t := fun h => by
    have := Nat.Coprime.coprime_dvd_left h hn
    norm_num at this
  have hNo : (d^2*t) % 2 = 1 := by omega
  have hdm : d % 2 = 1 := by
    by_contra hc
    exact hnd (dvd_mul_of_dvd_left (dvd_pow (by omega : 2 ∣ d) two_ne_zero) t)
  have htm : t % 2 = 1 := by
    by_contra hc
    exact hnd (Dvd.dvd.mul_left (by omega : 2 ∣ t) _)
  have hd2 : 9 ≤ d^2 := by nlinarith [show 3 ≤ d by omega]
  have hN : 9 ≤ d^2*t := le_trans hd2 (Nat.le_mul_of_pos_right _ ht)
  have e1 : d^(d^2*t-2) % 8 = d % 8 := by
    rw [show d^2*t-2 = 2*((d^2*t-3)/2)+1 by omega]
    exact odd_pow8 d _ hdm
  have hb2 := sq8 b
  have hmod : (d^(d^2*t-2)*a^(d^2*t)+t) % 8 = b^2 % 8 := by rw [heq]
  rw [Nat.add_mod, Nat.mul_mod, e1] at hmod
  rcases Nat.even_or_odd a with hae | hao
  · have a0 : a^(d^2*t) % 8 = 0 := even_pow8 a _ (even_iff_two_dvd.mp hae) (by omega)
    rw [a0] at hmod
    exact h1 d a b t hd ha hb ht hab hn (even_iff_two_dvd.mp hae) (by simp at hmod; omega) heq
  · have ham : a % 2 = 1 := Nat.odd_iff.mp hao
    have e2 : a^(d^2*t) % 8 = a % 8 := by
      rw [show d^2*t = 2*((d^2*t-1)/2)+1 by omega]
      exact odd_pow8 a _ ham
    rw [e2, ← Nat.mul_mod] at hmod
    refine h2 d a b t hd ha hb ht hab hn ham ?_ heq
    have hX : (d * a) % 2 = 1 := Nat.odd_iff.mp (Nat.odd_mul.mpr ⟨Nat.odd_iff.mpr hdm, hao⟩)
    generalize d * a = X at hmod hX ⊢
    omega

end OMA.R_OeisA232616_conjecture_3_R2_H2_R1_H1_R1
