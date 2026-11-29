import OMAReductions.R_OeisA232616_conjecture_3_R1_H1_R1

/-!
Reduction OeisA232616.conjecture_3.R1.H1.R1.H1.R1 of step OeisA232616.conjecture_3.R1.H1.R1.H1
(x even, n = 1 mod 8: x^n + n is never a square).

Credit: @loopstudioapp

Since n is odd, a^n = a in ZMod 3, and since n = 1 (mod 4), a^n = a in ZMod 5 (Fermat). So
x^n + n = z^2 forces x + n to be a square modulo 3 and modulo 5, which a finite computation in
ZMod 3 and ZMod 5 turns into (x + n) mod 3 in {0, 1} and (x + n) mod 5 in {0, 1, 4}. This rules
out 9 of the 15 classes of x + n mod 15. The rest is split by (x + n) mod 3 into H1 and H2.
-/

namespace OMA.R_OeisA232616_conjecture_3_R1_H1_R1_H1_R1

/-- The surviving classes with x + n = 0 (mod 3). -/
def H1 : Prop :=
  ∀ x z n : ℕ, 1 < x → 1 < z → 1 < n → ¬ 2 ∣ n → Even x → n % 8 = 1 →
    (x + n) % 3 = 0 → ((x + n) % 5 = 0 ∨ (x + n) % 5 = 1 ∨ (x + n) % 5 = 4) →
    x ^ n + n ≠ z ^ 2

/-- The surviving classes with x + n = 1 (mod 3). -/
def H2 : Prop :=
  ∀ x z n : ℕ, 1 < x → 1 < z → 1 < n → ¬ 2 ∣ n → Even x → n % 8 = 1 →
    (x + n) % 3 = 1 → ((x + n) % 5 = 0 ∨ (x + n) % 5 = 1 ∨ (x + n) % 5 = 4) →
    x ^ n + n ≠ z ^ 2

lemma pow3 (a : ZMod 3) (m : ℕ) : a ^ (2 * m + 1) = a := by
  induction m with
  | zero => simp
  | succ m ih =>
    have key : ∀ b : ZMod 3, b * b ^ 2 = b := by decide
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by ring, pow_add, ih, key]

lemma pow5 (a : ZMod 5) (m : ℕ) : a ^ (4 * m + 1) = a := by
  induction m with
  | zero => simp
  | succ m ih =>
    have key : ∀ b : ZMod 5, b * b ^ 4 = b := by decide
    rw [show 4 * (m + 1) + 1 = (4 * m + 1) + 4 by ring, pow_add, ih, key]

lemma c3 (x z n : ℕ) (hn : n % 2 = 1) (h : x ^ n + n = z ^ 2) :
    (x + n) % 3 = 0 ∨ (x + n) % 3 = 1 := by
  have e : ((x + n : ℕ) : ZMod 3) = (z : ZMod 3) ^ 2 := by
    have hc := congrArg (Nat.cast : ℕ → ZMod 3) h
    push_cast at hc ⊢
    rw [← hc, show n = 2 * (n / 2) + 1 by omega, pow3]
  have key : ∀ s c : ZMod 3, s = c ^ 2 → s.val = 0 ∨ s.val = 1 := by decide
  simpa only [ZMod.val_natCast] using key _ _ e

lemma c5 (x z n : ℕ) (hn : n % 4 = 1) (h : x ^ n + n = z ^ 2) :
    (x + n) % 5 = 0 ∨ (x + n) % 5 = 1 ∨ (x + n) % 5 = 4 := by
  have e : ((x + n : ℕ) : ZMod 5) = (z : ZMod 5) ^ 2 := by
    have hc := congrArg (Nat.cast : ℕ → ZMod 5) h
    push_cast at hc ⊢
    rw [← hc, show n = 4 * (n / 4) + 1 by omega, pow5]
  have key : ∀ s c : ZMod 5, s = c ^ 2 → s.val = 0 ∨ s.val = 1 ∨ s.val = 4 := by decide
  simpa only [ZMod.val_natCast] using key _ _ e

theorem main : H1 → H2 → OMA.R_OeisA232616_conjecture_3_R1_H1_R1.H1 := by
  intro h1 h2
  unfold OMA.R_OeisA232616_conjecture_3_R1_H1_R1.H1
  intro x z n hx hz hn hn2 he h8 heq
  have a5 := c5 x z n (by omega) heq
  rcases c3 x z n (by omega) heq with a3 | a3
  · exact h1 x z n hx hz hn hn2 he h8 a3 a5 heq
  · exact h2 x z n hx hz hn hn2 he h8 a3 a5 heq

end OMA.R_OeisA232616_conjecture_3_R1_H1_R1_H1_R1
