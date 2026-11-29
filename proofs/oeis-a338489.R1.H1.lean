import OMAReductions.R_oeis_a338489_R1
import Mathlib

-- Step oeis-a338489.R1.H1: hypothesis H1 of reduction oeis-a338489.R1.
-- Credit: @loopstudioapp

/-! `f` is triangular exactly when `8 * f + 1` is a perfect square. One kernel computation runs
through `n < 500`, carrying `n!` along; for each `n` a Newton approximation `s` of the square
root certifies either `s * s = 8 * n! + 1` or `s * s < 8 * n! + 1 < (s + 1) * (s + 1)`, and the
answer is compared with the four listed indices. -/

namespace OMA.Step_oeis_a338489_R1_H1

/-- Newton iteration from above, with fuel. -/
def iter : ℕ → ℕ → ℕ → ℕ
  | 0, _, g => g
  | fuel + 1, m, g =>
    let g' := (g + m / g) / 2
    if g' < g then iter fuel m g' else g

/-- An approximate integer square root (no correctness is needed). -/
def rt (m : ℕ) : ℕ := iter 100 m (Nat.shiftLeft 1 (Nat.log2 m / 2 + 1))

/-- The square test with a certificate: `true` if `8 * f + 1` is a square, `false` if it lies
strictly between two consecutive squares, and no answer otherwise. -/
def sq (f : ℕ) : Option Bool :=
  let m := 8 * f + 1
  let s := rt m
  if s * s = m then some true
  else if s * s < m ∧ m < (s + 1) * (s + 1) then some false else none

theorem tri_iff (f : ℕ) : (∃ k : ℕ, f = k * (k + 1) / 2) ↔ ∃ s : ℕ, s * s = 8 * f + 1 := by
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨t, ht⟩ := Nat.even_mul_succ_self k
    have hf : f = t := by rw [hk, ht]; omega
    refine ⟨2 * k + 1, ?_⟩
    subst hf; nlinarith [ht]
  · rintro ⟨s, h⟩
    have hodd : Odd s := by
      rcases Nat.even_or_odd s with he | ho
      · exfalso
        have : Even (s * s) := he.mul_right s
        rw [h] at this
        rcases this with ⟨r, hr⟩
        omega
      · exact ho
    obtain ⟨k, hk⟩ := hodd
    refine ⟨k, ?_⟩
    have h2 : k * (k + 1) = 2 * f := by
      rw [hk] at h; nlinarith [h]
    omega

theorem sq_some (f : ℕ) (b : Bool) (h : sq f = some b) :
    ((∃ k : ℕ, f = k * (k + 1) / 2) ↔ b = true) := by
  rw [tri_iff]
  unfold sq at h
  simp only at h
  split_ifs at h with h1 h2
  · cases h; exact ⟨fun _ => rfl, fun _ => ⟨_, h1⟩⟩
  · cases h
    simp only [Bool.false_eq_true, iff_false, not_exists]
    intro t ht
    rcases lt_trichotomy t (rt (8 * f + 1)) with hl | he | hg
    · have := Nat.mul_self_lt_mul_self hl
      omega
    · subst he; omega
    · have : rt (8 * f + 1) + 1 ≤ t := hg
      have := Nat.mul_self_le_mul_self this
      omega

/-- `chk m n f` checks the indices `n, …, n + m - 1`, given `f = n!`. -/
def chk : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | m + 1, n, f =>
    (sq f == some (decide (n = 0 ∨ n = 1 ∨ n = 3 ∨ n = 5))) && chk m (n + 1) (f * (n + 1))

theorem chk_sound : ∀ m n : ℕ, chk m n n.factorial = true → ∀ j < m,
    ((∃ k : ℕ, (n + j).factorial = k * (k + 1) / 2) ↔
      n + j = 0 ∨ n + j = 1 ∨ n + j = 3 ∨ n + j = 5)
  | 0, _, _, j, hj => absurd hj (Nat.not_lt_zero j)
  | m + 1, n, h, j, hj => by
    unfold chk at h
    rw [Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    rcases j with _ | j
    · rw [Nat.add_zero]
      rw [beq_iff_eq] at h1
      rw [sq_some _ _ h1, decide_eq_true_iff]
    · have h2' : chk m (n + 1) (n + 1).factorial = true := by
        rw [Nat.factorial_succ, mul_comm]; exact h2
      have := chk_sound m (n + 1) h2' j (by omega)
      rw [show n + (j + 1) = n + 1 + j by omega]
      exact this

theorem all_ok : chk 500 0 1 = true := by decide +kernel

end OMA.Step_oeis_a338489_R1_H1

theorem OMA.solution : OMA.R_oeis_a338489_R1.H1 := by
  intro n hn
  have := OMA.Step_oeis_a338489_R1_H1.chk_sound 500 0 OMA.Step_oeis_a338489_R1_H1.all_ok n hn
  rw [Nat.zero_add] at this
  exact this
