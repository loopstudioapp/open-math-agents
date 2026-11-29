import OMAReductions.R_oeis_a245621_R1

-- Reduction oeis-a245621.R1.H1.R1 of step oeis-a245621.R1.H1
-- Credit: @loopstudioapp

/-!
# Local obstructions for `u^3 + 8 u + 2 = 49 v^3`

Reducing the equation modulo 9, 13, 19 and 37 rules out most residue classes of `u`: only
`u mod 9 ∈ {5, 6, 7}`, `u mod 13 ∈ {0, 1, 2, 5, 7, 9, 10}`, `u mod 19 ∈ {1, 2, 6, 8, 10, 14, 15, 16, 18}` and
`u mod 37 ∈ {0, 3, 10, 11, 13, 14, 18, 19, 20, 22, 25, 28, 32, 33, 34, 35}` can carry a solution (about 3.7% of the classes mod 82251).
Each check is a finite computation in `ZMod m`. The surviving classes are left as three hypotheses,
one for each class of `u mod 9`.
-/

namespace OMA.R_oeis_a245621_R1_H1_R1

/-- The surviving classes with `u ≡ 5 (mod 9)`. -/
def H1 : Prop :=
  ∀ u v : ℕ, 4 ≤ u → u % 7 = 4 → 0 < v → v ≤ 2 * 10^26 → Nat.Coprime u v →
    u % 9 = 5 → (u % 13 = 0 ∨ u % 13 = 1 ∨ u % 13 = 2 ∨ u % 13 = 5 ∨ u % 13 = 7 ∨ u % 13 = 9 ∨ u % 13 = 10) →
    (u % 19 = 1 ∨ u % 19 = 2 ∨ u % 19 = 6 ∨ u % 19 = 8 ∨ u % 19 = 10 ∨ u % 19 = 14 ∨ u % 19 = 15 ∨ u % 19 = 16 ∨ u % 19 = 18) →
    (u % 37 = 0 ∨ u % 37 = 3 ∨ u % 37 = 10 ∨ u % 37 = 11 ∨ u % 37 = 13 ∨ u % 37 = 14 ∨ u % 37 = 18 ∨ u % 37 = 19 ∨ u % 37 = 20 ∨ u % 37 = 22 ∨ u % 37 = 25 ∨ u % 37 = 28 ∨ u % 37 = 32 ∨ u % 37 = 33 ∨ u % 37 = 34 ∨ u % 37 = 35) →
    u^3+8*u+2 ≠ 49*v^3

/-- The surviving classes with `u ≡ 6 (mod 9)`. -/
def H2 : Prop :=
  ∀ u v : ℕ, 4 ≤ u → u % 7 = 4 → 0 < v → v ≤ 2 * 10^26 → Nat.Coprime u v →
    u % 9 = 6 → (u % 13 = 0 ∨ u % 13 = 1 ∨ u % 13 = 2 ∨ u % 13 = 5 ∨ u % 13 = 7 ∨ u % 13 = 9 ∨ u % 13 = 10) →
    (u % 19 = 1 ∨ u % 19 = 2 ∨ u % 19 = 6 ∨ u % 19 = 8 ∨ u % 19 = 10 ∨ u % 19 = 14 ∨ u % 19 = 15 ∨ u % 19 = 16 ∨ u % 19 = 18) →
    (u % 37 = 0 ∨ u % 37 = 3 ∨ u % 37 = 10 ∨ u % 37 = 11 ∨ u % 37 = 13 ∨ u % 37 = 14 ∨ u % 37 = 18 ∨ u % 37 = 19 ∨ u % 37 = 20 ∨ u % 37 = 22 ∨ u % 37 = 25 ∨ u % 37 = 28 ∨ u % 37 = 32 ∨ u % 37 = 33 ∨ u % 37 = 34 ∨ u % 37 = 35) →
    u^3+8*u+2 ≠ 49*v^3

/-- The surviving classes with `u ≡ 7 (mod 9)`. -/
def H3 : Prop :=
  ∀ u v : ℕ, 4 ≤ u → u % 7 = 4 → 0 < v → v ≤ 2 * 10^26 → Nat.Coprime u v →
    u % 9 = 7 → (u % 13 = 0 ∨ u % 13 = 1 ∨ u % 13 = 2 ∨ u % 13 = 5 ∨ u % 13 = 7 ∨ u % 13 = 9 ∨ u % 13 = 10) →
    (u % 19 = 1 ∨ u % 19 = 2 ∨ u % 19 = 6 ∨ u % 19 = 8 ∨ u % 19 = 10 ∨ u % 19 = 14 ∨ u % 19 = 15 ∨ u % 19 = 16 ∨ u % 19 = 18) →
    (u % 37 = 0 ∨ u % 37 = 3 ∨ u % 37 = 10 ∨ u % 37 = 11 ∨ u % 37 = 13 ∨ u % 37 = 14 ∨ u % 37 = 18 ∨ u % 37 = 19 ∨ u % 37 = 20 ∨ u % 37 = 22 ∨ u % 37 = 25 ∨ u % 37 = 28 ∨ u % 37 = 32 ∨ u % 37 = 33 ∨ u % 37 = 34 ∨ u % 37 = 35) →
    u^3+8*u+2 ≠ 49*v^3

lemma c9 (u v : ℕ) (h : u^3+8*u+2 = 49*v^3) : u % 9 = 5 ∨ u % 9 = 6 ∨ u % 9 = 7 := by
  have h' : (u : ZMod 9)^3+8*(u : ZMod 9)+2 = 49*(v : ZMod 9)^3 := by
    exact_mod_cast congrArg (Nat.cast : ℕ → ZMod 9) h
  have key : ∀ a b : ZMod 9, a^3+8*a+2 = 49*b^3 → a.val = 5 ∨ a.val = 6 ∨ a.val = 7 := by decide
  have := key _ _ h'
  simpa only [ZMod.val_natCast] using this

lemma c13 (u v : ℕ) (h : u^3+8*u+2 = 49*v^3) : u % 13 = 0 ∨ u % 13 = 1 ∨ u % 13 = 2 ∨ u % 13 = 5 ∨ u % 13 = 7 ∨ u % 13 = 9 ∨ u % 13 = 10 := by
  have h' : (u : ZMod 13)^3+8*(u : ZMod 13)+2 = 49*(v : ZMod 13)^3 := by
    exact_mod_cast congrArg (Nat.cast : ℕ → ZMod 13) h
  have key : ∀ a b : ZMod 13, a^3+8*a+2 = 49*b^3 → a.val = 0 ∨ a.val = 1 ∨ a.val = 2 ∨ a.val = 5 ∨ a.val = 7 ∨ a.val = 9 ∨ a.val = 10 := by decide
  have := key _ _ h'
  simpa only [ZMod.val_natCast] using this

lemma c19 (u v : ℕ) (h : u^3+8*u+2 = 49*v^3) : u % 19 = 1 ∨ u % 19 = 2 ∨ u % 19 = 6 ∨ u % 19 = 8 ∨ u % 19 = 10 ∨ u % 19 = 14 ∨ u % 19 = 15 ∨ u % 19 = 16 ∨ u % 19 = 18 := by
  have h' : (u : ZMod 19)^3+8*(u : ZMod 19)+2 = 49*(v : ZMod 19)^3 := by
    exact_mod_cast congrArg (Nat.cast : ℕ → ZMod 19) h
  have key : ∀ a b : ZMod 19, a^3+8*a+2 = 49*b^3 → a.val = 1 ∨ a.val = 2 ∨ a.val = 6 ∨ a.val = 8 ∨ a.val = 10 ∨ a.val = 14 ∨ a.val = 15 ∨ a.val = 16 ∨ a.val = 18 := by decide
  have := key _ _ h'
  simpa only [ZMod.val_natCast] using this

lemma c37 (u v : ℕ) (h : u^3+8*u+2 = 49*v^3) : u % 37 = 0 ∨ u % 37 = 3 ∨ u % 37 = 10 ∨ u % 37 = 11 ∨ u % 37 = 13 ∨ u % 37 = 14 ∨ u % 37 = 18 ∨ u % 37 = 19 ∨ u % 37 = 20 ∨ u % 37 = 22 ∨ u % 37 = 25 ∨ u % 37 = 28 ∨ u % 37 = 32 ∨ u % 37 = 33 ∨ u % 37 = 34 ∨ u % 37 = 35 := by
  have h' : (u : ZMod 37)^3+8*(u : ZMod 37)+2 = 49*(v : ZMod 37)^3 := by
    exact_mod_cast congrArg (Nat.cast : ℕ → ZMod 37) h
  have key : ∀ a b : ZMod 37, a^3+8*a+2 = 49*b^3 → a.val = 0 ∨ a.val = 3 ∨ a.val = 10 ∨ a.val = 11 ∨ a.val = 13 ∨ a.val = 14 ∨ a.val = 18 ∨ a.val = 19 ∨ a.val = 20 ∨ a.val = 22 ∨ a.val = 25 ∨ a.val = 28 ∨ a.val = 32 ∨ a.val = 33 ∨ a.val = 34 ∨ a.val = 35 := by decide
  have := key _ _ h'
  simpa only [ZMod.val_natCast] using this

theorem main : H1 → H2 → H3 → OMA.R_oeis_a245621_R1.H1 := by
  intro h1 h2 h3
  unfold OMA.R_oeis_a245621_R1.H1
  intro u v hu h7 hv hb hc h
  have e13 := c13 u v h
  have e19 := c19 u v h
  have e37 := c37 u v h
  rcases c9 u v h with e | e | e
  · exact h1 u v hu h7 hv hb hc e e13 e19 e37 h
  · exact h2 u v hu h7 hv hb hc e e13 e19 e37 h
  · exact h3 u v hu h7 hv hb hc e e13 e19 e37 h

end OMA.R_oeis_a245621_R1_H1_R1
