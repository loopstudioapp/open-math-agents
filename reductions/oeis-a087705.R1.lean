import OMAStatements.S_oeis_a087705

/-!
Reduction oeis-a087705.R1 of A087705 (iterate x -> (5/3) * floor(x) from n).

On integers the orbit is c -> floor(5c/3), and the next iterate is an integer exactly after a
multiple of 3.  Writing n = 81b + s, the first three floors are uniform in b (the coefficient
of b stays divisible by 3).  This settles 65 of the 81 classes of n mod 81 within one to four
steps, and the integer reached exceeds n.  The sixteen classes
s = 1, 10, 16, 17, 25, 26, 32, 41, 43, 52, 55, 59, 64, 68, 71, 80 are left, four per hypothesis.
-/

namespace OMA.R_oeis_a087705_R1

open OMA.S_oeis_a087705

/-- The classes n = 1, 10, 16, 17 (mod 81). -/
def H1 : Prop := ∀ n : ℕ, 2 ≤ n → (n % 81 = 1 ∨ n % 81 = 10 ∨ n % 81 = 16 ∨ n % 81 = 17) →
  ∃ m : ℕ, (f^[m] n).den = 1 ∧ (n : ℚ) < f^[m] n

/-- The classes n = 25, 26, 32, 41 (mod 81). -/
def H2 : Prop := ∀ n : ℕ, 2 ≤ n → (n % 81 = 25 ∨ n % 81 = 26 ∨ n % 81 = 32 ∨ n % 81 = 41) →
  ∃ m : ℕ, (f^[m] n).den = 1 ∧ (n : ℚ) < f^[m] n

/-- The classes n = 43, 52, 55, 59 (mod 81). -/
def H3 : Prop := ∀ n : ℕ, 2 ≤ n → (n % 81 = 43 ∨ n % 81 = 52 ∨ n % 81 = 55 ∨ n % 81 = 59) →
  ∃ m : ℕ, (f^[m] n).den = 1 ∧ (n : ℚ) < f^[m] n

/-- The classes n = 64, 68, 71, 80 (mod 81). -/
def H4 : Prop := ∀ n : ℕ, 2 ≤ n → (n % 81 = 64 ∨ n % 81 = 68 ∨ n % 81 = 71 ∨ n % 81 = 80) →
  ∃ m : ℕ, (f^[m] n).den = 1 ∧ (n : ℚ) < f^[m] n

lemma f_natCast (n : ℕ) : f (n : ℚ) = 5 / 3 * (n : ℚ) := by
  unfold f
  rw [Int.floor_natCast, Int.cast_natCast]

lemma f_floor (c : ℤ) (q : ℚ) (h1 : (c : ℚ) ≤ q) (h2 : q < (c : ℚ) + 1) :
    f q = 5 / 3 * (c : ℚ) := by
  unfold f
  rw [Int.floor_eq_iff.mpr ⟨h1, h2⟩]

lemma fin_int (n : ℕ) (x : ℚ) (m : ℤ) (hx : x = (m : ℚ)) (hm : (n : ℤ) < m) :
    x.den = 1 ∧ (n : ℚ) < x := by
  subst hx
  refine ⟨Rat.den_intCast m, ?_⟩
  exact_mod_cast hm

lemma chain1 (n : ℕ) : (f^[1]) (n : ℚ) = 5 / 3 * (n : ℚ) := by
  rw [show (f^[1]) (n : ℚ) = f (n : ℚ) from rfl, f_natCast]

lemma chain2 (n : ℕ) (c1 : ℤ)
    (h1a : (c1 : ℚ) ≤ 5 / 3 * (n : ℚ)) (h1b : 5 / 3 * (n : ℚ) < (c1 : ℚ) + 1) :
    (f^[2]) (n : ℚ) = 5 / 3 * (c1 : ℚ) := by
  rw [show (f^[2]) (n : ℚ) = f (f (n : ℚ)) from rfl, f_natCast, f_floor c1 _ h1a h1b]

lemma chain3 (n : ℕ) (c1 c2 : ℤ)
    (h1a : (c1 : ℚ) ≤ 5 / 3 * (n : ℚ)) (h1b : 5 / 3 * (n : ℚ) < (c1 : ℚ) + 1)
    (h2a : (c2 : ℚ) ≤ 5 / 3 * (c1 : ℚ)) (h2b : 5 / 3 * (c1 : ℚ) < (c2 : ℚ) + 1) :
    (f^[3]) (n : ℚ) = 5 / 3 * (c2 : ℚ) := by
  rw [show (f^[3]) (n : ℚ) = f (f (f (n : ℚ))) from rfl, f_natCast, f_floor c1 _ h1a h1b,
    f_floor c2 _ h2a h2b]

lemma chain4 (n : ℕ) (c1 c2 c3 : ℤ)
    (h1a : (c1 : ℚ) ≤ 5 / 3 * (n : ℚ)) (h1b : 5 / 3 * (n : ℚ) < (c1 : ℚ) + 1)
    (h2a : (c2 : ℚ) ≤ 5 / 3 * (c1 : ℚ)) (h2b : 5 / 3 * (c1 : ℚ) < (c2 : ℚ) + 1)
    (h3a : (c3 : ℚ) ≤ 5 / 3 * (c2 : ℚ)) (h3b : 5 / 3 * (c2 : ℚ) < (c3 : ℚ) + 1) :
    (f^[4]) (n : ℚ) = 5 / 3 * (c3 : ℚ) := by
  rw [show (f^[4]) (n : ℚ) = f (f (f (f (n : ℚ)))) from rfl, f_natCast, f_floor c1 _ h1a h1b,
    f_floor c2 _ h2a h2b, f_floor c3 _ h3a h3b]

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a087705.main := by
  intro h1 h2 h3 h4 n hn
  obtain ⟨b, s, hs, rfl⟩ : ∃ b s, s < 81 ∧ n = 81 * b + s :=
    ⟨n / 81, n % 81, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod n 81).symm⟩
  interval_cases s
  · refine ⟨1, fin_int _ _ (135 * b + 0) ?_ (by push_cast; omega)⟩
    rw [chain1]
    push_cast; ring
  · exact h1 _ hn (by omega)
  · refine ⟨2, fin_int _ _ (225 * b + 5) ?_ (by push_cast; omega)⟩
    rw [chain2 _ (135 * b + 3)
      (by push_cast; linarith) (by push_cast; linarith)]
    push_cast; ring
  · refine ⟨1, fin_int _ _ (135 * b + 5) ?_ (by push_cast; omega)⟩
    rw [chain1]
    push_cast; ring
  · refine ⟨2, fin_int _ _ (225 * b + 10) ?_ (by push_cast; omega)⟩
    rw [chain2 _ (135 * b + 6)
      (by push_cast; linarith) (by push_cast; linarith)]
    push_cast; ring
  · refine ⟨4, fin_int _ _ (625 * b + 35) ?_ (by push_cast; omega)⟩
    rw [chain4 _ (135 * b + 8) (225 * b + 13) (375 * b + 21)
      (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)]
    push_cast; ring
  · refine ⟨1, fin_int _ _ (135 * b + 10) ?_ (by push_cast; omega)⟩
    rw [chain1]
    push_cast; ring
  · refine ⟨3, fin_int _ _ (375 * b + 30) ?_ (by push_cast; omega)⟩
    rw [chain3 _ (135 * b + 11) (225 * b + 18)
      (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)]
    push_cast; ring
  · refine ⟨3, fin_int _ _ (375 * b + 35) ?_ (by push_cast; omega)⟩
    rw [chain3 _ (135 * b + 13) (225 * b + 21)
      (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)]
    push_cast; ring
  · refine ⟨1, fin_int _ _ (135 * b + 15) ?_ (by push_cast; omega)⟩
    rw [chain1]
    push_cast; ring
  · exact h1 _ hn (by omega)
  · refine ⟨2, fin_int _ _ (225 * b + 30) ?_ (by push_cast; omega)⟩
    rw [chain2 _ (135 * b + 18)
      (by push_cast; linarith) (by push_cast; linarith)]
    push_cast; ring
  · refine ⟨1, fin_int _ _ (135 * b + 20) ?_ (by push_cast; omega)⟩
    rw [chain1]
    push_cast; ring
  · refine ⟨2, fin_int _ _ (225 * b + 35) ?_ (by push_cast; omega)⟩
    rw [chain2 _ (135 * b + 21)
      (by push_cast; linarith) (by push_cast; linarith)]
    push_cast; ring
  · refine ⟨4, fin_int _ _ (625 * b + 105) ?_ (by push_cast; omega)⟩
    rw [chain4 _ (135 * b + 23) (225 * b + 38) (375 * b + 63)
      (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)]
    push_cast; ring
  · refine ⟨1, fin_int _ _ (135 * b + 25) ?_ (by push_cast; omega)⟩
    rw [chain1]
    push_cast; ring
  · exact h1 _ hn (by omega)
  · exact h1 _ hn (by omega)
  · refine ⟨1, fin_int _ _ (135 * b + 30) ?_ (by push_cast; omega)⟩
    rw [chain1]
    push_cast; ring
  · refine ⟨3, fin_int _ _ (375 * b + 85) ?_ (by push_cast; omega)⟩
    rw [chain3 _ (135 * b + 31) (225 * b + 51)
      (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)]
    push_cast; ring
  · refine ⟨2, fin_int _ _ (225 * b + 55) ?_ (by push_cast; omega)⟩
    rw [chain2 _ (135 * b + 33)
      (by push_cast; linarith) (by push_cast; linarith)]
    push_cast; ring
  · refine ⟨1, fin_int _ _ (135 * b + 35) ?_ (by push_cast; omega)⟩
    rw [chain1]
    push_cast; ring
  · refine ⟨2, fin_int _ _ (225 * b + 60) ?_ (by push_cast; omega)⟩
    rw [chain2 _ (135 * b + 36)
      (by push_cast; linarith) (by push_cast; linarith)]
    push_cast; ring
  · refine ⟨3, fin_int _ _ (375 * b + 105) ?_ (by push_cast; omega)⟩
    rw [chain3 _ (135 * b + 38) (225 * b + 63)
      (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)]
    push_cast; ring
  · refine ⟨1, fin_int _ _ (135 * b + 40) ?_ (by push_cast; omega)⟩
    rw [chain1]
    push_cast; ring
  · exact h2 _ hn (by omega)
  · exact h2 _ hn (by omega)
  · refine ⟨1, fin_int _ _ (135 * b + 45) ?_ (by push_cast; omega)⟩
    rw [chain1]
    push_cast; ring
  · refine ⟨4, fin_int _ _ (625 * b + 210) ?_ (by push_cast; omega)⟩
    rw [chain4 _ (135 * b + 46) (225 * b + 76) (375 * b + 126)
      (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)]
    push_cast; ring
  · refine ⟨2, fin_int _ _ (225 * b + 80) ?_ (by push_cast; omega)⟩
    rw [chain2 _ (135 * b + 48)
      (by push_cast; linarith) (by push_cast; linarith)]
    push_cast; ring
  · refine ⟨1, fin_int _ _ (135 * b + 50) ?_ (by push_cast; omega)⟩
    rw [chain1]
    push_cast; ring
  · refine ⟨2, fin_int _ _ (225 * b + 85) ?_ (by push_cast; omega)⟩
    rw [chain2 _ (135 * b + 51)
      (by push_cast; linarith) (by push_cast; linarith)]
    push_cast; ring
  · exact h2 _ hn (by omega)
  · refine ⟨1, fin_int _ _ (135 * b + 55) ?_ (by push_cast; omega)⟩
    rw [chain1]
    push_cast; ring
  · refine ⟨3, fin_int _ _ (375 * b + 155) ?_ (by push_cast; omega)⟩
    rw [chain3 _ (135 * b + 56) (225 * b + 93)
      (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)]
    push_cast; ring
  · refine ⟨3, fin_int _ _ (375 * b + 160) ?_ (by push_cast; omega)⟩
    rw [chain3 _ (135 * b + 58) (225 * b + 96)
      (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)]
    push_cast; ring
  · refine ⟨1, fin_int _ _ (135 * b + 60) ?_ (by push_cast; omega)⟩
    rw [chain1]
    push_cast; ring
  · refine ⟨4, fin_int _ _ (625 * b + 280) ?_ (by push_cast; omega)⟩
    rw [chain4 _ (135 * b + 61) (225 * b + 101) (375 * b + 168)
      (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)]
    push_cast; ring
  · refine ⟨2, fin_int _ _ (225 * b + 105) ?_ (by push_cast; omega)⟩
    rw [chain2 _ (135 * b + 63)
      (by push_cast; linarith) (by push_cast; linarith)]
    push_cast; ring
  · refine ⟨1, fin_int _ _ (135 * b + 65) ?_ (by push_cast; omega)⟩
    rw [chain1]
    push_cast; ring
  · refine ⟨2, fin_int _ _ (225 * b + 110) ?_ (by push_cast; omega)⟩
    rw [chain2 _ (135 * b + 66)
      (by push_cast; linarith) (by push_cast; linarith)]
    push_cast; ring
  · exact h2 _ hn (by omega)
  · refine ⟨1, fin_int _ _ (135 * b + 70) ?_ (by push_cast; omega)⟩
    rw [chain1]
    push_cast; ring
  · exact h3 _ hn (by omega)
  · refine ⟨4, fin_int _ _ (625 * b + 335) ?_ (by push_cast; omega)⟩
    rw [chain4 _ (135 * b + 73) (225 * b + 121) (375 * b + 201)
      (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)]
    push_cast; ring
  · refine ⟨1, fin_int _ _ (135 * b + 75) ?_ (by push_cast; omega)⟩
    rw [chain1]
    push_cast; ring
  · refine ⟨3, fin_int _ _ (375 * b + 210) ?_ (by push_cast; omega)⟩
    rw [chain3 _ (135 * b + 76) (225 * b + 126)
      (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)]
    push_cast; ring
  · refine ⟨2, fin_int _ _ (225 * b + 130) ?_ (by push_cast; omega)⟩
    rw [chain2 _ (135 * b + 78)
      (by push_cast; linarith) (by push_cast; linarith)]
    push_cast; ring
  · refine ⟨1, fin_int _ _ (135 * b + 80) ?_ (by push_cast; omega)⟩
    rw [chain1]
    push_cast; ring
  · refine ⟨2, fin_int _ _ (225 * b + 135) ?_ (by push_cast; omega)⟩
    rw [chain2 _ (135 * b + 81)
      (by push_cast; linarith) (by push_cast; linarith)]
    push_cast; ring
  · refine ⟨3, fin_int _ _ (375 * b + 230) ?_ (by push_cast; omega)⟩
    rw [chain3 _ (135 * b + 83) (225 * b + 138)
      (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)]
    push_cast; ring
  · refine ⟨1, fin_int _ _ (135 * b + 85) ?_ (by push_cast; omega)⟩
    rw [chain1]
    push_cast; ring
  · exact h3 _ hn (by omega)
  · refine ⟨4, fin_int _ _ (625 * b + 405) ?_ (by push_cast; omega)⟩
    rw [chain4 _ (135 * b + 88) (225 * b + 146) (375 * b + 243)
      (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)]
    push_cast; ring
  · refine ⟨1, fin_int _ _ (135 * b + 90) ?_ (by push_cast; omega)⟩
    rw [chain1]
    push_cast; ring
  · exact h3 _ hn (by omega)
  · refine ⟨2, fin_int _ _ (225 * b + 155) ?_ (by push_cast; omega)⟩
    rw [chain2 _ (135 * b + 93)
      (by push_cast; linarith) (by push_cast; linarith)]
    push_cast; ring
  · refine ⟨1, fin_int _ _ (135 * b + 95) ?_ (by push_cast; omega)⟩
    rw [chain1]
    push_cast; ring
  · refine ⟨2, fin_int _ _ (225 * b + 160) ?_ (by push_cast; omega)⟩
    rw [chain2 _ (135 * b + 96)
      (by push_cast; linarith) (by push_cast; linarith)]
    push_cast; ring
  · exact h3 _ hn (by omega)
  · refine ⟨1, fin_int _ _ (135 * b + 100) ?_ (by push_cast; omega)⟩
    rw [chain1]
    push_cast; ring
  · refine ⟨3, fin_int _ _ (375 * b + 280) ?_ (by push_cast; omega)⟩
    rw [chain3 _ (135 * b + 101) (225 * b + 168)
      (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)]
    push_cast; ring
  · refine ⟨3, fin_int _ _ (375 * b + 285) ?_ (by push_cast; omega)⟩
    rw [chain3 _ (135 * b + 103) (225 * b + 171)
      (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)]
    push_cast; ring
  · refine ⟨1, fin_int _ _ (135 * b + 105) ?_ (by push_cast; omega)⟩
    rw [chain1]
    push_cast; ring
  · exact h4 _ hn (by omega)
  · refine ⟨2, fin_int _ _ (225 * b + 180) ?_ (by push_cast; omega)⟩
    rw [chain2 _ (135 * b + 108)
      (by push_cast; linarith) (by push_cast; linarith)]
    push_cast; ring
  · refine ⟨1, fin_int _ _ (135 * b + 110) ?_ (by push_cast; omega)⟩
    rw [chain1]
    push_cast; ring
  · refine ⟨2, fin_int _ _ (225 * b + 185) ?_ (by push_cast; omega)⟩
    rw [chain2 _ (135 * b + 111)
      (by push_cast; linarith) (by push_cast; linarith)]
    push_cast; ring
  · exact h4 _ hn (by omega)
  · refine ⟨1, fin_int _ _ (135 * b + 115) ?_ (by push_cast; omega)⟩
    rw [chain1]
    push_cast; ring
  · refine ⟨4, fin_int _ _ (625 * b + 535) ?_ (by push_cast; omega)⟩
    rw [chain4 _ (135 * b + 116) (225 * b + 193) (375 * b + 321)
      (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)]
    push_cast; ring
  · exact h4 _ hn (by omega)
  · refine ⟨1, fin_int _ _ (135 * b + 120) ?_ (by push_cast; omega)⟩
    rw [chain1]
    push_cast; ring
  · refine ⟨3, fin_int _ _ (375 * b + 335) ?_ (by push_cast; omega)⟩
    rw [chain3 _ (135 * b + 121) (225 * b + 201)
      (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)]
    push_cast; ring
  · refine ⟨2, fin_int _ _ (225 * b + 205) ?_ (by push_cast; omega)⟩
    rw [chain2 _ (135 * b + 123)
      (by push_cast; linarith) (by push_cast; linarith)]
    push_cast; ring
  · refine ⟨1, fin_int _ _ (135 * b + 125) ?_ (by push_cast; omega)⟩
    rw [chain1]
    push_cast; ring
  · refine ⟨2, fin_int _ _ (225 * b + 210) ?_ (by push_cast; omega)⟩
    rw [chain2 _ (135 * b + 126)
      (by push_cast; linarith) (by push_cast; linarith)]
    push_cast; ring
  · refine ⟨3, fin_int _ _ (375 * b + 355) ?_ (by push_cast; omega)⟩
    rw [chain3 _ (135 * b + 128) (225 * b + 213)
      (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)]
    push_cast; ring
  · refine ⟨1, fin_int _ _ (135 * b + 130) ?_ (by push_cast; omega)⟩
    rw [chain1]
    push_cast; ring
  · refine ⟨4, fin_int _ _ (625 * b + 605) ?_ (by push_cast; omega)⟩
    rw [chain4 _ (135 * b + 131) (225 * b + 218) (375 * b + 363)
      (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)]
    push_cast; ring
  · exact h4 _ hn (by omega)

end OMA.R_oeis_a087705_R1

