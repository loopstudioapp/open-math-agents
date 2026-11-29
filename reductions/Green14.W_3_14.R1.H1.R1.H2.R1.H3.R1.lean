import OMAReductions.R_Green14_W_3_14_R1_H1_R1_H2_R1

/-! Split of the gap-six and gap-seven cases (second red site at 97 or 98) by the colours of the
sites 76 to 88, so that each piece fits one kernel-checked colour search. -/

namespace OMA.R_Green14_W_3_14_R1_H1_R1_H2_R1_H3_R1

def H1 : Prop :=
  ∀ c : Nat → Bool, c 91 = true → c 97 = true →
    ((c 80 = false ∧ c 82 = false ∧ c 84 = false ∧ c 86 = false) ∨ (c 80 = false ∧ c 82 = false ∧ c 84 = false ∧ c 86 = true)) →
    (∀ q : Nat, 91 < q → q < 97 → c q = false) →
    ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 13)*d < 185 ∧
      ∀ t : Fin 14, t.val ≤ (if b then 2 else 13) → c (a+t.val*d) = b

def H2 : Prop :=
  ∀ c : Nat → Bool, c 91 = true → c 97 = true →
    ((c 80 = false ∧ c 82 = false ∧ c 84 = true) ∨ (c 80 = false ∧ c 82 = true) ∨ (c 80 = true)) →
    (∀ q : Nat, 91 < q → q < 97 → c q = false) →
    ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 13)*d < 185 ∧
      ∀ t : Fin 14, t.val ≤ (if b then 2 else 13) → c (a+t.val*d) = b

def H3 : Prop :=
  ∀ c : Nat → Bool, c 91 = true → c 98 = true →
    ((c 76 = false ∧ c 78 = false ∧ c 80 = false ∧ c 82 = false ∧ c 86 = false ∧ c 88 = false) ∨ (c 76 = false ∧ c 78 = false ∧ c 80 = false ∧ c 82 = false ∧ c 86 = false ∧ c 88 = true) ∨ (c 76 = false ∧ c 78 = false ∧ c 80 = false ∧ c 82 = false ∧ c 86 = true) ∨ (c 76 = false ∧ c 78 = false ∧ c 80 = false ∧ c 82 = true)) →
    (∀ q : Nat, 91 < q → q < 98 → c q = false) →
    ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 13)*d < 185 ∧
      ∀ t : Fin 14, t.val ≤ (if b then 2 else 13) → c (a+t.val*d) = b

def H4 : Prop :=
  ∀ c : Nat → Bool, c 91 = true → c 98 = true →
    ((c 76 = false ∧ c 78 = false ∧ c 80 = true) ∨ (c 76 = false ∧ c 78 = true) ∨ (c 76 = true)) →
    (∀ q : Nat, 91 < q → q < 98 → c q = false) →
    ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 13)*d < 185 ∧
      ∀ t : Fin 14, t.val ≤ (if b then 2 else 13) → c (a+t.val*d) = b

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_14_R1_H1_R1_H2_R1.H3 := by
  intro h1 h2 h3 h4 c p hp r91 rp blue
  rcases hp with rfl | rfl
  · cases e80 : c 80
    · cases e82 : c 82
      · cases e84 : c 84
        · cases e86 : c 86
          · exact h1 c r91 rp (Or.inl ⟨e80, e82, e84, e86⟩) blue
          · exact h1 c r91 rp (Or.inr (⟨e80, e82, e84, e86⟩)) blue
        · exact h2 c r91 rp (Or.inl ⟨e80, e82, e84⟩) blue
      · exact h2 c r91 rp (Or.inr (Or.inl ⟨e80, e82⟩)) blue
    · exact h2 c r91 rp (Or.inr (Or.inr (e80))) blue
  · cases e76 : c 76
    · cases e78 : c 78
      · cases e80 : c 80
        · cases e82 : c 82
          · cases e86 : c 86
            · cases e88 : c 88
              · exact h3 c r91 rp (Or.inl ⟨e76, e78, e80, e82, e86, e88⟩) blue
              · exact h3 c r91 rp (Or.inr (Or.inl ⟨e76, e78, e80, e82, e86, e88⟩)) blue
            · exact h3 c r91 rp (Or.inr (Or.inr (Or.inl ⟨e76, e78, e80, e82, e86⟩))) blue
          · exact h3 c r91 rp (Or.inr (Or.inr (Or.inr (⟨e76, e78, e80, e82⟩)))) blue
        · exact h4 c r91 rp (Or.inl ⟨e76, e78, e80⟩) blue
      · exact h4 c r91 rp (Or.inr (Or.inl ⟨e76, e78⟩)) blue
    · exact h4 c r91 rp (Or.inr (Or.inr (e76))) blue

end OMA.R_Green14_W_3_14_R1_H1_R1_H2_R1_H3_R1
