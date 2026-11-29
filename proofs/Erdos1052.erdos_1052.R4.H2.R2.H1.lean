import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R2

namespace OMA.Helpers_E1052_R4_H2_R2_H1

theorem one_add_sum_le_prod (S : Finset ℕ) (f : ℕ → ℚ) (hf : ∀ x ∈ S, 0 ≤ f x) :
    1 + ∑ x ∈ S, f x ≤ ∏ x ∈ S, (1 + f x) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hs : ∀ x ∈ s, 0 ≤ f x := fun x hx => hf x (Finset.mem_insert_of_mem hx)
    have h1 := ih hs
    have hsum : 0 ≤ ∑ x ∈ s, f x := Finset.sum_nonneg hs
    nlinarith

end OMA.Helpers_E1052_R4_H2_R2_H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H2_R2.H1 := by
  refine ⟨OMA.Helpers_E1052_R4_H2_R2_H1.one_add_sum_le_prod, ?_⟩
  intro a S f ha hf h
  have h1 := OMA.Helpers_E1052_R4_H2_R2_H1.one_add_sum_le_prod S f hf
  have hp : (0 : ℚ) < 2 ^ a := by positivity
  have hq : (1 + (1 : ℚ) / 2 ^ a) = (2 ^ a + 1) / 2 ^ a := by field_simp
  rw [hq] at h
  have hprod : ∏ x ∈ S, (1 + f x) ≤ 2 * 2 ^ a / (2 ^ a + 1) := by
    rw [le_div_iff₀ (by positivity)]
    rw [div_mul_eq_mul_div, div_le_iff₀ hp] at h
    linarith
  rw [le_div_iff₀ (by positivity)]
  have : (1 + ∑ x ∈ S, f x) * (2 ^ a + 1) ≤ 2 * 2 ^ a := by
    have := mul_le_mul_of_nonneg_right (h1.trans hprod) (by positivity : (0:ℚ) ≤ 2 ^ a + 1)
    rwa [div_mul_cancel₀ _ (by positivity)] at this
  nlinarith
