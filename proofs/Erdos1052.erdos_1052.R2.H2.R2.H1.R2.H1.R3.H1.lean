import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R3
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R2.H1.R2.H1.R3.H1: hypothesis H1 of reduction
-- Erdos1052.erdos_1052.R2.H2.R2.H1.R2.H1.R3 (square-overlap budget).

namespace OMA.E1052SqBudget

/-- If `x ^ 2 ∣ c * P` with `P` squarefree and coprime to `c`, then `x ^ 2 ∣ c`. -/
lemma sq_dvd_of_sq_dvd_mul {x c P : ℕ} (hP : Squarefree P) (hc : c.Coprime P)
    (h : x ^ 2 ∣ c * P) : x ^ 2 ∣ c := by
  set g := Nat.gcd x P with hg
  have hgc : g.Coprime c := Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_right x P) hc.symm
  have hg2 : g * g ∣ c * P :=
    (pow_two g ▸ pow_dvd_pow_of_dvd (Nat.gcd_dvd_left x P) 2).trans h
  have hg2' : g * g ∣ P := (Nat.Coprime.mul hgc hgc).dvd_of_dvd_mul_left hg2
  have hunit : g = 1 := Nat.isUnit_iff.mp (hP g hg2')
  have hxP : x.Coprime P := hunit
  have hx2P : (x ^ 2).Coprime P := Nat.Coprime.pow_left 2 hxP
  exact hx2P.dvd_of_dvd_mul_right h

end OMA.E1052SqBudget

open OMA.E1052SqBudget in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R3.H1 := by
  intro F Q c P hP hc hdiv
  refine ⟨sq_dvd_of_sq_dvd_mul hP hc ?_, fun d hd => ?_⟩
  · exact (pow_two (Nat.gcd F Q) ▸ mul_dvd_mul (Nat.gcd_dvd_left F Q) (Nat.gcd_dvd_right F Q)).trans hdiv
  · have h2 : d ^ 2 ∣ c := sq_dvd_of_sq_dvd_mul hP hc ((hd.trans (dvd_mul_right F Q)).trans hdiv)
    exact (dvd_pow_self d two_ne_zero).trans h2
