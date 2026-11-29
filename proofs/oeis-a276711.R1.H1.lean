import OMAReductions.R_oeis_a276711_R1
import Mathlib

namespace OMA.Step_oeis_a276711_R1_H1

def ptest (n : ℕ) : Bool :=
  decide (2 ≤ n) && (List.range' 2 (Nat.sqrt n - 1)).all (fun d => n % d != 0)

theorem ptest_sound {n : ℕ} (h : ptest n = true) : n.Prime := by
  unfold ptest at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range'_1,
    bne_iff_ne, ne_eq] at h
  obtain ⟨h2, hall⟩ := h
  rw [Nat.prime_def_le_sqrt]
  refine ⟨h2, fun m hm2 hmle hdvd => ?_⟩
  exact hall m ⟨hm2, by omega⟩ (Nat.mod_eq_zero_of_dvd hdvd)

def good (n : ℕ) : Bool :=
  (List.range' 2 12).any (fun k => (List.range (Nat.sqrt n + 1)).any (fun x =>
    decide (x ^ k ≤ n) && ptest (n - x ^ k)))

theorem good_sound {n : ℕ} (h : good n = true) : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = n := by
  unfold good at h
  simp only [List.any_eq_true, List.mem_range'_1, List.mem_range, Bool.and_eq_true,
    decide_eq_true_eq] at h
  obtain ⟨k, hk, x, -, hle, hp⟩ := h
  exact ⟨n - x ^ k, x, k, ptest_sound hp, hk.1, by omega⟩

theorem good_of {a len n : ℕ} (h : (List.range' a len).all good = true) (h1 : a ≤ n)
    (h2 : n < a + len) : good n = true :=
  List.all_eq_true.mp h n (List.mem_range'_1.mpr ⟨h1, h2⟩)

theorem c0 : (List.range' 2 500).all good = true := by decide +kernel

theorem c1 : (List.range' 502 500).all good = true := by decide +kernel

theorem c2 : (List.range' 1002 500).all good = true := by decide +kernel

theorem c3 : (List.range' 1502 500).all good = true := by decide +kernel

theorem c4 : (List.range' 2002 500).all good = true := by decide +kernel

theorem c5 : (List.range' 2502 500).all good = true := by decide +kernel

theorem c6 : (List.range' 3002 500).all good = true := by decide +kernel

theorem c7 : (List.range' 3502 500).all good = true := by decide +kernel

theorem c8 : (List.range' 4002 500).all good = true := by decide +kernel

theorem c9 : (List.range' 4502 499).all good = true := by decide +kernel

theorem all_good_of (n : ℕ) (h1 : 2 ≤ n) (h2 : n < 5001) : good n = true := by
  by_cases g0 : n < 502
  · exact good_of c0 (by omega) g0
  by_cases g1 : n < 1002
  · exact good_of c1 (by omega) g1
  by_cases g2 : n < 1502
  · exact good_of c2 (by omega) g2
  by_cases g3 : n < 2002
  · exact good_of c3 (by omega) g3
  by_cases g4 : n < 2502
  · exact good_of c4 (by omega) g4
  by_cases g5 : n < 3002
  · exact good_of c5 (by omega) g5
  by_cases g6 : n < 3502
  · exact good_of c6 (by omega) g6
  by_cases g7 : n < 4002
  · exact good_of c7 (by omega) g7
  by_cases g8 : n < 4502
  · exact good_of c8 (by omega) g8
  exact good_of c9 (by omega) (by omega)

end OMA.Step_oeis_a276711_R1_H1

theorem OMA.solution : OMA.R_oeis_a276711_R1.H1 := by
  intro n h1 h2
  exact OMA.Step_oeis_a276711_R1_H1.good_sound (OMA.Step_oeis_a276711_R1_H1.all_good_of n (by omega) (by omega))
