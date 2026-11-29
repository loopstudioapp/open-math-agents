import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R2
import Mathlib.NumberTheory.Multiplicity
import Mathlib.NumberTheory.LegendreSymbol.Basic

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R2.H1 := by
  intro s q e hs hq hq3 hdvd heq
  letI : Fact q.Prime := ⟨hq⟩
  letI : Fact (2 < q) := ⟨by omega⟩
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hz : ((1 + 3 ^ (2 ^ s) : ℕ) : ZMod q) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).2 hdvd
  push_cast at hz
  have hminus : (3 : ZMod q) ^ (2 ^ s) = -1 := by
    linear_combination hz
  have hone : (3 : ZMod q) ^ (2 ^ (s + 1)) = 1 := by
    rw [pow_succ, pow_mul, hminus]
    ring
  have hord : orderOf (3 : ZMod q) = 2 ^ (s + 1) := by
    apply Nat.eq_prime_pow_of_dvd_least_prime_pow Nat.prime_two
    · intro hd
      exact ZMod.neg_one_ne_one (hminus.symm.trans (orderOf_dvd_iff_pow_eq_one.mp hd))
    · exact orderOf_dvd_of_pow_eq_one hone
  have h3z : (3 : ZMod q) ≠ 0 := by
    intro h
    have hh : q ∣ 3 := (ZMod.natCast_eq_zero_iff 3 q).mp (by simpa only [Nat.cast_ofNat] using h)
    have hle := Nat.le_of_dvd (by decide : 0 < (3:ℕ)) hh
    omega
  have hqdiv : 2 ^ (s + 1) ∣ q - 1 := by
    simpa only [hord] using ZMod.orderOf_dvd_card_sub_one h3z
  have hepos : 0 < e := by
    by_contra h
    have he : e = 0 := by omega
    simp [he] at heq
    omega
  have hpowpos : 0 < (3 : ℕ)^e := by positivity
  have hqsub : q - 1 = 8 * (3 ^ e - 1) := by omega
  have h3mod : 4 ∣ 3 ^ e - 1 := by
    apply (Nat.mul_dvd_mul_iff_left (by decide : 0 < 8)).mp
    rw [← hqsub]
    exact (pow_dvd_pow (2:ℕ) (show 5 ≤ s + 1 by omega)).trans hqdiv
  have heven : Even e := by
    by_contra hn
    have ho : Odd e := Nat.not_even_iff_odd.mp hn
    have hm : (((3 ^ e - 1 : ℕ) : ZMod 4)) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).2 h3mod
    rw [Nat.cast_sub (by omega), Nat.cast_pow, Nat.cast_one] at hm
    change (3 : ZMod 4) ^ e - 1 = 0 at hm
    have hh : (3 : ZMod 4) = -1 := by decide
    rw [hh, ho.neg_one_pow] at hm
    exact (by decide : (-1 : ZMod 4) - 1 ≠ 0) hm
  have hv4 : padicValNat 2 4 = 2 := by
    change padicValNat 2 ((2:ℕ)^2) = 2
    rw [padicValNat.pow, padicValNat.self (by decide : 1 < (2:ℕ)), mul_one]
  have hv8 : padicValNat 2 8 = 3 := by
    change padicValNat 2 ((2:ℕ)^3) = 3
    rw [padicValNat.pow, padicValNat.self (by decide : 1 < (2:ℕ)), mul_one]
  have hltpow : 1 < (3:ℕ)^e := by
    calc
      1 < (3:ℕ)^1 := by decide
      _ ≤ (3:ℕ)^e := pow_le_pow_right' (by decide) hepos
  have hltv := padicValNat.pow_two_sub_one (x := 3) (n := e)
    (by decide) (by decide) hepos.ne' heven
  rw [hv4, padicValNat.self (by decide : 1 < (2:ℕ))] at hltv
  have hv := (padicValNat_dvd_iff_le (p := 2) (show q - 1 ≠ 0 by omega)).mp hqdiv
  rw [hqsub, padicValNat.mul (by decide : (8:ℕ) ≠ 0) (by omega), hv8] at hv
  have hed : 2 ^ (s - 4) ∣ e :=
    (padicValNat_dvd_iff_le (p := 2) hepos.ne').mpr (by omega)
  obtain ⟨d, hd⟩ := hed
  let a : ℕ := 2 ^ (s - 4)
  have h32 : 32 * a = 2 ^ (s + 1) := by
    change 2 ^ 5 * 2 ^ (s - 4) = 2 ^ (s + 1)
    rw [← pow_add]
    congr 1
    omega
  have hqe : (8 : ZMod q) * (3 : ZMod q) ^ e = 7 := by
    have hc := congrArg (fun n : ℕ => (n : ZMod q)) heq
    push_cast at hc
    simpa using hc.symm
  have he32 : (3 : ZMod q) ^ (e*32) = 1 := by
    have hidx : e * 32 = (2 ^ (s + 1)) * d := by
      calc
        e * 32 = (a*d)*32 := by rw [hd]
        _ = (32*a)*d := by ring
        _ = _ := by rw [h32]
    rw [hidx, pow_mul, hone, one_pow]
  have hc := congrArg (fun x : ZMod q => x^32) hqe
  rw [mul_pow, ← pow_mul, he32, mul_one] at hc
  have hconst : q ∣ 8^32 - 7^32 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_sub (by decide), Nat.cast_pow, Nat.cast_pow]
    exact sub_eq_zero.mpr hc
  have ha : 256 ≤ a :=
    pow_le_pow_right' (by decide : 1 ≤ (2:ℕ)) (show 8 ≤ s-4 by omega)
  have hde : a ≤ e := by
    exact Nat.le_of_dvd hepos ⟨d, hd⟩
  have hbig : (8:ℕ)^32 < 3^e := by
    exact lt_of_lt_of_le (show (8:ℕ)^32 < 3^256 by decide)
      (pow_le_pow_right' (by decide) (ha.trans hde))
  have hqle := Nat.le_of_dvd (by decide : 0 < (8:ℕ)^32 - 7^32) hconst
  omega
