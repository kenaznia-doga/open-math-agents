import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H2_R3
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H2_R3.H1 := by
  intro q hq hc
  have hq2 : q ≠ 2 := by
    intro h; subst h; norm_num at hc
  haveI : Fact q.Prime := ⟨hq⟩
  set e := (1 + q).factorization 2 with he
  have hdecomp : 1 + q = 2 ^ e * ordCompl[2] (1 + q) :=
    Nat.ordProj_mul_ordCompl_eq_self (1 + q) 2
  rw [hc, mul_one] at hdecomp
  have hpow : (2 : ZMod q) ^ e = 1 := by
    have h2 : ((2 : ZMod q) ^ e) = ((1 + q : ℕ) : ZMod q) := by
      rw [hdecomp]; push_cast; ring
    rw [h2]; push_cast; rw [ZMod.natCast_self]; ring
  have hdvd : orderOf (2 : ZMod q) ∣ e := orderOf_dvd_iff_pow_eq_one.mpr hpow
  have hpos : 0 < orderOf (2 : ZMod q) := orderOf_pos _
  have he2 : 2 ≤ e := by
    rcases Nat.eq_zero_or_pos e with h | h
    · rw [h] at hdecomp; simp at hdecomp
    · rcases Nat.eq_or_lt_of_le h with h1 | h1
      · rw [← h1] at hdecomp; simp at hdecomp; omega
      · omega
  have heprime : e.Prime := by
    rw [Nat.prime_def_lt]
    refine ⟨by omega, ?_⟩
    intro m hmdvd hm
    by_contra hm1
    have hm2 : 2 ≤ m := by
      rcases Nat.eq_zero_or_pos m with h | h
      · rw [h] at hmdvd; simp at hmdvd; omega
      · omega
    obtain ⟨k, hk⟩ := hmdvd
    have hk2 : 2 ≤ k := by
      rcases Nat.eq_zero_or_pos k with h | h
      · rw [h, mul_zero] at hk; omega
      · rcases Nat.eq_or_lt_of_le h with h1 | h1
        · rw [← h1, mul_one] at hk; omega
        · omega
    have hdvd2 : 2 ^ m - 1 ∣ 2 ^ e - 1 := by
      rw [hk, pow_mul]
      exact Nat.sub_one_dvd_pow_sub_one (2 ^ m) k
    have heq : q = 2 ^ e - 1 := by omega
    have hdvd3 : 2 ^ m - 1 ∣ q := by rw [heq]; exact hdvd2
    have hgt : 1 < 2 ^ m - 1 := by
      have : 2 ^ 1 < 2 ^ m := Nat.pow_lt_pow_right (by norm_num) hm2
      simp at this; omega
    have hlt : 2 ^ m - 1 < q := by
      have : 2 ^ m < 2 ^ e := Nat.pow_lt_pow_right (by norm_num) hm
      omega
    have := hq.eq_one_or_self_of_dvd _ hdvd3
    omega
  have hcases := heprime.eq_one_or_self_of_dvd _ hdvd
  rcases hcases with h1 | h1
  · exfalso
    rw [h1, pow_one] at hpow
    have hcast : ((2 - 1 : ℕ) : ZMod q) = 0 := by
      rw [Nat.cast_sub (by norm_num : (1:ℕ) ≤ 2)]
      push_cast
      rw [hpow]; ring
    rw [show (2 - 1 : ℕ) = 1 from rfl] at hcast
    have hd : q ∣ 1 := (ZMod.natCast_eq_zero_iff 1 q).mp hcast
    have := Nat.le_of_dvd (by norm_num : 0 < 1) hd
    omega
  · exact h1
