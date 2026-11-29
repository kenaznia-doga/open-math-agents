import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H2_R3
import Mathlib

namespace OMA.P_Erdos1052_order

theorem step : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H2_R3.H1 := by
  intro q hq hc
  haveI : Fact q.Prime := ⟨hq⟩
  have hq2 : q ≠ 2 := by
    rintro rfl
    norm_num at hc
  have hm := Nat.ordProj_mul_ordCompl_eq_self (1 + q) 2
  rw [hc, mul_one] at hm
  have hpow : (2 : ZMod q) ^ (1 + q).factorization 2 = 1 := by
    have := congrArg (fun n => (2 : ZMod q) ^ n) hm
    simpa using this
  have hdvd : orderOf (2 : ZMod q) ∣ (1 + q).factorization 2 := by
    rw [orderOf_dvd_iff_pow_eq_one]
    exact hpow
  have hpos : 0 < orderOf (2 : ZMod q) := orderOf_pos _
  have hne1 : (2 : ZMod q) ≠ 1 := by
    intro h
    have hz : ((2 : ZMod q) - 1) = 0 := by rw [h]; ring
    have hsub : ((2 : ZMod q) - 1) = ((1 : ZMod q) + 1 - 1) := by norm_num
    rw [hsub] at hz
    have hone : (1 : ZMod q) = 0 := by
      have : (1 : ZMod q) + 1 - 1 = 1 := by ring
      rw [this] at hz
      exact hz
    have hq1 : q ∣ 1 := (ZMod.natCast_eq_zero_iff 1 q).mp (by simpa using hone)
    exact absurd hq1 (by omega)
  have hgt1 : 1 < orderOf (2 : ZMod q) := by
    rcases Nat.lt_or_ge 1 (orderOf (2 : ZMod q)) with h | h
    · exact h
    · have : orderOf (2 : ZMod q) = 1 := by omega
      exact absurd (orderOf_eq_one_iff.mp this) hne1
  have hfac : (1 + q).factorization 2 = 1 := by
    obtain ⟨k, hk⟩ := hdvd
    rcases Nat.lt_or_ge 1 k with hk1 | hk1
    · exfalso
      have hk2 : 2 ≤ k := by omega
      have hd : 2 ^ 2 ∣ 2 ^ k := pow_dvd_pow 2 hk2
      have hd2 : 2 ^ 2 ∣ (1 + q).factorization 2 := by
        rw [hk]; exact dvd_mul_of_dvd_left hd _
      rw [hm] at hd2
      have h4 : 4 ∣ 1 + q := by
        have : 2 ^ (1 + q).factorization 2 = 2 ^ ((1 + q).factorization 2) := rfl
        rw [← this]
        exact hd2
      have hq4 : 4 ∣ q + 1 := by omega
      have hqodd : q % 2 = 1 := by
        have := hq.odd_of_ne_two hq2
        exact Nat.odd_iff.mp this
      omega
    · have : k = 0 := by omega
      subst this
      rw [hk, mul_zero] at hm
      omega
  rw [hfac]

end OMA.P_Erdos1052_order

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H2_R3.H1 :=
  OMA.P_Erdos1052_order.step
