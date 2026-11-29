import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H2_R3
import Mathlib

namespace OMA.P_Erdos1052_orderMersenne

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H2_R3.H1 := by
  intro q hq hc
  haveI : Fact q.Prime := ⟨hq⟩
  have hq2 : q ≠ 2 := by
    rintro rfl
    norm_num at hc
  have h2ne : (2 : ZMod q) ≠ 1 := by
    intro h
    have h2 : ((1 : ZMod q)) = 0 := by
      have : (2 : ZMod q) - 1 = 0 := by rw [h]; ring
      linear_combination this
    have : (1 : ℕ) % q = 0 := (ZMod.natCast_eq_zero_iff 1 q).mp h2
    omega
  have hpow : (2 : ZMod q) ^ (1 + q) = 1 := by
    rw [← Nat.cast_pow]
    exact ZMod.pow_card (2 : ZMod q)
  have hdvd : orderOf (2 : ZMod q) ∣ (1 + q) := orderOf_dvd_iff_pow_eq_one.mpr hpow
  have hm := Nat.ordProj_mul_ordCompl_eq_self (1 + q) 2
  rw [hc, mul_one] at hm
  have hord : orderOf (2 : ZMod q) ∣ 2 ^ (1 + q).factorization 2 := by
    rw [← hm]; exact hdvd
  have hcop : q.Coprime (orderOf (2 : ZMod q)) := by
    apply Nat.Coprime.pow_right
    exact (Nat.Prime.coprime_iff_not_dvd hq).mpr (by
      intro h
      have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h
      omega)
  have hq_dvd : q ∣ 2 ^ (1 + q).factorization 2 := by
    rw [← hm]; exact dvd_mul_right _ _
  have hq_ord : q ∣ orderOf (2 : ZMod q) := by
    have h := hq_dvd
    rw [← hord] at h
    exact h
  -- orderOf divides q, and q is prime, so orderOf = 1 or q; but orderOf != 1
  have hle : orderOf (2 : ZMod q) ≤ q := Nat.le_of_dvd hq.pos hq_ord
  have hq_dvd_ord : q ∣ orderOf (2 : ZMod q) := hq_ord
  have hcases : orderOf (2 : ZMod q) = 1 ∨ orderOf (2 : ZMod q) = q := by
    rcases (Nat.dvd_prime hq).mp hq_dvd_ord with h | h
    · exact Or.inl h
    · exact Or.inr h
  rcases hcases with h1 | hq_eq
  · exfalso
    exact h2ne (orderOf_eq_one_iff.mp h1)
  · -- orderOf = q, so q divides 1+q, hence q = 1, contradiction... 
    -- Actually we need orderOf = (1+q).factorization 2, i.e. 2^k = q.
    -- From hord: orderOf | 2^k, so q | 2^k, so q = 2, contradiction.
    exfalso
    have hq_dvd_2k : q ∣ 2 ^ (1 + q).factorization 2 := by
      rw [← hq_eq]; exact hord
    have hq_dvd_2 : q ∣ 2 := hq.dvd_of_dvd_pow hq_dvd_2k
    have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hq_dvd_2
    omega

end OMA.P_Erdos1052_orderMersenne
