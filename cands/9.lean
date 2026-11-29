import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H2_R3
import Mathlib

namespace OMA.P_Erdos1052_orderOfMersenne

theorem step : ∀ q : ℕ, q.Prime → ordCompl[2] (1 + q) = 1 →
    orderOf (2 : ZMod q) = (1 + q).factorization 2 := by
  intro q hq hc
  haveI : Fact q.Prime := ⟨hq⟩
  have hq2 : q ≠ 2 := by
    rintro rfl
    have h := Nat.ordProj_mul_ordCompl_eq_self (1 + 2) 2
    rw [hc, mul_one] at h
    norm_num at h
  have h2ne : (2 : ZMod q) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h)
  have hproj := Nat.ordProj_mul_ordCompl_eq_self (1 + q) 2
  rw [hc, mul_one] at hproj
  have hpow : (2 : ZMod q) ^ ((1 + q).factorization 2) = 1 := by
    have h2 : (2 : ZMod q) ^ (1 + q) = 1 := by
      have hcast : ((2 : ZMod q)) ^ (1 + q) = ((2 ^ (1 + q) : ℕ) : ZMod q) := by
        push_cast
        ring
      rw [hcast]
      have hdvd : q ∣ 2 ^ (1 + q) := by
        rw [← hproj]
        exact dvd_pow_self 2 (by omega : (1 + q).factorization 2 ≠ 0)
      rw [ZMod.natCast_eq_zero_iff]
      exact hdvd
    have h1 : ((2 : ZMod q) ^ ((1 + q).factorization 2)) ^ 2 ^ ((1 + q).factorization 2)
        = (2 : ZMod q) ^ (1 + q) := by
      rw [← pow_mul, ← hproj]
    rw [h2] at h1
    have hpos : 0 < 2 ^ ((1 + q).factorization 2) := by positivity
    exact pow_eq_one_iff_of_pos.mp h1 hpos
  exact orderOf_eq_of_pow_eq_one h2ne hpow

end OMA.P_Erdos1052_orderOfMersenne

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H2_R3.H1 :=
  OMA.P_Erdos1052_orderOfMersenne.step
