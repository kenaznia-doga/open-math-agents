import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H2_R3
import Mathlib

namespace OMA.P_Erdos1052_orderMersenne

theorem step : ∀ q : ℕ, q.Prime → ordCompl[2] (1 + q) = 1 →
    orderOf (2 : ZMod q) = (1 + q).factorization 2 := by
  intro q hq hc
  haveI : Fact q.Prime := ⟨hq⟩
  have hq2 : q ≠ 2 := by
    rintro rfl
    have h := Nat.ordProj_mul_ordCompl_eq_self (1 + 2) 2
    rw [hc, mul_one] at h
    norm_num at h
  have hq3 : 3 ≤ q := by
    have := hq.two_le
    omega
  have hq0 : (q : ZMod q) = 0 := ZMod.natCast_self q
  -- 2 is nonzero in ZMod q
  have h2ne : (2 : ZMod q) ≠ 0 := by
    intro h
    have hd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp h
    have := hq.dvd_of_dvd_pow (k := 1) (by simpa using hd)
    omega
  -- the order divides the exponent
  have hproj := Nat.ordProj_mul_ordCompl_eq_self (1 + q) 2
  rw [hc, mul_one] at hproj
  set e := (1 + q).factorization 2 with he
  -- 2^e = 1 mod q
  have hpow : (2 : ZMod q) ^ e = 1 := by
    have hdvd : q ∣ 2 ^ e - 1 := by
      have : 2 ^ e = 1 + q := by rw [← hproj]; ring
      rw [this]; omega
    have h0 : ((2 ^ e : ℕ) : ZMod q) = 1 := by
      rw [← Nat.sub_add_cancel (Nat.one_le_pow e 2), Nat.cast_add, Nat.cast_sub (Nat.one_le_pow e 2), Nat.cast_one]
      have : ((2 ^ e - 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ q).mpr hdvd
      rw [this]; ring
    rw [Nat.cast_pow, Nat.cast_ofNat] at h0
    exact h0
  have hdvd_order : orderOf (2 : ZMod q) ∣ e := orderOf_dvd_of_pow_eq_one hpow
  -- e is prime
  have heprime : e.Prime := by
    have hfac : (1 + q).factorization 2 = (1 + q).primeFactors.count 2 := rfl
    rw [he, hfac]
    apply Nat.Prime.count_primeFactors
    · exact Nat.prime_two
    · have : 2 ∣ 1 + q := by
        have h2 := Nat.ordProj_dvd (1 + q) 2
        rw [hproj] at h2
        exact h2
      exact this
  rcases heprime.eq_one_or_self_of_dvd _ hdvd_order with h | h
  · -- order = 1 would give 2 = 1
    exfalso
    have : (2 : ZMod q) = 1 := orderOf_eq_one_iff.mp h
    have : (1 : ZMod q) = 2 := this.symm
    have hq1 : q ∣ 1 := by
      have := (ZMod.natCast_eq_natCast_iff 2 1 q).mp (by push_cast; exact this)
      omega
    have := Nat.le_of_dvd (by norm_num) hq1
    omega
  · exact h

end OMA.P_Erdos1052_orderMersenne

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H2_R3.H1 :=
  OMA.P_Erdos1052_orderMersenne.step
