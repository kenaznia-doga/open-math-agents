import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H2_R3
import Mathlib

namespace OMA.P_Erdos1052_order

theorem step (q : ℕ) (hq : q.Prime) (hc : ordCompl[2] (1 + q) = 1) :
    orderOf (2 : ZMod q) = (1 + q).factorization 2 := by
  haveI : Fact q.Prime := ⟨hq⟩
  have hq2 : q ≠ 2 := by
    rintro rfl
    have h := Nat.ordProj_mul_ordCompl_eq_self 3 2
    rw [hc, mul_one] at h
    have : (3 : ℕ).factorization 2 = 0 := by decide
    rw [this] at h
    norm_num at h
  have hq0 : q ≠ 0 := hq.ne_zero
  have hq1 : q ≠ 1 := hq.ne_one
  -- the order divides 1+q
  have hdvd : orderOf (2 : ZMod q) ∣ 1 + q := by
    have h2 : (2 : ZMod q) ^ (1 + q) = 1 := by
      have h := ZMod.pow_card (2 : ZMod q)
      rwa [ZMod.card q] at h
    exact orderOf_dvd_of_pow_eq_one h2
  -- the order divides the 2-part of 1+q
  have hdvd2 : orderOf (2 : ZMod q) ∣ 2 ^ (1 + q).factorization 2 := by
    have hcop : Nat.Coprime (orderOf (2 : ZMod q)) ((1 + q) / 2 ^ (1 + q).factorization 2) := by
      rw [Nat.coprime_comm]
      apply Nat.Coprime.pow_right
      intro h2d
      have h2q : 2 ∣ q := by
        have : 2 ∣ 1 + q := h2d.trans (Nat.ordCompl_dvd (1 + q) 2)
        omega
      exact hq2 ((Nat.prime_two.dvd_prime_iff_eq hq).mp h2q)
    have h := hdvd
    rw [Nat.ordProj_mul_ordCompl_eq_self (1 + q) 2, hc, mul_one] at h
    exact hcop.dvd_of_dvd_mul_right (h.trans (dvd_mul_right _ _))
  -- order is not 1
  have hne1 : orderOf (2 : ZMod q) ≠ 1 := by
    intro h
    have h1 : (2 : ZMod q) = 1 := orderOf_eq_one_iff.mp h
    have : (2 : ZMod q) - 1 = 0 := by rw [h1]; ring
    have h2 : ((2 : ℕ) : ZMod q) - 1 = 0 := by push_cast; exact this
    have h3 : ((1 : ℕ) : ZMod q) = 0 := by
      have : ((2 - 1 : ℕ) : ZMod q) = 0 := by push_cast; exact this
      simpa using this
    have : q ∣ 1 := (ZMod.natCast_eq_zero_iff 1 q).mp h3
    omega
  -- order is a power of 2, and > 1, so it is at least 2
  obtain ⟨k, hk⟩ := hdvd2
  have hkpos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · rw [h, pow_zero] at hk
      exact absurd hk.symm hne1
    · exact h
  -- the order is exactly 2 ^ k with 2 ^ k dividing 2 ^ e, and 2 ^ k > 1
  -- show k = e by showing 2 ^ k = 2 ^ e
  have hle : k ≤ (1 + q).factorization 2 := by
    by_contra hlt
    push_neg at hlt
    have : 2 ^ ((1 + q).factorization 2) ∣ 2 ^ k := pow_dvd_pow 2 (by omega)
    have hd : 2 ^ ((1 + q).factorization 2) ∣ orderOf (2 : ZMod q) := by
      rw [hk]; exact this
    -- order divides 2^e and 2^e divides order, so order = 2^e
    have heq : orderOf (2 : ZMod q) = 2 ^ ((1 + q).factorization 2) :=
      Nat.dvd_antisymm hdvd2 hd
    -- but then 2^e divides 1+q and 2^e is the full 2-part, so ordCompl = 1 forces...
    -- Actually we need to derive contradiction differently: use that order divides 1+q
    -- and 2^e is the exact power of 2 in 1+q, so order = 2^e is fine.
    -- We need k <= e; if k > e then 2^e | 2^k | order | 1+q, but also 2^(e+1) | 2^k | 1+q contradiction
    have h2k : 2 ^ (k) ∣ 1 + q := hk ▸ hdvd
    have : 2 ^ ((1 + q).factorization 2 + 1) ∣ 1 + q := by
      apply Dvd.dvd.trans _ h2k
      exact pow_dvd_pow 2 (by omega)
    have hfac := Nat.pow_factorization_dvd (1 + q) 2
    -- 2^(e+1) divides 1+q contradicts exactness
    have hlt2 : (1 + q).factorization 2 + 1 ≤ (1 + q).factorization 2 := by
      have h1 : 2 ^ ((1 + q).factorization 2 + 1) ∣ 1 + q := this
      have h2 : (1 + q).factorization 2 + 1 ≤ (1 + q).factorization 2 := by
        have hpos : 0 < 1 + q := by omega
        have := Nat.factorization_le_iff_dvd hpos (by norm_num : 0 < 2) |>.mpr h1
        exact this 2
      omega
    omega
  have hge : (1 + q).factorization 2 ≤ k := by
    -- 2^e divides 1+q, and order = 2^k. Since 2^e | 1+q and order | 1+q... 
    -- Actually need: order = 2^k, and 2^e | 1+q. Hmm, need order to be divisible by 2^e.
    -- Since ordCompl = 1, 1+q = 2^e * 1 = 2^e. So 1+q = 2^e.
    have hprod := Nat.ordProj_mul_ordCompl_eq_self (1 + q) 2
    rw [hc, mul_one] at hprod
    -- hprod : (1+q).ordProj 2 = 1+q, i.e. 2^e = 1+q
    have hpow : 2 ^ ((1 + q).factorization 2) = 1 + q := by
      rw [← hprod]
      rfl
    rw [hpow] at hdvd2
    -- hdvd2 : order | 2^e, and order = 2^k, so 2^k | 2^e, so k <= e
    rw [hk] at hdvd2
    exact Nat.le_of_pow_le_pow_left (by norm_num : 2 ≠ 0) (by omega) hdvd2
  have : k = (1 + q).factorization 2 := le_antisymm hle hge
  rw [hk, this]

end OMA.P_Erdos1052_order

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H2_R3.H1 :=
  OMA.P_Erdos1052_order.step
