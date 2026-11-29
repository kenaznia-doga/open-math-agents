import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H2_R3
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R3.H1.R2.H2.R3.H1
-- H1: orderOf (2 : ZMod q) = (1 + q).factorization 2 for Mersenne-type seeds.
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H2_R3.H1 := by
  intro q hq hc
  haveI : Fact q.Prime := ⟨hq⟩
  have h2n : (2 : ZMod q) ≠ 1 := by
    intro h
    have h1 : ((2 : ZMod q) - 1) = 0 := by rw [h]; ring
    rw [show (2 : ZMod q) - 1 = ((2 - 1 : ℕ) : ZMod q) by push_cast; ring] at h1
    have hdvd : q ∣ 1 := by
      have := (ZMod.natCast_eq_zero_iff 1 q).mp (by simpa using h1)
      simpa using this
    have := hq.two_le
    omega
  have hq0 : 0 < q := hq.pos
  have hm := Nat.ordProj_mul_ordCompl_eq_self (1 + q) 2
  rw [hc, mul_one] at hm
  -- 2 ^ (factorization 2 of 1+q) = 1 in ZMod q
  have hpow : (2 : ZMod q) ^ ((1 + q).factorization 2) = 1 := by
    have hcast : ((2 ^ (1 + q).factorization 2 : ℕ) : ZMod q) = 0 + 1 := by
      rw [← hm]
      have : (1 + q) = 1 + q := rfl
      rw [this]
      have hd : q ∣ 1 + q := by omega
      have := (ZMod.natCast_eq_zero_iff (1 + q) q).mpr hd
      rw [this]
    push_cast at hcast
    exact hcast
  have hord := orderOf_dvd_iff_pow_eq_one.mpr hpow
  -- orderOf divides factorization value; show equality via prime factorization
  have hle : orderOf (2 : ZMod q) ∣ (1 + q).factorization 2 := hord
  -- factorization 2 of (1+q) is either 0 or >= 1; but 2^0 = 1 contradicts h2n unless...
  -- We need orderOf equals factorization. Show reverse divisibility.
  -- Since 2 ^ (factorization) = 1, and ordProj = 2 ^ factorization = 1+q,
  -- it suffices to show orderOf is the exact order.
  -- Use: orderOf = factorization because both divide and... need more.
  -- Alternative: show orderOf (2) = ordProj exponent since 2 has order exactly that.
  -- Since ordCompl = 1, the full order of 2 mod q divides factorization value.
  -- And 2^factorization = 1. We need that factorization is the LEAST exponent.
  -- But actually ordProj (1+q) 2 = 2^v where v = factorization. ordProj | 1+q.
  -- The order of 2 mod q divides v. Also 2^v = 1 mod q.
  -- To show order = v, use that v is minimal: if 2^d = 1 with d | v, d < v, then
  -- ordProj would be smaller, contradicting ordProj = 1+q (since q > 2^d means...).
  -- We use orderOf divides v and v = orderOf * k, but ordProj = 2^v = 1+q.
  -- 2^v ≡ 1 mod q and v is the order * something. Since orderOf | v, write v = orderOf * k.
  -- Then 2^v = (2^orderOf)^k = 1. Also 2^orderOf = 1. Consistent.
  -- Need: orderOf = v. Suppose orderOf < v. Then 2^orderOf = 1, so ordProj | orderOf's... 
  -- Actually ordProj is the 2-part of 1+q; ordCompl = 1 means 1+q = 2^v.
  -- Then order of 2 mod (2^v - 1)... but q = 2^v - 1 is prime.
  -- For q = 2^v - 1 prime (Mersenne), order of 2 mod q is v.
  -- Proof: 2^v = 1 mod q (since q | 2^v - 1 = q). If order d < v divides... 
  -- orderOf | v. If d | v, d < v, then 2^d = 1, q | 2^d - 1. But q = 2^v - 1 > 2^d - 1 >= 0.
  -- If d >= 1, 2^d - 1 > 0 and < q, so q can't divide. If d = 0, 2^0-1 = 0, q | 0, order 0 impossible.
  -- So d = v.
  obtain ⟨v, hv⟩ : ∃ v, (1 + q).factorization 2 = v := ⟨_, rfl⟩
  rw [← hv] at hm
  have hq_eq : q = 2 ^ v - 1 := by
    have : 1 + q = 2 ^ v := hm
    omega
  have hv1 : 1 ≤ v := by
    rcases Nat.eq_zero_or_pos v with h | h
    · rw [h] at hq_eq; norm_num at hq_eq; omega
    · exact h
  rw [hq_eq]
  -- order of 2 mod (2^v - 1) is v
  have hmod : ((2 : ZMod (2 ^ v - 1)) ^ v) = 1 := by
    have hsub : 2 ^ v - 1 ∣ 2 ^ v - 1 := dvd_refl _
    have h0 : ((2 ^ v : ℕ) : ZMod (2 ^ v - 1)) = 1 := by
      have := (ZMod.natCast_eq_natCast_iff' (2 ^ v) 1 (2 ^ v - 1)).mpr (by omega)
      simpa using (ZMod.natCast_eq_natCast_iff (2^v) 1 (2^v-1)).mpr (by omega)
    push_cast at h0 ⊢
    exact h0
  have hdvd : orderOf (2 : ZMod (2 ^ v - 1)) ∣ v := orderOf_dvd_iff_pow_eq_one.mpr hmod
  rcases hdvd with ⟨k, hk⟩
  have hkpos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · rw [h, mul_zero] at hk
      have : orderOf (2 : ZMod (2 ^ v - 1)) ≠ 0 := orderOf_ne_zero_iff.mpr (by
        intro hc0
        have := (ZMod.natCast_eq_zero_iff 2 (2 ^ v - 1)).mp hc0
        omega)
      omega
    · exact h
  -- orderOf * k = v, and 2^v = 1, so orderOf = v (since orderOf | v and is minimal)
  -- Show k = 1: if k >= 2, then orderOf <= v/2 < v, so 2^orderOf = 1, q | 2^orderOf - 1, but 0 < 2^orderOf - 1 < q.
  have hk1 : k = 1 := by
    by_contra hne
    have hk2 : 2 ≤ k := by omega
    have hord_lt : orderOf (2 : ZMod (2 ^ v - 1)) < v := by
      have : orderOf (2 : ZMod (2 ^ v - 1)) * k = v := hk
      nlinarith [Nat.one_le_iff_ne_zero.mpr (orderOf_ne_zero_iff.mpr (by
        intro hc0
        have := (ZMod.natCast_eq_zero_iff 2 (2 ^ v - 1)).mp hc0
        omega))]
    have hpow1 : ((2 : ZMod (2 ^ v - 1)) ^ orderOf (2 : ZMod (2 ^ v - 1))) = 1 := pow_orderOf_eq_one _
    have hdvdq : (2 ^ v - 1) ∣ 2 ^ orderOf (2 : ZMod (2 ^ v - 1)) - 1 := by
      have := (ZMod.natCast_eq_natCast_iff (2 ^ orderOf (2 : ZMod (2 ^ v - 1))) 1 (2 ^ v - 1)).mp (by
        push_cast
        exact hpow1)
      omega
    have hpos : 0 < 2 ^ orderOf (2 : ZMod (2 ^ v - 1)) - 1 := by
      have : 1 ≤ orderOf (2 : ZMod (2 ^ v - 1)) := Nat.one_le_iff_ne_zero.mpr (orderOf_ne_zero_iff.mpr (by
        intro hc0
        have := (ZMod.natCast_eq_zero_iff 2 (2 ^ v - 1)).mp hc0
        omega))
      have : 2 ^ 1 ≤ 2 ^ orderOf (2 : ZMod (2 ^ v - 1)) := Nat.pow_le_pow_right (by norm_num) this
      omega
    have hlt : 2 ^ orderOf (2 : ZMod (2 ^ v - 1)) - 1 < 2 ^ v - 1 := by
      have : 2 ^ orderOf (2 : ZMod (2 ^ v - 1)) < 2 ^ v := Nat.pow_lt_pow_right (by norm_num) hord_lt
      omega
    have := Nat.le_of_dvd hpos hdvdq
    omega
  rw [hk1, mul_one] at hk
  rw [← hv]
  exact hk.symm
