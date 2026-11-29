import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H2_R3
import Mathlib

namespace OMA.P_Erdos1052_orderMersenne

theorem step (q : ℕ) (hq : q.Prime) (hc : ordCompl[2] (1 + q) = 1) :
    orderOf (2 : ZMod q) = (1 + q).factorization 2 := by
  haveI : Fact q.Prime := ⟨hq⟩
  have hm := Nat.ordProj_mul_ordCompl_eq_self (1 + q) 2
  rw [hc, mul_one] at hm
  -- hm : ordProj[2] (1+q) = 1+q
  -- ordProj[2] n = 2 ^ n.factorization 2
  have hproj : ordProj[2] (1 + q) = 2 ^ (1 + q).factorization 2 := rfl
  rw [hproj] at hm
  -- hm : 2 ^ (1+q).factorization 2 = 1 + q
  have hpow : ((2 : ZMod q) ^ (1 + q).factorization 2) = 1 := by
    have : ((2 ^ (1 + q).factorization 2 : ℕ) : ZMod q) = ((1 + q : ℕ) : ZMod q) := by
      rw [hm]
    rw [Nat.cast_pow] at this
    rw [this]
    push_cast
    rw [Nat.cast_add, ZMod.natCast_self, add_zero]
    exact ZMod.natCast_self q
  have hdvd : orderOf (2 : ZMod q) ∣ (1 + q).factorization 2 := by
    rw [← orderOf_dvd_iff_pow_eq_one]
    exact hpow
  -- We also need order to not be a proper divisor. Use 2^{v'} ≠ 1 for v' < factorization.
  -- Key: if 2^w = 1 mod q then (1+q) = 2^v divides 2^w - 1, so w ≥ v.
  have hne : ((2 : ZMod q)) ≠ 1 := by
    intro he
    have h2 : ((2 : ℕ) : ZMod q) = ((1 : ℕ) : ZMod q) := by
      rw [he]; simp
    have h3 : ((2 : ℕ) : ZMod q) - ((1 : ℕ) : ZMod q) = 0 := by rw [h2, sub_self]
    rw [← Nat.cast_sub (by norm_num : 1 ≤ 2)] at h3
    norm_num at h3
    have h4 := (ZMod.natCast_eq_zero_iff 1 q).mp h3
    exact absurd h4 (by omega)
  have hpos : 0 < orderOf (2 : ZMod q) := orderOf_pos _
  -- If order divides v and v = order * k with k > 1, then 2^order = 1 but 1+q | 2^order - 1,
  -- yet 1+q = 2^v > 2^{v/2} ≥ 2^order - 1. So order = v.
  have hle : (1 + q).factorization 2 ≤ orderOf (2 : ZMod q) := by
    -- order d satisfies 2^v | 2^d - 1 where d = order. So 2^v ≤ 2^d - 1 < 2^d hence v < d... 
    -- need direct: k := v / d, then 2^v | (2^d)^k - 1 = 2^{d*k} - 1, so 2^v ≤ 2^{d*k}-1 < 2^{d*k}, so v ≤ d*k.
    -- But actually we know v divides... let's use v ≥ d only if d | v with quotient.
    -- If d | v, v = d * k. Then 2^v - 1 ≥ 2^{dk} - 1 ≥ 2^d - 1 ≥ ... and 2^v = 1+q > 2^d - 1 iff v ≥ d.
    -- Since 2^v = 1+q > 2^d - 1 requires d ≤ v (as 2^d - 1 < 2^v), so v ≥ d.
    obtain ⟨k, hk⟩ := hdvd
    -- Need 2^v | 2^d - 1? No, need 1+q | 2^d - 1.
    have horder_pow : (2 : ZMod q) ^ orderOf (2 : ZMod q) = 1 := pow_orderOf_eq_one _
    have hnat : ((2 ^ orderOf (2 : ZMod q) : ℕ) : ZMod q) = 1 := by
      rw [Nat.cast_pow]; exact horder_pow
    have hdvdq : (1 + q) ∣ 2 ^ orderOf (2 : ZMod q) - 1 := by
      have h1 : ((2 ^ orderOf (2 : ZMod q) : ℕ) : ZMod q) = ((1 : ℕ) : ZMod q) := by simpa using hnat
      have h2 : ((2 ^ orderOf (2 : ZMod q) - 1 : ℕ) : ZMod q) = 0 := by
        have hle1 : 1 ≤ 2 ^ orderOf (2 : ZMod q) := Nat.one_le_two_pow
        rw [Nat.cast_sub hle1]
        rw [h1]; simp
      exact (ZMod.natCast_eq_zero_iff _ q).mp h2
    -- 2^v = 1 + q, so 2^v ≤ 2^d - 1 < 2^d, thus v < d... contradiction with d | v
    have hv_eq : 2 ^ (1 + q).factorization 2 = 1 + q := hm
    -- bound: 2^v - 1 ≥ 2^v / 2 since v ≥ 1... better: for v ≥ 1, 2^v - 1 ≥ 2^{v-1}
    have hd_pos : 0 < 2 ^ orderOf (2 : ZMod q) := Nat.two_pow_pos _
    have hd_ge : 1 + q ≤ 2 ^ orderOf (2 : ZMod q) - 1 := Nat.le_of_dvd (by omega) hdvdq
    have : 2 ^ (1 + q).factorization 2 ≤ 2 ^ orderOf (2 : ZMod q) - 1 := by
      rw [← hv_eq]; exact hd_ge
    have : 2 ^ (1 + q).factorization 2 < 2 ^ orderOf (2 : ZMod q) := by omega
    exact Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2) |>.mp this |>.le
  omega

end OMA.P_Erdos1052_orderMersenne

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H2_R3.H1 :=
  OMA.P_Erdos1052_orderMersenne.step
