import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H2_R3
import Mathlib

namespace OMA.P_Erdos1052_order_mersenne

theorem order_eq_factorization (q : ℕ) (hq : q.Prime) (hmer : ordCompl[2] (1 + q) = 1) :
    orderOf (2 : ZMod q) = (1 + q).factorization 2 := by
  haveI : Fact q.Prime := ⟨hq⟩
  have hq2 : q ≠ 2 := by
    rintro rfl
    have := hmer
    norm_num [Nat.factorization_prime] at this
  have hq0 : q ≠ 0 := hq.ne_zero
  -- 2 is a unit in ZMod q
  have hunit : IsUnit (2 : ZMod q) := by
    rw [ZMod.isUnit_iff_coprime]
    exact (Nat.Prime.coprime_iff_not_dvd hq).mpr (by omega)
  -- Let e be the order.
  set e := orderOf (2 : ZMod q) with he
  -- 2^e = 1
  have hpow : (2 : ZMod q) ^ e = 1 := pow_orderOf_eq_one _
  -- e divides q - 1
  have hdvd : e ∣ q - 1 := by
    have := orderOf_dvd_card_univ (α := ZMod q)
    rw [ZMod.card q] at this
    exact this
  -- e is the 2-part of q+1... we use ordProj/ordCompl.
  -- 2^e = 1 in ZMod q means q ∣ 2^e - 1
  have hq_dvd : q ∣ 2 ^ e - 1 := by
    have h := (ZMod.natCast_eq_zero_iff (2 ^ e - 1) q).mp ?_
    · exact h
    · have : ((2 : ZMod q) ^ e - 1) = 0 := by rw [hpow]; ring
      have hcast : ((2 ^ e - 1 : ℕ) : ZMod q) = (2 : ZMod q) ^ e - 1 := by
        push_cast
        ring
      rw [hcast]
      exact this
  -- Since ordCompl[2] (1+q) = 1, the 2-part of q+1 is everything.
  -- Show that e = (1+q).factorization 2.
  -- Key: 2^(1+q) ≡ 1 mod q by Fermat, and ordProj * ordCompl = 1+q.
  have hordproj := Nat.ordProj_mul_ordCompl_eq_self (1 + q) 2
  rw [hmer, mul_one] at hordproj
  -- hordproj : ordProj[2] (1+q) = 1+q
  -- ordProj[2] n = 2 ^ (n.factorization 2)
  rw [Nat.ordProj_def] at hordproj
  -- So 2 ^ ((1+q).factorization 2) = 1 + q.
  -- Thus 2^(1+q) = 2^(2^v)... We want e = v where v = (1+q).factorization 2.
  set v := (1 + q).factorization 2 with hv
  have h2v : 2 ^ v = 1 + q := hordproj
  -- q ∣ 2^e - 1 and q = 2^v - 1.
  have hq_eq : q = 2 ^ v - 1 := by omega
  -- e ∣ q - 1 = 2^v - 2
  -- Also 2^v ≡ 1 mod q so e ∣ v? No, e is the order, and 2^v = 1 mod q.
  -- So e ∣ v.
  have he_dvd_v : e ∣ v := by
    have h2v1 : (2 : ZMod q) ^ v = 1 := by
      have : ((2 ^ v : ℕ) : ZMod q) = 1 := by
        rw [h2v]
        -- (1+q) : ZMod q = 1
        push_cast
        rw [ZMod.natCast_self]
        ring
      push_cast at this
      exact this
    exact orderOf_dvd_iff_pow_eq_one.mpr h2v1
  -- And v ∣ e: since 2^e = 1 mod q, q ∣ 2^e - 1, i.e. 2^v - 1 ∣ 2^e - 1.
  -- Then v ∣ e (standard: if 2^v - 1 ∣ 2^e - 1 and v ≥ 1 then v ∣ e).
  have hv_dvd_e : v ∣ e := by
    rcases Nat.eq_zero_or_pos v with hv0 | hvpos
    · -- v = 0 means 2^0 = 1 = 1+q, so q = 0, contradiction
      rw [hv0] at h2v
      norm_num at h2v
      omega
    · -- Use the lemma: (2^v - 1) ∣ (2^e - 1) → v ∣ e
      have hdvd' : 2 ^ v - 1 ∣ 2 ^ e - 1 := by
        rw [← hq_eq]
        exact hq_dvd
      exact Nat.dvd_of_pow_sub_one_dvd_pow_sub_one hvpos hdvd'
  have : e = v := Nat.dvd_antisymm he_dvd_v hv_dvd_e
  exact this

end OMA.P_Erdos1052_order_mersenne

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H2_R3.H1 :=
  OMA.P_Erdos1052_order_mersenne.order_eq_factorization
