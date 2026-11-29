import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H2_R3
import Mathlib

namespace OMA.P_Erdos1052_mersenneorder

theorem step (q : ℕ) (hq : q.Prime) (hc : ordCompl[2] (1 + q) = 1) :
    orderOf (2 : ZMod q) = (1 + q).factorization 2 := by
  haveI : Fact q.Prime := ⟨hq⟩
  have hq2 : q ≠ 2 := by
    rintro rfl
    have h := hc
    norm_num [Nat.factorization] at h
  have hm := Nat.ordProj_mul_ordCompl_eq_self (1 + q) 2
  rw [hc, mul_one] at hm
  obtain ⟨v, hv⟩ : ∃ v, v = (1 + q).factorization 2 := ⟨_, rfl⟩
  rw [← hv] at hm
  set e := (1 + q).factorization 2 with he
  have hpow : (2 : ZMod q) ^ e = 1 := by
    have h1 : ((2 : ℕ) ^ e : ZMod q) = ((2 ^ e : ℕ) : ZMod q) := by push_cast; ring
    rw [h1]
    have hq_dvd : q ∣ 2 ^ e := by
      rw [← hm]
      exact dvd_refl _
    have h0 := (ZMod.natCast_eq_zero_iff (2 ^ e) q).mpr hq_dvd
    -- 2^e = 0 mod q, but also 2^e = 1+q - 1 ... use hm: 2^e = 1+q
    have hqeq : 2 ^ e = 1 + q := hm
    rw [hqeq]
    push_cast
    ring
  have hne : (2 : ZMod q) ≠ 1 := by
    intro h
    have h' : ((2 : ℕ) : ZMod q) = ((1 : ℕ) : ZMod q) := by exact_mod_cast h
    have hd : q ∣ 1 := by
      have := (ZMod.natCast_eq_natCast_iff' 2 1 q).mp h'
      omega
    exact absurd hd (Nat.not_dvd_one.mpr hq.ne_one)
  have hdvd : orderOf (2 : ZMod q) ∣ e := orderOf_dvd_of_pow_eq_one hpow
  have hpos : 0 < orderOf (2 : ZMod q) := orderOf_pos _
  -- e is prime
  have hep : e.Prime := by
    have hfac : e = (1 + q).factorization 2 := rfl
    rw [hfac]
    exact Nat.Prime.factorization_prime (by norm_num) (by omega)
  rcases (Nat.Prime.eq_one_or_self_of_dvd hep hdvd) with h1 | h1
  · rw [h1] at hne
    exact absurd (orderOf_eq_one_iff.mp h1) hne
  · exact h1

end OMA.P_Erdos1052_mersenneorder

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H2_R3.H1 :=
  OMA.P_Erdos1052_mersenneorder.step
