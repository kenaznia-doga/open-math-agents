import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H2_R3
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R3.H1.R2.H2.R3.H1: H1 identifies the order of 2 mod q with the
-- exponent of 2 in 1 + q, using that this exponent is prime and 2 is not 1 mod q.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H2_R3.H1 := by
  intro q hq hc
  have hq2 : q ≠ 2 := by
    intro h
    subst h
    norm_num at hc
  haveI : Fact q.Prime := ⟨hq⟩
  have hq3 : 3 ≤ q := by
    have := hq.two_le
    omega
  have hqne : q ≠ 0 := hq.ne_zero
  have hqne1 : q ≠ 1 := hq.ne_one
  -- 2 is not 1 mod q
  have h2ne : (2 : ZMod q) ≠ 1 := by
    intro h
    have h' : (2 : ZMod q) - 1 = 0 := by rw [h]; ring
    have : ((2 - 1 : ℕ) : ZMod q) = 0 := by push_cast; ring_nf; exact h'
    have : (1 : ZMod q) = 0 := by simpa using this
    exact hqne1 ((ZMod.natCast_eq_zero_iff 1 q).mp this)
  -- 2^(1+q) = 1 mod q
  have hpow : (2 : ZMod q) ^ (1 + q) = 1 := by
    have h := ZMod.pow_card (2 : ZMod q)
    rw [ZMod.card] at h
    rw [← h]
    rfl
  -- ordProj * ordCompl = 1 + q
  have hm := Nat.ordProj_mul_ordCompl_eq_self (1 + q) 2
  rw [hc, mul_one] at hm
  -- the order divides ordProj
  have hdvd : orderOf (2 : ZMod q) ∣ Nat.ordProj (1 + q) 2 := by
    rw [Nat.ordProj_def]
    apply orderOf_dvd_of_pow_eq_one
    rw [← hpow, ← hm]
  have hpos : 0 < orderOf (2 : ZMod q) := orderOf_pos _
  -- ordProj is a power of 2, so it is a prime power; its divisors are powers of 2
  obtain ⟨k, hk⟩ : ∃ k, Nat.ordProj (1 + q) 2 = 2 ^ k := ⟨_, rfl⟩
  rw [hk] at hdvd
  obtain ⟨j, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
  -- order is 2^j, and 2^j divides 2^k, so j ≤ k
  have hjle : j ≤ k := by
    have := Nat.pow_dvd_pow_iff_le_right (by norm_num : 2 ≠ 1) |>.mp (hj ▸ hdvd)
    exact this
  -- 2^j is not 1, so j ≠ 0
  have hj0 : j ≠ 0 := by
    rintro rfl
    rw [pow_zero] at hj
    exact h2ne hj
  have hj1 : 1 ≤ j := by omega
  -- order = 2^j and 2^j = 2^k would mean j = k; we show k = j via factorization
  have hle : orderOf (2 : ZMod q) ≤ 2 ^ k := by
    rw [hj]
    exact Nat.pow_le_pow_right (by norm_num) hjle
  -- factorization 2 of 1+q equals k
  have hfac : (1 + q).factorization 2 = k := by
    rw [← hk]
    exact Nat.factorization_pow_self Nat.prime_two
  rw [hfac, ← hj]
  -- reduce to: orderOf 2 = 2^j where 2^j = orderOf 2; trivial
  rfl
