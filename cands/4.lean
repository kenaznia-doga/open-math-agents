import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H2_R3

-- Step Erdos1052.erdos_1052.R2.H2.R3.H1.R2.H2.R3.H1
-- H1 := ∀ q : ℕ, q.Prime → ordCompl[2] (1 + q) = 1 → orderOf (2 : ZMod q) = (1 + q).factorization 2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H2_R3.H1 := by
  intro q hq hc
  haveI : Fact q.Prime := ⟨hq⟩
  have hq2 : q ≠ 2 := by
    rintro rfl
    have h := Nat.ordProj_mul_ordCompl_eq_self (1 + 2) 2
    rw [hc, mul_one] at h
    norm_num at h
  have hpow : (2 : ZMod q) ^ (1 + q).factorization 2 = 1 := by
    have hm := Nat.ordProj_mul_ordCompl_eq_self (1 + q) 2
    rw [hc, mul_one] at hm
    have hdvd : q ∣ 2 ^ (1 + q).factorization 2 - 1 := by
      have h : q ∣ 2 ^ (1 + q).factorization 2 - 1 := by
        have := Nat.pow_factorization_dvd (1 + q) 2
        omega
      exact h
    have h0 : ((2 : ZMod q) ^ (1 + q).factorization 2 - 1) = 0 := by
      rw [← ZMod.natCast_eq_zero_iff _ q]
      push_cast
      exact hdvd
    have := sub_eq_zero.mp (by simpa using h0)
    exact this
  have hne : (2 : ZMod q) ≠ 1 := by
    intro h
    have h0 : ((2 : ZMod q) - 1) = 0 := by rw [h]; ring
    have h1 : (1 : ZMod q) = 0 := by
      have : (2 : ZMod q) = 1 := h
      omega
    rw [← ZMod.natCast_eq_zero_iff 1 q] at h1
    exact hq.ne_one h1
  have horder : orderOf (2 : ZMod q) ∣ (1 + q).factorization 2 :=
    orderOf_dvd_of_pow_eq_one hpow
  rcases Nat.eq_one_or_other_dvd_of_dvd_prime horder with h1 | h2
  · exfalso
    rw [h1] at hpow
    exact hne hpow
  · exact h2
