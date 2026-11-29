import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H2_R3

-- Step Erdos1052.erdos_1052.R2.H2.R3.H1.R2.H2.R3.H1
-- H1: the multiplicative order of 2 modulo a Mersenne prime q equals the
-- exponent of 2 in 1+q, when the odd part of 1+q is trivial.

private lemma pow_two_sub_one_dvd {a b : ℕ} (ha : 0 < a) (h : 2 ^ a - 1 ∣ 2 ^ b - 1) : a ∣ b := by
  haveI : NeZero (2 ^ a - 1) := ⟨by omega⟩
  have hmod : (2 : ZMod (2 ^ a - 1)) ^ b = 1 := by
    have h0 : ((2 ^ b : ℕ) : ZMod (2 ^ a - 1)) = 1 := by
      have : (2 ^ b : ℕ) ≡ 1 [MOD 2 ^ a - 1] := by
        rw [Nat.ModEq]
        have hle : 1 ≤ 2 ^ b := Nat.one_le_two_pow
        omega
      exact ZMod.natCast_eq_natCast_iff.mpr (by rwa [Nat.ModEq])
    push_cast at h0
    exact h0
  have horder : orderOf (2 : ZMod (2 ^ a - 1)) = a := by
    apply Nat.dvd_antisymm
    · have := orderOf_dvd_of_pow_eq_one hmod
      exact this
    · apply orderOf_dvd_of_pow_eq_one
      have : ((2 ^ a : ℕ) : ZMod (2 ^ a - 1)) = 1 := by
        have : (2 ^ a : ℕ) ≡ 1 [MOD 2 ^ a - 1] := by
          rw [Nat.ModEq]
          omega
        exact ZMod.natCast_eq_natCast_iff.mpr (by rwa [Nat.ModEq])
      push_cast at this
      exact this
  rw [← horder]
  exact orderOf_dvd_of_pow_eq_one hmod

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H2_R3.H1 := by
  intro q hq hc
  haveI : Fact q.Prime := ⟨hq⟩
  have hq2 : q ≠ 2 := by
    rintro rfl
    norm_num at hc
  have hq_pos : 0 < q := hq.pos
  have hq_one : 1 < q := hq.one_lt
  have hm := Nat.ordProj_mul_ordCompl_eq_self (1 + q) 2
  rw [hc, mul_one] at hm
  have hpow : Nat.ordProj[2] (1 + q) = 2 ^ (1 + q).factorization 2 := rfl
  rw [hpow] at hm
  set v := (1 + q).factorization 2 with hv
  have hqeq : 1 + q = 2 ^ v := hm
  have hv_pos : 0 < v := by
    rcases Nat.eq_zero_or_pos v with h | h
    · rw [h] at hqeq
      simp at hqeq
      omega
    · exact h
  have hq_eq : q = 2 ^ v - 1 := by omega
  have h2v : (2 : ZMod q) ^ v = 1 := by
    have : ((2 ^ v : ℕ) : ZMod q) = ((1 + q : ℕ) : ZMod q) := by rw [hqeq]
    push_cast at this
    rw [this]
    simp
  set o := orderOf (2 : ZMod q) with ho
  have hdvd : o ∣ v := orderOf_dvd_of_pow_eq_one h2v
  have h2o : (2 : ZMod q) ^ o = 1 := pow_orderOf_eq_one (2 : ZMod q)
  have hq_dvd : q ∣ 2 ^ o - 1 := by
    have h0 : ((2 ^ o : ℕ) : ZMod q) = 1 := by
      push_cast
      exact h2o
    have hmod : (2 ^ o : ℕ) ≡ 1 [MOD q] := by
      rw [Nat.ModEq]
      have h1 : (2 ^ o : ℕ) % q = ((2 ^ o : ℕ) : ZMod q).val := (ZMod.val_natCast _).symm
      rw [h1, h0]
      exact (ZMod.val_one q).trans (Nat.mod_eq_of_lt hq_one)
    have hle : 1 ≤ 2 ^ o := Nat.one_le_two_pow
    rw [Nat.ModEq] at hmod
    omega
  rw [hq_eq] at hq_dvd
  have hvdvd : v ∣ o := pow_two_sub_one_dvd hv_pos hq_dvd
  exact Nat.dvd_antisymm hdvd hvdvd
