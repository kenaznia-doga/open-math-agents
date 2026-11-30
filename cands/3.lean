import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H1_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1.H1.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1.H1.R1
-- Credit: @<handle>
-- H1 := ∀ q : ℕ, q.Prime → 5000 < q → q%24=1 →   (∀ j : ℕ, 0 < j → ¬(4*q^j+1).Prime) →   ∃ j t : ℕ, 0 < j ∧ 0 < t ∧     let r := 4*(3*t+1)*q^j+1     r.Prime ∧ orderOf (2:ZMod r)=4*q^j

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H1_R1.H1 := by
  intro q hq hq5 hq24 hbad
  exfalso
  have hq3 : q % 3 = 1 := by omega
  have hqj : ∀ j : ℕ, q^j % 3 = 1 := by
    intro j
    have hmod : q ≡ 1 [MOD 3] := by
      rw [Nat.ModEq]
      exact hq3
    have := hmod.pow j
    simpa using this
  have h1 : ¬ (4*q^1 + 1).Prime := hbad 1 (by norm_num)
  push_neg at h1
  obtain ⟨d, hd1, hd2, hddvd⟩ := h1
  have hdne : d ≠ 4*q^1+1 := by
    intro h
    rw [h] at hd1
    omega
  obtain ⟨r, hrd, hrprime⟩ := Nat.exists_prime_and_dvd (n := d) (by omega)
  have hrdiv : r ∣ 4*q^1+1 := hrd.trans hddvd
  have hr2 : r ≠ 2 := by
    rintro rfl
    have : (2:ℕ) ∣ 4*q^1+1 := hrdiv
    omega
  have hrnot : ¬ r ∣ 2*q^1 := by
    intro h
    have h2 : r ∣ 2*(2*q^1) := by
      rw [show 2*(2*q^1) = 4*q^1 by ring]
      exact hrdiv
    have := Nat.dvd_sub h2 (Nat.mul_dvd_mul_left 2 h)
    simp at this
    omega
  have hle : 4*q^1 ≤ r - 1 := by
    haveI : Fact r.Prime := ⟨hrprime⟩
    have hzero : (2 : ZMod r) ≠ 0 := by
      intro h
      exact hrnot ((ZMod.natCast_eq_zero_iff 2 r).mp h)
    have hdvd : orderOf (2 : ZMod r) ∣ r - 1 := ZMod.orderOf_dvd_card_sub_one hzero
    have hpow : (2 : ZMod r)^(4*q^1) = 1 := by
      have h := (ZMod.natCast_eq_zero_iff (4*q^1+1) r).mpr hrdiv
      push_cast at h
      linear_combination h
    have hord : orderOf (2 : ZMod r) = 4*q^1 := by
      apply orderOf_eq_of_pow_and_pow_div_prime (by positivity) hpow
      intro p hp hpd hcontra
      have hpd' : p ∣ 4*q^1 := hpd
      rcases (Nat.Prime.dvd_mul hp).mp hpd' with h | h
      · have hp2 : p = 2 := by
          rcases (Nat.Prime.dvd_mul hp).mp h with h' | h'
          · omega
          · omega
        subst hp2
        rw [show (4*q^1)/2 = 2*q^1 by ring_nf; omega] at hcontra
        exact hrnot (orderOf_dvd_iff_pow_eq_one.mpr hcontra)
      · have hqeq : p = q := Nat.Prime.dvd_of_dvd_pow hp h
        subst hqeq
        rw [show (4*q^1)/q = 4 by
          rw [show 4*q^1 = q*4 by ring]
          exact Nat.mul_div_cancel_left _ hq.pos] at hcontra
        have hneg : (2 : ZMod r)^(4*q^1) = -1 := by
          have h := (ZMod.natCast_eq_zero_iff (4*q^1+1) r).mpr hrdiv
          push_cast at h
          linear_combination h
        have hfour : (2 : ZMod r)^4 = 1 := hcontra
        have : (2 : ZMod r)^(4*q^1) = ((2 : ZMod r)^4)^q^1 := by
          rw [← pow_mul]
        rw [this, hfour, one_pow] at hneg
        exact absurd hneg (by decide)
    rw [hord] at hdvd
    exact Nat.le_of_dvd (by omega) hdvd
  have : r ≤ 4*q^1+1 := Nat.le_of_dvd (by omega) hrdiv
  omega
