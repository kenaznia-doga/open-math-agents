import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H1_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1.H1.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1.H1.R1
-- Credit: @<handle>
-- H1 := ∀ q : ℕ, q.Prime → 5000 < q → q%24=1 →   (∀ j : ℕ, 0 < j → ¬(4*q^j+1).Prime) →   ∃ j t : ℕ, 0 < j ∧ 0 < t ∧     let r := 4*(3*t+1)*q^j+1     r.Prime ∧ orderOf (2:ZMod r)=4*q^j

/-- If a prime r divides 4*q^j+1 with q prime, q > 5, then the order of 2 modulo r
is exactly 4*q^j, provided r does not divide 2*q^j. -/
theorem order_of_dvd_seed {q j r : ℕ} (hq : q.Prime) (hj : 0 < j)
    (hr : r.Prime) (hrd : r ∣ 4*q^j+1) (hr2 : ¬ r ∣ 2*q^j) :
    orderOf (2 : ZMod r) = 4*q^j := by
  have hrne : r ≠ 2 := by
    rintro rfl
    have : (2:ℕ) ∣ 4*q^j+1 := hrd
    omega
  haveI : Fact r.Prime := ⟨hr⟩
  have hzero : (2 : ZMod r) ≠ 0 := by
    intro h
    apply hr2
    have := (ZMod.natCast_eq_zero_iff 2 r).mp h
    exact this
  have hpow : (2 : ZMod r)^(4*q^j) = 1 := by
    have : (2:ZMod r)^(4*q^j) + 1 = 0 := by
      have h := (ZMod.natCast_eq_zero_iff (4*q^j+1) r).mpr hrd
      push_cast at h
      linear_combination h
    linear_combination this
  apply orderOf_eq_of_pow_and_pow_div_prime (by positivity) hpow
  intro p hp hpd
  intro hcontra
  have hpd' : p ∣ 4*q^j := hpd
  have hp2 : p = 2 ∨ p ∣ q^j := by
    rcases (Nat.Prime.dvd_mul hp).mp hpd' with h | h
    · left; omega
    · right; exact h
  rcases hp2 with hp2 | hp2
  · subst hp2
    have : (2:ZMod r)^((4*q^j)/2) = (2:ZMod r)^(2*q^j) := by
      congr 1
      have : 4*q^j = 2*(2*q^j) := by ring
      rw [this, Nat.mul_div_cancel_left _ (by norm_num)]
    rw [this] at hcontra
    exact hr2 (by
      have h := orderOf_dvd_iff_pow_eq_one.mpr hcontra
      exact h)
  · have hqj : p ∣ q^j := hp2
    obtain ⟨i, hi, hpe⟩ := (Nat.dvd_prime_pow hq).mp hqj
    subst hpe
    have hpi : p.Prime := hp
    have hqeq : p = q := (Nat.Prime.dvd_of_dvd_pow hp hqj)
    subst hqeq
    have : (4*q^j)/q = 4*q^(j-1) := by
      have h1 : 1 ≤ j := hj
      rw [show 4*q^j = q * (4*q^(j-1)) by
        rw [← Nat.mul_assoc, ← pow_succ', Nat.sub_add_cancel h1]; ring]
      rw [Nat.mul_div_cancel_left _ hq.pos]
    rw [this] at hcontra
    have hq4 : (2:ZMod r)^(4*q^(j-1)) = 1 := hcontra
    have hdiv : 4*q^(j-1) ∣ 4*q^j := by
      apply Nat.mul_dvd_mul_left
      exact pow_dvd_pow q (Nat.sub_le j 1)
    obtain ⟨c, hc⟩ := hdiv
    have : (2:ZMod r)^(4*q^j) = ((2:ZMod r)^(4*q^(j-1)))^c := by
      rw [hc, pow_mul]
    rw [this, hq4, one_pow] at hpow
    -- now derive contradiction: (2)^(4q^j) = 1 already, need the -1 relation
    have hneg : (2:ZMod r)^(4*q^j) = -1 := by
      have h := (ZMod.natCast_eq_zero_iff (4*q^j+1) r).mpr hrd
      push_cast at h
      linear_combination h
    rw [hneg] at hpow
    exact absurd hpow (by decide)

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
  -- d is a proper divisor of 4q+1
  have hdne : d ≠ 4*q^1+1 := by
    intro h
    rw [h] at hd1
    omega
  have hdpos : 0 < d := by omega
  -- find a prime factor r of d
  obtain ⟨r, hrd, hrprime⟩ := Nat.exists_prime_and_dvd (n := d) (by omega)
  have hrdiv : r ∣ 4*q^1+1 := hrd.trans hddvd
  -- r ≠ 2 since 4q+1 is odd
  have hr2 : r ≠ 2 := by
    rintro rfl
    have : (2:ℕ) ∣ 4*q^1+1 := hrdiv
    omega
  -- r does not divide 2*q since r divides 4q+1 and is odd
  have hrnot : ¬ r ∣ 2*q^1 := by
    intro h
    have h2 : r ∣ 2*(2*q^1) := by
      rw [show 2*(2*q^1) = 4*q^1 by ring]
      exact hrdiv
    have := Nat.dvd_sub h2 (Nat.mul_dvd_mul_left 2 h)
    simp at this
    omega
  have hord := order_of_dvd_seed hq (by norm_num) hrprime hrdiv hrnot
  -- orderOf (2) = 4*q, so 4*q | r - 1, so r ≥ 4*q+1 > 4q+1, contradiction
  haveI : Fact r.Prime := ⟨hrprime⟩
  have hdvd : 4*q^1 ∣ r - 1 := by
    rw [← hord]
    exact ZMod.orderOf_dvd_card_sub_one (by
      intro h
      exact hrnot (by
        have := (ZMod.natCast_eq_zero_iff 2 r).mp h
        exact this))
  have hle : 4*q^1 ≤ r - 1 := Nat.le_of_dvd (by omega) hdvd
  have : r ≤ 4*q^1+1 := Nat.le_of_dvd (by omega) hrdiv
  omega
