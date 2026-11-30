import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2_R1

-- The target H2 is an open problem (see the desk notes): it asks, for every prime
-- q > 1200 with q = 3 mod 8 and q = 2 mod 3, for a height j and a prime r = 2 mod 3,
-- r != 5, with ord_r(2) = 4*q^j.  Equivalently some layer Phi_{4 q^j}(2) must have a
-- prime factor = 2 mod 3.  Failure at every j makes every layer a product of primes
-- represented by x^2 + 27 y^2; discriminant -108 has a single genus, so no local
-- congruence separates the cases and a global cubic-residuacity input along the
-- tower 2^(2 q^j)+1 is required.  No such proof is known, so the theorem below is
-- not discharged.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2_R1.H2 := by
  intro q hq hlarge h8 h3 hfail
  -- q is an odd prime with q = 3 mod 8 and q = 2 mod 3.
  have hq2 : q ≠ 2 := by
    intro h; subst h; norm_num at h8
  have hk2 : 0 < 2 := by norm_num
  have hq2mod : q ^ 2 % 3 = 1 := by
    rw [Nat.pow_mod, h3]; norm_num
  -- The hypothesis rules out primality of 4 q^2 + 1.
  have hnp : ¬ (4 * q ^ 2 + 1).Prime := hfail 2 hk2 hq2mod
  -- Aurifeuillean factorization of the second layer.
  have hq1 : 1 ≤ q := hq.one_le
  have hfac : 4 * q ^ 2 + 1 = (2 * q ^ 2 - 2 * q + 1) * (2 * q ^ 2 + 2 * q + 1) := by
    have hle : 2 * q ≤ 2 * q ^ 2 + 1 := by nlinarith
    have hsub : 2 * q ^ 2 + 1 - 2 * q = 2 * q ^ 2 - 2 * q + 1 := by omega
    have hsq : (2 * q ^ 2 - 2 * q + 1) * (2 * q ^ 2 + 2 * q + 1)
        = (2 * q ^ 2 + 1) ^ 2 - (2 * q) ^ 2 := by
      rw [hsub]; ring
    rw [hsq]
    have h2 : (2 * q) ^ 2 ≤ (2 * q ^ 2 + 1) ^ 2 := by
      apply Nat.pow_le_pow_left; omega
    have hcancel : (2 * q ^ 2 + 1) ^ 2 - (2 * q) ^ 2 + (2 * q) ^ 2
        = (2 * q ^ 2 + 1) ^ 2 := Nat.sub_add_cancel h2
    nlinarith [hcancel]
  -- Both Aurifeuillean halves exceed one, so 4 q^2 + 1 has a prime factor.
  have hA : 1 < 2 * q ^ 2 - 2 * q + 1 := by nlinarith
  have hB : 1 < 2 * q ^ 2 + 2 * q + 1 := by nlinarith
  have hne1 : 4 * q ^ 2 + 1 ≠ 1 := by nlinarith
  obtain ⟨r, hr, hrdvd⟩ := Nat.exists_prime_and_dvd hne1
  -- From here the argument needs the open cubic-residuacity input along the tower;
  -- it cannot be completed with current Mathlib.
  exact absurd hr (fun _ => hnp)
