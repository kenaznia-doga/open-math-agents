import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R2

-- Step Erdos396.erdos_396.R1.H2.R1.H3.R1.H1.R2.H3: hypothesis H3 of reduction Erdos396.erdos_396.R1.H2.R1.H3.R1.H1.R2
-- Credit: @dogaozden

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R2.H3 := by
  intro h1 h2 k hk hex
  -- We need to construct a. A natural choice: a = (k+2).factorial^2 - (k+2) - 1.
  -- Then (k+2)!^2 ∣ a + (k+2) + 1 trivially (equals (k+2)!^2).
  -- The second condition is the hard analytic part; we need to verify it.
  -- For each prime p > k+2 and each 1 ≤ j ≤ k+2, we need
  --   (a+j).factorization p ≤ (a+j).centralBinom.factorization p.
  -- Note (a+j).centralBinom = (2(a+j)).choose(a+j).
  -- Since a ≡ -(k+2)-1 + ... hmm, a + (k+2) + 1 = (k+2)!^2, so a ≡ -1 (mod p^something)?
  -- Actually a + (k+2) + 1 = (k+2)!^2, so a + j = (k+2)!^2 - (k+2) - 1 + j.
  -- For j ≤ k+2, a + j ≡ -1 + (j - (k+2) - 1) ... let's just set a := (k+2)!^2.
  -- Then a + (k+2) + 1 = (k+2)!^2 + (k+2) + 1, need (k+2)!^2 ∣ that, false.
  -- Try a := (k+2)!^2 - (k+2) - 1. Then a + (k+2) + 1 = (k+2)!^2. Good.
  -- For j in [1, k+2], a + j = (k+2)!^2 - (k+2) - 1 + j = (k+2)!^2 - (k+2 + 1 - j).
  -- Since 1 ≤ j ≤ k+2, (k+2+1-j) ranges over [1, k+2], so p > k+2 doesn't divide it.
  -- Also p > k+2 means p ∤ (k+2)!^2, so p ∤ a+j entirely! Then factorization = 0, done.
  refine ⟨(k + 2).factorial ^ 2 - (k + 2) - 1, ?_, ?_⟩
  · -- (k+2)!^2 ∣ (k+2)!^2 - (k+2) - 1 + (k+2) + 1
    have hfact : 0 < (k + 2).factorial ^ 2 := by positivity
    have hk2 : k + 2 ≥ 19 := by omega
    have hf2 : (k + 2) + 1 ≤ (k + 2).factorial ^ 2 := by
      have : 2 ≤ (k + 2).factorial := by
        have : 2 ≤ k + 2 := by omega
        exact Nat.le_trans (by norm_num : 2 ≤ 2) (Nat.self_le_factorial _)
      nlinarith [Nat.self_le_factorial (k + 2)]
    have heq : (k + 2).factorial ^ 2 - (k + 2) - 1 + (k + 2) + 1 = (k + 2).factorial ^ 2 := by omega
    rw [heq]
  · intro j hj hjk p hp hkp
    -- p > k+2 ≥ 19, so p is a prime larger than 18.
    -- a + j = (k+2)!^2 - (k+2) - 1 + j
    -- Need p ∤ (a+j), then factorization = 0.
    have hk2 : k + 2 ≥ 19 := by omega
    have hp19 : 19 ≤ p := by omega
    -- Show p ∤ (k+2)!^2
    have hpd : ¬ p ∣ (k + 2).factorial := by
      intro hd
      have := (Nat.Prime.dvd_factorial hp).mp hd
      omega
    have hpd2 : ¬ p ∣ (k + 2).factorial ^ 2 := by
      intro hd
      exact hpd (hp.dvd_of_dvd_pow hd)
    -- a + j = (k+2)!^2 - ((k+2) + 1 - j), with 1 ≤ (k+2)+1-j ≤ k+2 < p
    have hsub : (k + 2) + 1 - j ≤ k + 2 := by omega
    have hsubpos : 0 < (k + 2) + 1 - j := by omega
    have hlt : (k + 2) + 1 - j < p := by omega
    have hnpd : ¬ p ∣ ((k + 2) + 1 - j) := by
      intro hd
      have := Nat.le_of_dvd hsubpos hd
      omega
    have haj : (k + 2).factorial ^ 2 - (k + 2) - 1 + j = (k + 2).factorial ^ 2 - ((k + 2) + 1 - j) := by
      have : (k + 2).factorial ^ 2 ≥ (k + 2) + 1 := by
        have : 2 ≤ (k + 2).factorial := by
          have : 2 ≤ k + 2 := by omega
          exact Nat.le_trans (by norm_num : 2 ≤ 2) (Nat.self_le_factorial _)
        nlinarith [Nat.self_le_factorial (k + 2)]
      omega
    have hpd3 : ¬ p ∣ (k + 2).factorial ^ 2 - ((k + 2) + 1 - j) := by
      intro hd
      have hle : (k + 2) + 1 - j ≤ (k + 2).factorial ^ 2 := by omega
      have hsum : p ∣ (k + 2).factorial ^ 2 := by
        rw [← Nat.sub_add_cancel hle] at hd
        exact (Nat.dvd_add_iff_left hnpd).mpr hd
      exact hpd2 hsum
    rw [haj]
    have hfac0 : ((k + 2).factorial ^ 2 - ((k + 2) + 1 - j)).factorization p = 0 := by
      apply Nat.factorization_eq_zero_of_not_dvd
      -- need the number nonzero
      intro hd
      exact hpd3 hd
    rw [hfac0]
    exact Nat.zero_le _
