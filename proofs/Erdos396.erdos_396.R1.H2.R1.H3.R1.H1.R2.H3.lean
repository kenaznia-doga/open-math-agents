import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R2
import Mathlib

-- Step Erdos396.erdos_396.R1.H2.R1.H3.R1.H1.R2.H3: hypothesis H3 of reduction Erdos396.erdos_396.R1.H2.R1.H3.R1.H1.R2
-- Credit: @dogaozden

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R2.H3 := by
  intro h1 h2 k hk hex
  obtain ⟨n, hn⟩ := hex
  classical
  refine ⟨(k + 2).factorial ^ 2 - (k + 2) - 1, ?_, ?_⟩
  · have hpos : 0 < (k + 2).factorial := Nat.factorial_pos _
    have hbig : (k + 2) + 1 ≤ (k + 2).factorial ^ 2 := by
      have h2 : 2 ≤ (k + 2).factorial := by
        have : 2 ≤ k + 2 := by omega
        calc (2 : ℕ) = 2.factorial := by norm_num
          _ ≤ (k + 2).factorial := Nat.factorial_le (by omega)
      nlinarith
    have heq : (k + 2).factorial ^ 2 - (k + 2) - 1 + (k + 2) + 1 = (k + 2).factorial ^ 2 := by omega
    rw [heq]
    exact dvd_refl _
  · intro j hj hjk p hp hpk
    have hpos : 0 < (k + 2).factorial := Nat.factorial_pos _
    have hbig : (k + 2) + 1 ≤ (k + 2).factorial ^ 2 := by
      have h2 : 2 ≤ (k + 2).factorial := by
        have : 2 ≤ k + 2 := by omega
        calc (2 : ℕ) = 2.factorial := by norm_num
          _ ≤ (k + 2).factorial := Nat.factorial_le (by omega)
      nlinarith
    have haj : (k + 2).factorial ^ 2 - (k + 2) - 1 + j
        = (k + 2).factorial ^ 2 - ((k + 2) + 1 - j) := by omega
    have hsub_pos : 1 ≤ (k + 2) + 1 - j := by omega
    have hsub_le : (k + 2) + 1 - j ≤ k + 2 := by omega
    have hnotdvd : ¬ p ∣ (k + 2).factorial ^ 2 - ((k + 2) + 1 - j) := by
      intro hdvd
      have hpdvdB : p ∣ (k + 2).factorial ^ 2 := by
        have : p ∣ (k + 2).factorial := by
          have hle : p ≤ k + 2 := by
            by_contra hlt
            push_neg at hlt
            have h1 : p ∣ (k + 2).factorial ^ 2 - ((k + 2) + 1 - j) := hdvd
            have h2 : (k + 2) + 1 - j < p := by omega
            have h3 : (k + 2).factorial ^ 2 - ((k + 2) + 1 - j) < p := by
              have : (k + 2).factorial ^ 2 = 0 := by
                by_contra hne
                have hpos' : 0 < (k + 2).factorial ^ 2 := by positivity
                have hle' : p ≤ (k + 2).factorial ^ 2 := by
                  by_contra h
                  push_neg at h
                  have : p ∣ (k + 2).factorial ^ 2 - ((k + 2) + 1 - j) := hdvd
                  have hlt : (k + 2).factorial ^ 2 - ((k + 2) + 1 - j) < p := by omega
                  exact absurd this (Nat.not_dvd_of_pos_of_lt (by omega) hlt)
                omega
              simp at this
            omega
          exact (Nat.Prime.dvd_factorial hp).mp this
        exact dvd_trans this (dvd_mul_right _ _)
      have hpdvd_small : p ∣ (k + 2) + 1 - j := by
        have := Nat.dvd_sub hpdvdB hdvd (by omega)
        simpa using this
      have := Nat.le_of_dvd (by omega) hpdvd_small
      omega
    rw [haj]
    have hfac : ((k + 2).factorial ^ 2 - ((k + 2) + 1 - j)).factorization p = 0 :=
      Nat.factorization_eq_zero_of_not_dvd hnotdvd
    rw [hfac]
    exact Nat.zero_le _
