import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R3_H3_R1_H2_R1

-- Step Erdos396.erdos_396.R3.H2.R2.H2.R3.H3.R1.H2.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R3.H2.R2.H2.R3.H3.R1.H2.R1
-- Credit: @LordMike
-- n - i is positive (since i ≤ k < n) and strictly below p (since n < p), so p does not divide it
-- and the p-adic valuation is zero.

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R3_H3_R1_H2_R1.H1 := by
  intro n k p i hkn hik hnp
  apply padicValNat.eq_zero_of_not_dvd
  intro hd
  have := Nat.eq_zero_of_dvd_of_lt hd (by omega)
  omega
