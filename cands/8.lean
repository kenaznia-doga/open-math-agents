import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R3_H3_R1_H2_R1

-- Step Erdos396.erdos_396.R3.H2.R1.H2.R3.H3.R1.H2.R1.H1
-- A prime p > n divides none of n, n-1, ..., n-k (k < n), so every valuation is zero.
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R3_H3_R1_H2_R1.H1 := by
  intro n k p hkn hnp
  apply Finset.sum_eq_zero
  intro i hi
  rw [Finset.mem_range] at hi
  apply padicValNat.eq_zero_of_not_dvd
  intro hd
  have := Nat.eq_zero_of_dvd_of_lt hd (by omega)
  omega
