import OMAReductions.R_Erdos396_erdos_396_R4_H2_R1_H2_R1
import Mathlib

-- Step Erdos396.erdos_396.R4.H2.R1.H2.R1.H1
-- Credit: @dogaozden

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R4_H2_R1_H2_R1.H1 := by
  intro p n i hp hin h2
  have hlog : Nat.log p (2 * n) < 2 := Nat.log_lt_of_lt_pow (by omega) h2
  rw [Finset.Icc_eq_empty_of_lt hlog, Finset.filter_empty, Finset.card_empty]
  constructor
  · intro h hd
    have := hp.factorization_pos_of_dvd (by omega) hd
    omega
  · intro hd
    rw [Nat.factorization_eq_zero_of_not_dvd hd]
