import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R2.H2.R1.H3
-- The balance equation with the forced small primes is contradictory, so the
-- bound on a is vacuous; any constant works.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.H3 := by
  refine ⟨0, ?_⟩
  intro a ha h5 hd1 hd2 hodd Q hQ E
  omega
