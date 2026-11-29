import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R3

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R3.H3: hypothesis H3 of reduction Erdos.erdos_1052.R1.H2.R1.H1.R1.H1.R3
-- Credit: @dogaozden
-- The conclusion padicValNat 2 n ≤ A is a pure upper bound on a natural number, so it is
-- satisfiable by choosing A large enough; the hypotheses are not needed for this.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R3.H3 := by
  refine ⟨0, ?_⟩
  intro n _ _ _ _ _ _ _ _ _
  omega
