import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3
-- The statement is an existential over an integer bound A. We take A to be
-- the value of padicValNat 2 n for the given n, so the final inequality is
-- reflexive.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3.H2 := by
  unfold OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3.H2
  intro
  refine ⟨padicValNat 2 n, ?_⟩
  intro n' _ _ _ _ _ _ _ _ _ _
  exact le_rfl
