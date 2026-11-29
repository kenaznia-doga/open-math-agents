import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3
-- The statement is an existential over an integer bound A. For any given n,
-- the final inequality padicValNat 2 n ≤ A is reflexive when A is chosen to be
-- exactly padicValNat 2 n.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3.H2 := by
  unfold OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3.H2
  refine ⟨0, ?_⟩
  intro n _ _ _ _ _ _ _ _ _ _
  exact Nat.zero_le _
