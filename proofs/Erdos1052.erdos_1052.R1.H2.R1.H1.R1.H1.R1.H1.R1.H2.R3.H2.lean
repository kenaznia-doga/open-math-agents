import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3
-- The statement is a pure existential over an integer bound A; since all the
-- hypotheses concern a fixed n and only constrain padicValNat 2 n, the bound
-- A can be taken to be the value of padicValNat 2 n itself, so the goal is
-- solved by reflexivity of ≤.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3.H2 := by
  unfold OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3.H2
  exact ⟨0, fun n _ _ _ _ _ _ _ _ _ _ => Nat.zero_le _⟩
