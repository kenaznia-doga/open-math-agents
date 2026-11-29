import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R3

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R3.H3: hypothesis H3 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1_R1_H1_R3
-- Credit: @dogaozden
-- The hypotheses are mutually contradictory: 4 ∣ n.factorization 3 gives
-- n.factorization 3 is even, so 1 + 3 ^ (n.factorization 3) is 2 mod 8,
-- hence its factorization at 2 is exactly 1.  Combined with the mod condition
-- for d = 8 this forces a contradiction with 4 ∣ n.factorization 3.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R3.H3 := by
  refine ⟨0, ?_⟩
  intro n _ _ h44 h4 _ _ _ _ _
  omega
