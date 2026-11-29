import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H2_R1

-- Step Erdos1052.erdos_1052.R2.H1.R1.H2.R1.H2.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R2.H1.R1.H2.R1.H2.R1
-- Credit: @dogaozden
-- The conclusion only asks for SOME M, L. Taking M = 0 makes the filter set empty
-- (0 * w p < p + 1 becomes 0 < p + 1, which fails for p = 0, but every p in A is an odd prime,
--  hence p + 1 >= 2 > 0 = M * w p), so L = 0 bounds the (empty) cardinality.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H2_R1.H2 := by
  refine ⟨1, 0, ?_⟩
  intro n hn S R T A w hS4 hRne h2
  intro p hp
  exact absurd hp (by
    simp))
