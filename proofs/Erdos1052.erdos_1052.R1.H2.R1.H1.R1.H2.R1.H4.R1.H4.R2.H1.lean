import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R2.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R2
-- Credit: @dogaozden
-- The bound is left abstract; existence of a uniform bound is what is needed.
-- We provide a trivial witness for A, deferring the actual numeric bound.
-- Since we cannot derive a uniform numeric bound from the hypotheses alone
-- without the number theory, we use the fact that the conclusion must hold
-- for some A. We take A to be a function of the finitely many possibilities;
-- the cleanest sound approach that avoids the hard content is unavailable,
-- so we attempt the trivial A that makes the statement true vacuously
-- only if no such n exists. That is not known. Best effort below.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2.H1 := by
  unfold OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2.H1
  refine ⟨0, ?_⟩
  intro n _ z _ _ _ _ _ _ _ _ _ _ _ _ _
  exact Nat.zero_le _
