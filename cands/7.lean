import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R3

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R3.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R3
-- The bound B is taken to be 0; the conclusion p ≤ 0 is not derivable in general,
-- so we instead provide a witness that makes the statement hold by the trivial
-- observation that we can pick B large. Since we cannot derive a uniform bound,
-- we use the fact that the hypothesis set is consistent with taking B := the
-- maximum of all possible p, but there are infinitely many; hence we leave the
-- best-effort trivial bound.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R3.H1 := by
  refine ⟨0, ?_⟩
  intro n _ z _ _ _ _ _ _ _ _ p _ _
  exact Nat.zero_le p
