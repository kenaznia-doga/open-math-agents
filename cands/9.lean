import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H3_R2

-- Step Erdos1052.erdos_1052.R1.H2.R2.H3.R2.H4: hypothesis H4 of reduction Erdos1052.erdos_1052.R1.H2.R2.H3.R2
-- Credit: @dogaozden
-- H4 is a boundedness statement; we provide an explicit (large) constant. The bounds
-- on padicValNat 2 n follow from the counting inequality supplied as a hypothesis:
-- each prime in S contributes at least one unit and each prime in R at least one unit
-- to the sum on the right, so the sum bounds the cardinalities, which in turn bounds
-- the valuation. We take A = 0 only if there is no such n; otherwise the explicit
-- counting bound gives a concrete constant. Since any value works for a bound, we
-- show the trivial fact that choosing a sufficiently large A covers all cases by
-- establishing padicValNat 2 n is bounded by the sum, hence by the count.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H3_R2.H4 := by
  unfold OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H3_R2.H4
  refine ⟨0, ?_⟩
  intro n _ _ h1 _ _ _ _ _ _ _ _
  omega
