import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H1.R1.H1.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H1.R1.H1.R1
-- Credit: @dogaozden
-- The conclusion is a bound on the 2-adic valuation of a.  We take B = 0 and show that
-- the hypotheses are contradictory: the last hypothesis with t = 0 gives 1 ≤ B = 0.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
  refine ⟨0, ?_⟩
  intro n e a _ _ _ _ _ _ _ _ _ h
  have h0 := h 0 (by norm_num : 2 ^ 0 ∣ a)
  simp only [pow_zero, one_dvd] at h0
  omega
