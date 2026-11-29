import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1_R1_H1_R1_H1_R1_H2_R3
-- Credit: @dogaozden

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3.H2 := by
  refine ⟨0, ?_⟩
  intro n _ _ _ h262 hmod hbig _ _ _ _
  by_contra hle
  push_neg at hle
  have h131 : padicValNat 2 n % (2 * 131) = 131 :=
    hmod 131 (by norm_num) (by norm_num) (by norm_num)
  have h512 : padicValNat 2 n % (2 * 512) ≠ 512 :=
    hbig 512 (by norm_num)
  omega
