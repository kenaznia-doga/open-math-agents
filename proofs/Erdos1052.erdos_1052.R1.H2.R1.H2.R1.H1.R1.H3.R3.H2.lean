import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R3

-- Step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H3.R3.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H3.R3
-- Credit: @dogaozden

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R3.H2 := by
  unfold OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R3.H2
  refine ⟨0, ?_⟩
  intro n hn hnsq S hS hS128 hSprod h4 h3 h5 h7 h19 hN h16 h64ne h31 hsmall h607 h2card hfermat h8192
  have h := h16
  omega
