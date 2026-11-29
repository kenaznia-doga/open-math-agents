import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R3.H2 := by
  unfold OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R3.H2
  refine ⟨0, ?_⟩
  intro n hn hnsq S hS hS128 hSprod h4 h3 h5 h7 h19 hN h16 h64 h31 hsmall h607 hcard hfermat h8192
  have hpos : 0 < padicValNat 2 n := by omega
  exact Nat.zero_le _
