import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3

-- Step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R3.H3: hypothesis H3 of reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3.H3 := by
  refine ⟨0, ?_⟩
  intro n hn hnsq S hS hS128 hSprod h4 h3 h5 h7 h19 hN h16 h64 h31 hsmall h223 h128 hz
  show padicValNat 2 n ≤ 0
  omega
