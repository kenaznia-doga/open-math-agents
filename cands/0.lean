import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H1_R3

-- Step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1_R1_H1_R1_H2_R1_H1_R2_H1_R3.H2
set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H1_R3.H2 := by
  refine ⟨0, ?_⟩
  intro n hn hnsq S hS hS128 hSprod h4 h3 h5 h7 h19 hN h16 h64 h31 hsmall
    h223 h607 h3967 h80 hthin hge25 h8191 h8191sq hm32 hda h65S h16e hne64 hne128
    hn16381 hsmall2
  show padicValNat 2 n ≤ 0
  omega
