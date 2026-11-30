import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H1_R3

set_option maxHeartbeats 1000000 in
-- Step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R2.H1.R3.H1
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H1_R3.H1 := by
  refine ⟨0, ?_⟩
  intro n hn hnsq S hS hadm1 hadm2 h4d h3n h5n h7n h19n hres h16 h64 h31 hl
      h223 h607 h3967 h80 hthin hge25 h8191 hn8191sq hm32 hda h65S h16e hne64 hne128
      h16381 hsmall
  show padicValNat 2 n ≤ 0
  omega
