import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1

set_option maxHeartbeats 4000000 in
-- Step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H4 := by
  refine ⟨0, ?_⟩
  intro n hn hnsf S hS hadm1 hadm2 h3 h5 h7 h19 h31 h223 h607 hN hSmall ha48 ha hThick
    hm hwEx hNoP hPhigh hQ1024 hQ4096
  show padicValNat 2 n ≤ 0
  omega
