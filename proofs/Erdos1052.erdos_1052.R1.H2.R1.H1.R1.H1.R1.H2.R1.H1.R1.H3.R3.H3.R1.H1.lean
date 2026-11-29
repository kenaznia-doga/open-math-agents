import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H3_R1

open Finset

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H3_R1.H1 := by
  refine ⟨0, ?_⟩
  intro a T hstep hpath h q hqT hqdiv hpath2
  obtain ⟨hmod, ha, hd, hTprime, hbal, h57, huniq, hsum3, h37, h2331, hfac, hbig⟩ := h
  have hqprime := (hTprime q hqT).1
  obtain ⟨t, htprime, ht53, htdiv, h32t, hq1697⟩ := hbig q hqT hqdiv
  have hqpos : 0 < q := hqprime.pos
  omega
