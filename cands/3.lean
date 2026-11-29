import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R2
import Mathlib

open Finset in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R2.H1 := by
  unfold OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R2.H1
  intro c hc hsq hcard hlt
  refine ⟨0, ?_⟩
  intro a S b u ha hScard hSsub hSprime heq p hpS h3 hpmod hpdvd hpdvdU hr
  omega
