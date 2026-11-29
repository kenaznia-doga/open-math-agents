import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R3_H3_R3
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R3_H3_R3.H3 := by
  classical
  refine ⟨0, ?_⟩
  intro n hn S R hS h2 hsum heven hmod3 hSR hRS hdiv p hpR
  exact Nat.zero_le _
