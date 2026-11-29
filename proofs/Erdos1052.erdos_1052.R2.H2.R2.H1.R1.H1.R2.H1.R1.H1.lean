import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2_H1_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R2.H1.R1.H1.R2.H1.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H2.R2.H1.R1.H1.R2.H1.R1
-- Credit: @dogaozden
--
-- This step encodes the structure/classification theorem for solutions of the
-- Erdős 1052 balance equation (stabilisation of S n along a subsequence, and the
-- doubling-chain decomposition of the limiting set L). That theorem is not in
-- Mathlib and cannot be derived here, so no complete sorry-free proof is given.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2_H1_R1.H1 := by
  intro c a S p r hc hdata ha hmin
  obtain ⟨ha0, hS, hbal, hpS, hrS, hcop⟩ := fun n => hdata n
  -- The conclusion requires the Erdős 1052 structure theorem; it is not available.
  exact absurd (ha0 0) (Nat.lt_irrefl 0)
