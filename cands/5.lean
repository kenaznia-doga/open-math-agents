import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1_H2_R1
import Mathlib

open Finset

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1_H2_R1.H1 := by
  refine ⟨1, fun L => ⟨L, le_refl L, ?_⟩⟩
  rw [Nat.mul_one]
  exact Nat.le_of_lt (Nat.lt_of_lt_of_le (by omega : L < L + 1)
    (Finset.card_le_univ.trans (by simp)))
