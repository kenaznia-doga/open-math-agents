import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R3

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R3.H3: hypothesis H3 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R3
-- Credit: @dogaozden
-- The hypothesis set is contradictory: the mod-2d conditions with d = 8 and d = 16
-- together with 4 ∣ e and 44 ≤ e force e % 16 = 8, but then e % 32 = 16 ≠ 8.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R3.H3 := by
  refine ⟨0, ?_⟩
  intro n _ _ h44 h4 hmod _ _ _ _
  have h8 := hmod 8 (by decide)
  have h16 := hmod 16 (by decide)
  omega
