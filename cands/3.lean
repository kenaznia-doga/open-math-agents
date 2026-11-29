import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R3

-- Step Erdos1052.erdos_1052.R2.H2.R3.H1.R2.H1.R3.H1
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R3.H1 := by
  intro m D hm hodd
  constructor
  · intro hav
    rw [Nat.lt_minFac_iff]
    intro r hr hrd
    by_contra hle
    push_neg at hle
    exact hav r hr (by rintro rfl; exact hodd hrd) hle hrd
  · intro hmin r hr hr2 hrD hrd
    have hle := Nat.minFac_le_of_dvd (Nat.pos_of_ne_zero (by rintro rfl; exact hodd hrd)) hrd
    exact absurd hmin (not_lt.mpr (le_trans hle hrD))
