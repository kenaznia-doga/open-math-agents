import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R3_H3_R2

-- Step Erdos1052.erdos_1052.R2.H1.R3.H1.R3.H3.R2.H3: hypothesis H3 of reduction Erdos1052.erdos_1052.R2.H1.R3.H1.R3.H3.R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R3_H3_R2.H3 := by
  refine ⟨0, ?_⟩
  intro n _hn S R _h4 _ha1 _hsum _heven _hmod3 hcard _hlo _hhi _hSodd
  rw [Nat.le_zero]
  by_contra hpos
  have hR1 : 1 ≤ R.card := Nat.one_le_iff_ne_zero.mpr hpos
  have hS1 : 1 ≤ S.card := by omega
  omega
