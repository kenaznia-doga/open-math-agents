import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H3_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H3_R1.H1 := by
  refine ⟨0, ?_⟩
  intro a T hstep hqmem hqdiv
  exfalso
  obtain ⟨ha16, ha262, hd, hT, hbal, h5, h19, h3sum, h37, h2331, hsplit, hz⟩ := hstep
  have hd8 : (8 : ℕ) ∉ ({1,2,3,5,7,8,9,11,13,269,271,311,313,347,353,383} : Finset ℕ) := by
    decide
  have h8 := hd 8 (by norm_num) (by norm_num) hd8
  simp only [show 2*8 = 16 from rfl] at h8
  exact h8 ha16
