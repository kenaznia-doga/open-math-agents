import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R2_H3_R1

-- Step Erdos396.erdos_396.R1.H2.R1.H2.R3.H2.R2.H3.R1.H1
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R2_H3_R1.H1 := by
  obtain ⟨D, hD, h⟩ :=
    OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R2_H3_R1.DensityTail.moving_to_full
      (fun d₀ => ⟨max d₀ 1, le_max_left _ _, fun L => by
        obtain ⟨N, hN, hlt⟩ := h d₀ L
        exact ⟨N, hN, by
          rw [show max d₀ 1 = d₀ from max_eq_left (Nat.one_le_iff_ne_zero.mpr (by omega))]
            at hlt ⊢
          exact hlt⟩⟩)
  exact ⟨D, hD, h⟩
