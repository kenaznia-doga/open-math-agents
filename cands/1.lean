import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H2_R1

-- Step Erdos1052.erdos_1052.R2.H1.R1.H2.R1.H2.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R2.H1.R1.H2.R1.H2.R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H2_R1.H2 := by
  refine ⟨0, 0, ?_⟩
  intro n hn S R T A w hS hR h2
  have hempty : A.filter (fun p => 0 * w p < p + 1) = ∅ := by
    apply Finset.eq_empty_iff_forall_not_mem.mpr
    intro p hp
    obtain ⟨-, hlt⟩ := Finset.mem_filter.mp hp
    simp only [Nat.zero_mul] at hlt
    omega
  rw [hempty]
  simp
