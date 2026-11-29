import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R1.H2 := by
  intro c hc hc2
  refine ⟨0, ?_⟩
  intro a S b u ha hcard hsub hprime heq
  have hsum0 : (∑ p ∈ S.filter (fun p => 3 ≤ cardFactors (ordCompl[2] (1 + p))),
      ((S.filter (fun r => r ∣ 1 + p)).card - 1)) = 0 := by
    apply Finset.sum_eq_zero
    intro p hp
    rw [Finset.mem_filter] at hp
    omega
  rw [hsum0]
