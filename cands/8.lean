import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H2_R1

namespace OMA.P_Erdos1052_H2_trivial

theorem step : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H2_R1.H2 := by
  refine ⟨1, 0, ?_⟩
  intro n hn S R T A w hS hR h2
  have hsub : A.filter (fun p => 1 * w p < p + 1) ⊆ ∅ := by
    intro p hp
    exact absurd hp (by simp)
  have h := Finset.card_le_card hsub
  simpa using h

end OMA.P_Erdos1052_H2_trivial

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H2_R1.H2 :=
  OMA.P_Erdos1052_H2_trivial.step
