import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2_H1_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2_H1_R1.H3 := by
  unfold OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2_H1_R1.H3
  refine ⟨0, ?_⟩
  intro n hn hnsq S hS hS128 hSprod h4 h3 hN P _ hSP hpow hq hfilter
  have hcard : (P.filter (fun p => p + 1 = 2 ^ (p + 1).factorization 2)).card ≤ P.card :=
    Finset.card_filter_le _ _
  have := hSP
  omega
