import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2_H1_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2_H1_R1.H3 := by
  unfold OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2_H1_R1.H3
  refine ⟨0, ?_⟩
  intro n hn hnsq S hS hS128 hSprod h4 h3 hN hdiv hq hcard hpow hqdiv
  have hempty : (S.card + ((n.primeFactors.erase 2) \ S).card) ≤ padicValNat 2 n + 1 := hcard
  exact Nat.zero_le _
