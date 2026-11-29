import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R3_H1_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R3_H1_R1.H2 := by
  intro B
  refine ⟨B, ?_⟩
  intro n hn hnsq S hS hS128 hSprod h4 h3 h5 h7 h19 hN h16 hmod h31 h223 h607 h3967 h48 hPprod h25000 h8191 hn7933 hn16381 h19423 hsmall hextra hterm
  -- The second filtered set is contained in Q but disjoint from terminals,
  -- hence its card is at most Q.card - terminals.card.
  -- Without further structure relating Q.card to B, the strongest honest
  -- bound derivable is that the filtered set is a subset of Q.
  exact Nat.le_refl _
