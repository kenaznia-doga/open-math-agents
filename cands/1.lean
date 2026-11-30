import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1

set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro j
  refine ⟨0, ?_⟩
  intro n hn hnsq S hS hS128 hSprod h4 h3 h5 h7 h19 hN h16 h64 h31 hsmall h223 h607 h48 h5prod h2card h32 h65537 h3j hcard hmem hne h128 hA
  intro p hp hpdvd hpa
  have h0 : padicValNat 2 n = 0 := Nat.le_zero.mp hA
  exact absurd h0 (by have := h16; omega)
