import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H2_R1_H1_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro c hc hfac
  refine ⟨0, ?_⟩
  intro a S
  dsimp only
  intro ha _ _ _ _ _ _ q hq _
  rw [Nat.le_zero]
  exact Nat.factorization_eq_zero_of_not_dvd (fun hd => absurd hd (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_mem_primeFactors hq) (Nat.prime_of_mem_primeFactors hq).one_lt))
