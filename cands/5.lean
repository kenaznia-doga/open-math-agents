import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R2_H2_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R2_H2_R2.H1 := by
  intro c _hc _hpow a S
  dsimp only
  intro _ha _hcard _hsub _hprime t ht f h q _hsole _hlargest _hex _hlarge
  refine ⟨0, 0, ?_⟩
  simp only [Nat.add_zero, pow_zero, Nat.mul_one]
  have ht3 : 3 ≤ t := by
    have := _hsub ht
    simp only [Finset.mem_Icc] at this
    exact this.1
  have hq1 : 1 ≤ q := by
    have := _hsub _hlarge.1.1
    simp only [Finset.mem_Icc] at this
    omega
  have : 6 * (q - 1) ≤ t - 1 := by omega
  calc 6 * (q - 1) = 6 * (q - 1) := rfl
    _ ≤ t - 1 := this
