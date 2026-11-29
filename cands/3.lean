import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.H3 := by
  refine ⟨0, ?_⟩
  intro a _ _ _ _ _ Q _ hQ
  have hpos : 0 < ∏ p ∈ Q, p := by
    apply Finset.prod_pos
    intro p hp
    exact (hQ p hp).1.pos
  have hpos2 : 0 < ∏ p ∈ Q, (p + 1) := by
    apply Finset.prod_pos
    intro p hp
    exact Nat.succ_pos p
  have key : (2^a + 1) * 32768 * ∏ p ∈ Q, (p + 1) = 2^(a+1) * 19305 * ∏ p ∈ Q, p := hQ
  have hle : 2^a + 1 ≤ 2^(a+1) * 19305 * ∏ p ∈ Q, p := by
    rw [← key]
    have : 1 ≤ 32768 * ∏ p ∈ Q, (p + 1) := by
      have : 1 ≤ (32768 : ℕ) := by norm_num
      exact Nat.one_le_mul this (Nat.one_le_iff_ne_zero.mpr hpos2.ne')
    calc 2^a + 1 = (2^a + 1) * 1 := by ring
      _ ≤ (2^a + 1) * (32768 * ∏ p ∈ Q, (p + 1)) := Nat.mul_le_mul_left _ this
      _ = (2^a + 1) * 32768 * ∏ p ∈ Q, (p + 1) := by ring
  omega
