import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R3

-- Step Erdos1052.erdos_1052.R2.H2.R3.H1.R2.H1.R3.H1
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R3.H1 := by
  intro m D hm hodd
  constructor
  · intro havoid
    by_contra hle
    push_neg at hle
    have hpos : 0 < m := by omega
    have hminfac_prime : m.minFac.Prime := Nat.minFac_prime (by omega)
    have hminfac_dvd : m.minFac ∣ m := Nat.minFac_dvd m
    have hminfac_le : m.minFac ≤ D := by omega
    have hminfac_ne2 : m.minFac ≠ 2 := by
      rintro rfl
      exact hodd hminfac_dvd
    exact havoid m.minFac hminfac_prime hminfac_ne2 hminfac_le hminfac_dvd
  · intro hminfac r hr hr2 hrD hdvd
    have hle : r ≤ m.minFac := Nat.minFac_le_of_dvd (by omega) hdvd
    have hrpos : 0 < r := hr.pos
    have hlt : r < m.minFac := by
      rcases Nat.lt_or_ge r m.minFac with h | h
      · exact h
      · exfalso
        have heq : r = m.minFac := le_antisymm hle h
        rw [heq] at hr2
        exact hr2 hminfac_prime.two_le
    omega
