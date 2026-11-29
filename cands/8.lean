import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R3

-- Step Erdos1052.erdos_1052.R2.H2.R3.H1.R2.H1.R3.H1
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R3.H1 := by
  intro m D hm hodd
  constructor
  · intro hrough
    by_contra hle
    push_neg at hle
    -- hle : m.minFac ≤ D
    have hpos := Nat.minFac_pos m
    have hp : m.minFac.Prime := Nat.minFac_prime (by omega)
    have hne2 : m.minFac ≠ 2 := by
      intro h
      exact hodd (h ▸ Nat.minFac_dvd m)
    exact hrough m.minFac hp hne2 hle (Nat.minFac_dvd m)
  · intro hlt r hr hr2 hrD hd
    have hpm : r.Prime := hr
    have hle : m.minFac ≤ r := Nat.minFac_le_of_dvd (by omega) hd
    omega
