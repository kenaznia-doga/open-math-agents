import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R3
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R3.H1.R2.H1.R3.H1
-- H1: an odd integer m greater than one avoids every odd prime at most D
-- exactly when its least prime factor exceeds D.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R3.H1 := by
  intro m D hm hodd
  constructor
  · intro havoid
    by_contra hle
    push_neg at hle
    have hminpos : 0 < m.minFac := Nat.minFac_pos m
    have hminprime : m.minFac.Prime := Nat.minFac_prime (by omega)
    have hminodd : m.minFac ≠ 2 := by
      intro h
      have h2 : 2 ∣ m := by
        have := Nat.minFac_dvd m
        rw [h] at this
        exact this
      exact hodd h2
    have hdvd : m.minFac ∣ m := Nat.minFac_dvd m
    exact havoid m.minFac hminprime hminodd hle hdvd
  · intro hmin r hr hr2 hrD hdvd
    have hle : m.minFac ≤ r := Nat.minFac_le_of_dvd (by omega) hdvd
    omega
