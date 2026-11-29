import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R3

-- Step Erdos1052.erdos_1052.R2.H2.R3.H1.R2.H1.R3.H1
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R3.H1 := by
  intro m D hm hodd
  constructor
  · intro h
    by_contra hle
    push_neg at hle
    have hmin := Nat.minFac_prime (by omega : m ≠ 1)
    have hminle : m.minFac ≤ D := by omega
    have hminmem : m.minFac ∈ m.primeFactors := Nat.minFac_mem_primeFactors (by omega)
    have hminne : m.minFac ≠ 2 := by
      rintro rfl
      exact hodd (Nat.minFac_dvd m ▸ Nat.dvd_of_mod_eq_zero rfl)
    exact h m.minFac hmin hminne hminle (Nat.minFac_dvd m)
  · intro h r hr hr2 hrD hd
    have hle : m.minFac ≤ r := Nat.minFac_le_of_dvd (Nat.Prime.one_lt hr) hd
    omega
