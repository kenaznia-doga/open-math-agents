import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R3
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R3.H1.R2.H1.R3.H1
-- H1 := ∀ m D : ℕ, 1 < m → ¬ 2 ∣ m →
--   ((∀ r, r.Prime → r ≠ 2 → r ≤ D → ¬ r ∣ m) ↔ D < m.minFac)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R3.H1 := by
  intro m D hm hmodd
  constructor
  · -- forward: if no odd prime ≤ D divides m, then D < m.minFac
    intro h
    by_contra hle
    push_neg at hle
    -- m.minFac ≤ D
    have hmf_pos : 0 < m.minFac := Nat.minFac_pos m
    have hmf_prime : m.minFac.Prime := Nat.minFac_prime (by omega : m ≠ 1)
    have hmf_dvd : m.minFac ∣ m := Nat.minFac_dvd m
    have hmf_ne2 : m.minFac ≠ 2 := by
      intro he
      rw [he] at hmf_dvd
      exact hmodd hmf_dvd
    exact h m.minFac hmf_prime hmf_ne2 hle hmf_dvd
  · -- backward: if D < m.minFac, then no odd prime ≤ D divides m
    intro h r hr hr2 hrD hrdvd
    have hle : r ≤ m.minFac := Nat.le_minFac_of_dvd (by omega : m ≠ 1) hrdvd
    omega
