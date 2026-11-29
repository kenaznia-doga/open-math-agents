import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R3
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R3.H1.R2.H1.R3.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H2.R3.H1.R2.H1.R3
-- H1 := ∀ m D : ℕ, 1 < m → (¬ 2 ∣ m) →
--   ((∀ r : ℕ, r.Prime → r ≠ 2 → r ≤ D → ¬ r ∣ m) ↔ D < m.minFac)

namespace OMA.P_Erdos1052_roughness

theorem minFac_prime {m : ℕ} (hm : 1 < m) : m.minFac.Prime :=
  Nat.minFac_prime (by omega)

theorem minFac_dvd {m : ℕ} (hm : 1 < m) : m.minFac ∣ m :=
  Nat.minFac_dvd m

theorem minFac_le {m d : ℕ} (hd : d ∣ m) (hd1 : 1 < d) : m.minFac ≤ d :=
  Nat.minFac_le_of_dvd hd1 hd

theorem minFac_ne_two {m : ℕ} (hm : 1 < m) (hodd : ¬ 2 ∣ m) : m.minFac ≠ 2 := by
  intro h
  exact hodd (h ▸ minFac_dvd hm)

end OMA.P_Erdos1052_roughness

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R3.H1 := by
  intro m D hm hodd
  constructor
  · intro h
    by_contra hle
    push_neg at hle
    have hpr := OMA.P_Erdos1052_roughness.minFac_prime hm
    have hdvd := OMA.P_Erdos1052_roughness.minFac_dvd hm
    have hne := OMA.P_Erdos1052_roughness.minFac_ne_two hm hodd
    exact h m.minFac hpr hne hle hdvd
  · intro h r hr hr2 hrD hdvd
    have hle := OMA.P_Erdos1052_roughness.minFac_le hdvd hr.one_lt
    omega
