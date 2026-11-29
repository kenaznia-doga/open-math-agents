import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R3
import Mathlib

namespace OMA.P_Erdos1052_roughness

theorem minFac_gt_iff (m D : ℕ) (hm : 1 < m) :
    D < m.minFac ↔ ∀ r : ℕ, r.Prime → r ≤ D → ¬ r ∣ m := by
  constructor
  · intro h r hr hrD hd
    have hle : m.minFac ≤ r := Nat.minFac_le_of_dvd hr.two_le hd
    omega
  · intro h
    by_contra hc
    push_neg at hc
    have hpos : 0 < m.minFac := Nat.minFac_pos m
    have hprime : m.minFac.Prime := Nat.minFac_prime (by omega)
    have hdvd : m.minFac ∣ m := Nat.minFac_dvd m
    exact h m.minFac hprime hc hdvd

end OMA.P_Erdos1052_roughness

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R3.H1 := by
  intro m D hm hodd
  constructor
  · intro h r hr hr2 hrD hd
    exact h r hr hr2 hrD hd
  · intro h
    have key := (OMA.P_Erdos1052_roughness.minFac_gt_iff m D hm).mpr
      (fun r hr hrD hd => h r hr (by
        intro h2
        rw [h2] at hr
        exact hr.ne_one rfl) hrD hd)
    exact key
