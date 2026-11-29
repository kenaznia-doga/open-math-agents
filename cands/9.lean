import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R3

namespace OMA.P_Erdos1052_roughness

theorem minFac_gt_iff (m D : ℕ) (hm : 1 < m) :
    (∀ r : ℕ, r.Prime → r ≠ 2 → r ≤ D → ¬ r ∣ m) ↔ D < m.minFac := by
  constructor
  · intro h
    by_contra hle
    push_neg at hle
    have hmf := Nat.minFac_prime (by omega : m ≠ 1)
    have hmfd := Nat.minFac_dvd m
    have hne2 : m.minFac ≠ 2 := by
      intro h2
      have h2d : 2 ∣ m := h2 ▸ hmfd
      omega
    exact h m.minFac hmf hne2 hle hmfd
  · intro h r hr hr2 hrD hd
    have := Nat.minFac_le_of_dvd (by omega : 0 < r) hd
    omega

end OMA.P_Erdos1052_roughness

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R3.H1 := by
  intro m D hm hodd
  exact OMA.P_Erdos1052_roughness.minFac_gt_iff m D hm
