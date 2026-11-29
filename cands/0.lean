import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R2.H2 := by
  intro K p hp
  refine ⟨0, ?_⟩
  intro n hn S hS hcard hnonadm hSK hpS hmin
  exfalso
  have hmem : ∀ z ∈ S, z.Prime ∧ z ≠ 2 ∧ z ^ 2 ∣ n := by
    intro z hz
    exact (hS z).mp hz
  have h2 : 2 ≤ S.card := hcard
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    have hne : p ≠ 2 := (hmem p hpS).2.1
    omega
  have hlarge : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z := by
    intro z hz
    have hz3 : 3 ≤ z := by
      have := (hmem z hz).1.two_le
      have hne : z ≠ 2 := (hmem z hz).2.1
      omega
    have := hmin z hz
    omega
  exact hnonadm hlarge
