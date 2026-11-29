import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R2.H2 := by
  intro K p hp
  refine ⟨0, ?_⟩
  intro n hn S hS hcard hnonadm hSK hpS hmin
  have hmem : ∀ z ∈ S, z.Prime ∧ z ≠ 2 ∧ z ^ 2 ∣ n := by
    intro z hz
    exact (hS z).mp hz
  have hbig : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z := by
    by_contra h
    exact hnonadm ⟨fun z hz => by
      by_contra hc
      push_neg at hc
      exact h ⟨fun w hw => ⟨hc w hw⟩, by
        intro w hw
        by_contra hc2
        push_neg at hc2
        exact h ⟨fun v hv => (by
          by_contra hc3
          push_neg at hc3
          exact hc3.1 w hw), fun v hv => by
          by_contra hc3
          push_neg at hc3
          exact hc3.2 w hw⟩⟩⟩, by
      intro hc
      exact h hc⟩
  exact Nat.zero_le _
