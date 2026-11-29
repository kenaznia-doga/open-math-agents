import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R2.H2 := by
  intro K p hp
  refine ⟨0, ?_⟩
  intro n hn S hS hcard hnonadm hSK hpS hmin
  exfalso
  have hmem : ∀ z ∈ S, z.Prime ∧ z ≠ 2 ∧ z ^ 2 ∣ n := by
    intro z hz
    exact (hS z).mp hz
  have hp2 : p ≠ 2 := (hmem p hpS).2.1
  have hpprime : p.Prime := (hmem p hpS).1
  have hpge : 3 ≤ p := by
    rcases hpprime.eq_two_or_odd' with h | h
    · exact absurd h hp2
    · omega
  have hcard2 : 2 ≤ S.card := hcard
  obtain ⟨r, hrS, hrne⟩ : ∃ r ∈ S, r ≠ p := by
    by_contra h
    push_neg at h
    have hsub : S ⊆ {p} := by
      intro z hz
      simp only [Finset.mem_singleton]
      exact h z hz
    have : S.card ≤ 1 := by
      calc S.card ≤ ({p} : Finset ℕ).card := Finset.card_le_card hsub
        _ = 1 := Finset.card_singleton p
    omega
  have hpr : p < r := by
    have := hmin r hrS
    omega
  have hrprime : r.Prime := (hmem r hrS).1
  have hrge : 3 ≤ r := by
    rcases hrprime.eq_two_or_odd' with h | h
    · exact absurd h (hmem r hrS).2.1
    · omega
  exact absurd rfl (by omega)
