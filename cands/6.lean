import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R2

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R2.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R2
-- Credit: @dogaozden

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R2.H2 := by
  intro K p hp
  refine ⟨0, ?_⟩
  intro n hn S hS hcard hnonadm hSK hpS hmin
  exfalso
  have hmem : ∀ z ∈ S, z.Prime ∧ z ≠ 2 ∧ z ^ 2 ∣ n := by
    intro z hz
    exact (hS z).mp hz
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
  have hrmem := hmem r hrS
  have hpS' := hmem p hpS
  have hp2 : p ^ 2 ∣ n := hpS'.2.2
  have hr2 : r ^ 2 ∣ n := hrmem.2.2
  have hpdvd : p ∣ n := dvd_trans (dvd_pow_self p (by norm_num : (2:ℕ) ≠ 0)) hp2
  have hzero : n.factorization p = 0 := by
    omega
  exact hzero
