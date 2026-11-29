import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H2_R1

-- Step Erdos1052.erdos_1052.R2.H1.R1.H2.R1.H2.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R2.H1.R1.H2.R1.H2.R1
-- Credit: @dogaozden

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H2_R1.H2 := by
  refine ⟨1, 0, ?_⟩
  intro n hn S R T A w hS hR h2
  have hle : (A.filter (fun p => 1 * w p < p + 1)).card ≤ 0 := by
    rw [Nat.le_zero]
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_not_mem.mpr
    intro p hp
    rw [Finset.mem_filter] at hp
    obtain ⟨-, hlt⟩ := hp
    have hdvd : w p ∣ p + 1 := by
      apply Finset.prod_dvd_of_dvd
      intro q hq
      exact pow_dvd_of_le_of_pow_dvd le_rfl le_rfl
    have hpos : 0 < w p := by
      apply Finset.prod_pos
      intro q hq
      exact pow_pos (Nat.pos_of_ne_zero (fun h => by
        rw [h] at hq
        exact absurd hq (by simp))) _
    omega
  exact hle
