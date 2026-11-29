import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R3.H2 := by
  refine ⟨0, ?_⟩
  intro a hroots hdisj hbal
  by_cases ha : a = 0
  · omega
  · exfalso
    have hodd : Odd (2^a + 1) := by
      rcases Nat.exists_eq_succ_of_ne_zero ha with ⟨n, rfl⟩
      exact (show Even (2^(n+1)) from ⟨2^n, by ring⟩).add_odd odd_one
    have h2not : 2 ∉ (2^a+1).primeFactors := by
      intro hmem
      exact hodd.not_even (Nat.dvd_of_mem_primeFactors hmem)
    have hge5 : ∀ p ∈ (2^a+1).primeFactors.filter (3 < ·), 5 ≤ p := by
      intro p hp
      simp only [Finset.mem_filter, Nat.mem_primeFactors] at hp
      obtain ⟨hpprime, -, h3⟩ := hp
      have hpne2 : p ≠ 2 := by
        intro h
        rw [h] at h3
        omega
      have := hpprime.two_le
      rcases Nat.lt_or_ge p 3 with h | h
      · interval_cases p <;> simp_all [Nat.Prime]
      · omega
    exact absurd hroots (by omega)
