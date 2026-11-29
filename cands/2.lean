import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R3.H2 := by
  refine ⟨0, ?_⟩
  intro a hroots hdisj hbal
  by_cases ha : a = 0
  · omega
  · exfalso
    have hapos : 0 < a := Nat.pos_of_ne_zero ha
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
        rintro rfl
        exact h2not hp.1
      have hpodd : Odd p := hpprime.odd_of_ne_two hpne2
      have : 2 ≤ p := hpprime.two_le
      omega
    have hcard : 3 ≤ ((2^a+1).primeFactors.filter (3 < ·)).card := hroots
    have hprodge : 125 ≤ ((2^a+1).primeFactors.filter (3 < ·)).prod id := by
      have hcardle : ((2^a+1).primeFactors.filter (3 < ·)).card ≤
          ((2^a+1).primeFactors.filter (3 < ·)).prod id := by
        have := Finset.card_le_prod_id_of_forall_le_one
          (s := (2^a+1).primeFactors.filter (3 < ·))
          (fun p hp => by have := hge5 p hp; omega)
        simpa using this
      omega
    have hdvd : ((2^a+1).primeFactors.filter (3 < ·)).prod id ∣ 2^a + 1 := by
      apply Finset.prod_dvd_of_dvd
      intro p hp
      exact Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_filter p hp).1
    have hle := Nat.le_of_dvd (by positivity) hdvd
    omega
