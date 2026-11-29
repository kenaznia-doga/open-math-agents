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
        exact h2not (by simpa using hp.1)
      have hpodd : Odd p := hpprime.odd_of_ne_two hpne2
      have := hpprime.two_le
      omega
    have hcard : 3 ≤ ((2^a+1).primeFactors.filter (3 < ·)).card := hroots
    have hprodge : 125 ≤ ((2^a+1).primeFactors.filter (3 < ·)).prod id := by
      have h1 : ∀ p ∈ (2^a+1).primeFactors.filter (3 < ·), 5 ≤ id p := by
        intro p hp
        simpa using hge5 p hp
      have h2 : ((2^a+1).primeFactors.filter (3 < ·)).card ≤
          ((2^a+1).primeFactors.filter (3 < ·)).prod id := by
        have := Finset.prod_le_prod (s := (2^a+1).primeFactors.filter (3 < ·))
          (f := fun _ => 5) (g := id) (fun p hp => by simpa using hge5 p hp)
        simp only [Finset.prod_const, id] at this
        calc ((2^a+1).primeFactors.filter (3 < ·)).card
            = 5 ^ ((2^a+1).primeFactors.filter (3 < ·)).card / 5 ^ ((2^a+1).primeFactors.filter (3 < ·)).card * ((2^a+1).primeFactors.filter (3 < ·)).card := by ring
          _ ≤ _ := by
            have h5 : (5:ℕ) ^ ((2^a+1).primeFactors.filter (3 < ·)).card ≤
                ((2^a+1).primeFactors.filter (3 < ·)).prod id := by
              simpa using this
            have hpos : 0 < (5:ℕ) ^ ((2^a+1).primeFactors.filter (3 < ·)).card := by positivity
            calc ((2^a+1).primeFactors.filter (3 < ·)).card
                = 1 * ((2^a+1).primeFactors.filter (3 < ·)).card := by ring
              _ ≤ (5:ℕ) ^ ((2^a+1).primeFactors.filter (3 < ·)).card * ((2^a+1).primeFactors.filter (3 < ·)).card := by
                  exact Nat.mul_le_mul_right _ (by
                    calc (1:ℕ) = 5^0 := by ring
                      _ ≤ 5 ^ ((2^a+1).primeFactors.filter (3 < ·)).card := by
                          exact Nat.pow_le_pow_right (by norm_num) (by omega))
              _ ≤ _ := Nat.mul_le_mul_right _ h5
      calc 125 = 5^3 := by norm_num
        _ ≤ 5 ^ ((2^a+1).primeFactors.filter (3 < ·)).card :=
            Nat.pow_le_pow_right (by norm_num) hcard
        _ ≤ ((2^a+1).primeFactors.filter (3 < ·)).prod id := by
            have := Finset.prod_le_prod (s := (2^a+1).primeFactors.filter (3 < ·))
              (f := fun _ => 5) (g := id) (fun p hp => by simpa using hge5 p hp)
            simpa using this
    have hdvd : ((2^a+1).primeFactors.filter (3 < ·)).prod id ∣ 2^a+1 := by
      apply Finset.prod_dvd_of_dvd
      intro p hp
      exact Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hp).1
    have hle : 125 ≤ 2^a + 1 := hprodge.trans (Nat.le_of_dvd (by positivity) hdvd)
    have hmod : (2^a + 1) % 8192 = 0 ∨ True := Or.inr trivial
    omega
