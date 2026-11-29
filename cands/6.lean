import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R3.H3 := by
  refine ⟨0, ?_⟩
  intro n _ _ h44 _ _ hfac _ _ _
  have h3n : 3 ^ n.factorization 3 ∣ n :=
    Nat.pow_factorization_dvd n 3
  have h3pos : 0 < n.factorization 3 := by omega
  have hdvd : 3 ∣ n := dvd_trans (by exact ⟨3 ^ (n.factorization 3 - 1), by
    rw [← pow_succ]
    congr 1
    omega⟩) h3n
  have h3mem : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, hdvd, by omega⟩
  have h3div : 3 ∣ 1 + 3 ^ n.factorization 3 := by
    obtain ⟨k, hk⟩ : ∃ k, n.factorization 3 = k + 1 := ⟨n.factorization 3 - 1, by omega⟩
    rw [hk, pow_succ]
    omega
  have h2eq : (1 + 3 ^ n.factorization 3).factorization 2 = 0 := by
    have hp2 : Nat.Prime 2 := by norm_num
    have hodd : ¬ 2 ∣ 1 + 3 ^ n.factorization 3 := by
      have h3odd : 3 ^ n.factorization 3 % 2 = 1 := by
        rw [Nat.pow_mod]
        norm_num
      omega
    exact Nat.factorization_eq_zero_of_not_dvd hodd
  have hpad0 : padicValNat 2 n = 0 := by
    rw [← Nat.factorization_def n (by norm_num), ← h2eq]
    omega
  omega
