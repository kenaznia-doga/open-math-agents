import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H2_R1.H2 := by
  refine ⟨1, 0, ?_⟩
  intro n hn
  dsimp only
  intro hS hR h2
  have hempty : (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).filter
      (fun p => ∃ r ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), r ∣ p + 1) |>.filter
      (fun p => ∃ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1),
        q ∣ p + 1) |>.filter
      (fun p => 1 * (∏ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1),
        q ^ (p + 1).factorization q) < p + 1) = ∅ := by
    apply Finset.eq_empty_iff_forall_not_mem.mpr
    intro p hp
    simp only [Finset.mem_filter] at hp
    obtain ⟨⟨⟨hpT, q, hqR, hqp⟩, _⟩, hlt⟩ := hp
    -- q divides p+1 and q ∈ R, so w p contains q^... with exponent >= 1, so w p >= q
    have hqprime : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hqR).1
    have hq2 : q ≠ 2 := (Finset.mem_filter.mp hqR).2.1
    have hfac : 1 ≤ (p + 1).factorization q := by
      rw [Nat.Prime.factorization_def _ hqprime] at *
      exact (Nat.Prime.dvd_iff_one_le_factorization hqprime (Nat.succ_ne_zero p)).mp hqp
    have hdvd : q ∣ ∏ q' ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1),
        q' ^ (p + 1).factorization q' := by
      apply Finset.dvd_prod_of_mem
      rw [hqprime.dvd_pow_iff_dvd]
      omega
    have hle : q ≤ ∏ q' ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1),
        q' ^ (p + 1).factorization q' := Nat.le_of_dvd (by
          apply Finset.prod_pos
          intro r hr
          exact pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1).pos _) hdvd
    have hqle : q ≤ p + 1 := Nat.le_of_dvd (Nat.succ_pos p) hqp
    omega
  rw [hempty]
  simp
