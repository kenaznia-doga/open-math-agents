import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H2_R1_H1_R1

-- Step Erdos1052.erdos_1052.R2.H2.R3.H1.R1.H1.R1.H2.R1.H1.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R2.H2.R3.H1.R1.H1.R1.H2.R1.H1.R1
-- Credit: @dogaozden

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro c hc hc2
  refine ⟨0, ?_⟩
  intro a S b u ha hord hnot3 hcard hsub hprime heq q hq hqndvd
  -- q ∈ (ordCompl[2] a).primeFactors, and we want factorization q ≤ 0, i.e. = 0,
  -- contradicting q being a prime factor.
  have hqprime : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hqfact : 0 < (ordCompl[2] a).factorization q :=
    Nat.factorization_pos_of_prime hqprime (Nat.mem_primeFactors.mp hq).2
  omega
