import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H1.R2.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R2.H1.R2

namespace ProofR2H1R2H2

open OMA.R_Erdos1052_erdos_1052_R2

theorem h2 : OMA.R_Erdos1052_erdos_1052_R2_H1_R2.H2 := by
  dsimp only
  refine ⟨0, ?_⟩
  intro n hn
  dsimp only
  intro hS4 p hp
  obtain ⟨hppf, hp2, hpne1⟩ := Finset.mem_filter.mp hp
  have hpprime : p.Prime := Nat.prime_of_mem_primeFactors hppf
  have hpdvd : p ^ n.factorization p ∣ n :=
    hpprime.pow_factorization_dvd n
  have hle : p ^ n.factorization p ≤ n := Nat.le_of_dvd (by positivity) hpdvd
  have hp2le : 2 ≤ p := hpprime.two_le
  have he1 : 1 ≤ n.factorization p := by
    have := hpprime.factorization_pos_of_dvd (by positivity) (Nat.dvd_of_mem_primeFactors hppf)
    omega
  have h2e : 2 ^ n.factorization p ≤ n :=
    (Nat.pow_le_pow_left hp2le _).trans hle
  have hkey : n.factorization p < 2 ^ n.factorization p := Nat.lt_two_pow_self
  omega

end ProofR2H1R2H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2.H2 :=
  ProofR2H1R2H2.h2
