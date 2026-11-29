import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R3_H3_R3
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R3_H3_R3.H3 := by
  refine ⟨0, ?_⟩
  intro n hn S R hS h2 hsum heven hmod3 hc1 hc2 hdiv p hpR
  have hpR' := hpR
  simp only [S, R] at hpR
  obtain ⟨-, hp2, hpne⟩ := Finset.mem_filter.mp hpR
  have hpP : p ∈ n.primeFactors := (Finset.mem_filter.mp hpR).1
  have hmem := Nat.prime_of_mem_primeFactors hpP
  -- factorization is either zero (excluded since p in primeFactors) or positive
  have hpos : 0 < n.factorization p := by
    by_contra h
    push_neg at h
    have hz : n.factorization p = 0 := by omega
    have : p ∈ n.factorization.support := by
      rw [Nat.support_factorization]
      exact hpP
    rw [Finsupp.mem_support_iff] at this
    exact this hz
  omega
