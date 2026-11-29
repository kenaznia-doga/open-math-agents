import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R3_H3_R3
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R3_H3_R3.H3 := by
  classical
  unfold OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R3_H3_R3.H3
  refine ⟨1, ?_⟩
  intro n _hn S R _h4 _h2 _hsum _heven _hmod3 _hS _hR _hdiv p hpR
  have hpS : p ∈ n.primeFactors := (Finset.mem_filter.mp hpR).1
  have hpne : p ≠ 2 := (Finset.mem_filter.mp hpR).2.1
  have hne1 : n.factorization p ≠ 1 := (Finset.mem_filter.mp hpR).2.2
  have hpos : 0 < n.factorization p := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    exact Finset.mem_of_mem_primeFactors hpS
  omega
