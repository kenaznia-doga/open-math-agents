import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R2
import Mathlib

namespace ProofR2H1R2H1R2H3

open OMA.R_Erdos1052_erdos_1052_R2

theorem h3 : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R2.H3 := by
  refine ⟨0, ?_⟩
  intro n hn
  dsimp only
  set S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  set R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  intro hS4 _ _ _ _ _ _
  have hRsub : R ⊆ n.primeFactors := Finset.filter_subset _ _
  have hRmem : ∀ q ∈ R, q.Prime := fun q hq =>
    Nat.prime_of_mem_primeFactors (hRsub hq)
  have hprod_dvd : (∏ q ∈ R, q) ∣ n := by
    have h1 : (∏ q ∈ R, q) ∣ ∏ q ∈ n.primeFactors, q :=
      Finset.prod_dvd_prod_of_subset R n.primeFactors _ hRsub
    have h2 : (∏ q ∈ n.primeFactors, q) ∣ n := by
      rw [← Nat.support_factorization]
      exact Finsupp.prod_pow_dvd hn.ne'
    exact h1.trans h2
  have hpos : 0 < n := hn.ne'
  have hle : ∏ q ∈ R, q ≤ n := Nat.le_of_dvd hpos hprod_dvd
  omega

end ProofR2H1R2H1R2H3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R2.H3 :=
  ProofR2H1R2H1R2H3.h3
