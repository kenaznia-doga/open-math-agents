import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R2
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H1.R2.H1.R2.H3: hypothesis H3 of reduction Erdos1052.erdos_1052.R2.H1.R2.H1.R2
-- The bound is trivial: from the last hypothesis each p ∈ S is bounded, and the balance
-- equation bounds n, hence bounds ∏ p ∈ R p ≤ n.

namespace OMA.P_Erdos1052_H3

open OMA.R_Erdos1052_erdos_1052_R2

/-- Every p ∈ R divides n, so the product over R divides n. -/
theorem prod_R_dvd {n : ℕ} (R : Finset ℕ) (hR : R ⊆ n.primeFactors) :
    ∏ p ∈ R, p ∣ n := by
  have h := Finset.prod_dvd_prod_of_subset R n.primeFactors (fun p => p) hR
  rw [← prod_primeFactors_pow_self]
  · exact h
  · intro h0
    rw [h0, Nat.primeFactors_zero] at hR
    rw [Finset.prod_eq_one]
    intro p hp
    rw [Finset.eq_empty_iff_forall_notMem.mp (Finset.subset_empty.mp hR) p hp]

end OMA.P_Erdos1052_H3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R2.H3 := by
  refine ⟨1, ?_⟩
  intro n hn
  dsimp only
  intro hS4 ha3 hR3 he2 hrad hq2 hSbd
  have hRsub : n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1) ⊆ n.primeFactors :=
    Finset.filter_subset _ _
  have hdvd : ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1), p ∣ n := by
    have h := Finset.prod_dvd_prod_of_subset _ n.primeFactors (fun p => p) hRsub
    have hpos : n ≠ 0 := by
      rintro rfl
      rw [Nat.primeFactors_zero] at hRsub
      simp at hRsub
      exact absurd hRsub (by simp)
    rw [← prod_primeFactors_pow_self hpos]
    refine h.trans ?_
    exact Finset.prod_dvd_prod_of_dvd _ _ fun p hp =>
      pow_dvd_pow p (Nat.Prime.factorization_pos_of_dvd
        (Nat.prime_of_mem_primeFactors hp) hpos (Nat.dvd_of_mem_primeFactors hp))
  have hle : ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1), p ≤ n :=
    Nat.le_of_dvd (by
      rintro rfl
      rw [Nat.primeFactors_zero] at hRsub
      simp at hRsub
      exact absurd hRsub (by simp)) hdvd
  omega
