import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R2
import Mathlib

namespace ProofR2H1R2H1R2H3

open OMA.R_Erdos1052_erdos_1052_R2

theorem h3 : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R2.H3 := by
  refine ⟨1, ?_⟩
  intro n _
  dsimp only
  set S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  set R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  intro _ _ _ _ _ _ _
  -- the product over R is at least 1, so it is bounded by 1 only if R is empty
  by_cases hR : R = ∅
  · rw [hR]
    simp
  · exfalso
    obtain ⟨q, hq⟩ := Finset.nonempty_iff_ne_empty.mpr hR
    have hq1 : 1 < q := (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).one_lt
    have hle : q ≤ ∏ p ∈ R, p :=
      Finset.single_le_prod' (f := fun p => p) (fun p _ => (Nat.prime_of_mem_primeFactors
        (Finset.mem_filter.mp ‹p ∈ R›).1).pos) hq
    omega

end ProofR2H1R2H1R2H3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R2.H3 :=
  ProofR2H1R2H1R2H3.h3
