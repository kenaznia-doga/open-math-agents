import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1_H2_R1
import Mathlib

open Finset

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1_H2_R1.H1 := by
  refine ⟨1, fun L => ⟨L + 18, by omega, ?_⟩⟩
  have hcard : ((range (L + 18)).filter fun n => 18 ≤ n ∧ ∀ i < 18,
      ∀ p ∈ (n - i).primeFactors, 34 < p → 2 * (n - i) < p ^ 3 →
        p ≤ 2 * (((n - i) / p) % p)).card ≤ L + 18 := by
    apply le_trans (card_le_card (filter_subset _ _))
    simp
  have : L + 18 < 1 * (L + 18) := by omega
  omega
