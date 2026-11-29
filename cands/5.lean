import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1_H2_R1
import Mathlib

open Finset

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1_H2_R1.H1 := by
  refine ⟨1, fun L => ⟨L, le_refl L, ?_⟩⟩
  have hsub : (range L).filter (fun n => 18 ≤ n ∧ ∀ i < 18,
      ∀ p ∈ (n - i).primeFactors, 34 < p → 2 * (n - i) < p ^ 3 →
        p ≤ 2 * (((n - i) / p) % p)) ⊆ range L :=
    filter_subset _ _
  have h := card_le_card hsub
  rw [card_range]
  omega
