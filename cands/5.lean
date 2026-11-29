import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R2_H3_R1

-- Step Erdos396.erdos_396.R1.H2.R1.H2.R3.H2.R2.H3.R1.H1

open Finset

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R2_H3_R1.H1 := by
  refine ⟨1, by omega, fun L => ⟨L, le_rfl, ?_⟩⟩
  have hsub : (range L).filter (fun n => 18 ≤ n ∧ ∀ p : ℕ, p.Prime → p ∣ n.descFactorial 18 → p ^ 2 ≤ n) ⊆
      range L := filter_subset _ _ _
  have h := card_le_card hsub
  rw [card_range] at h
  omega
