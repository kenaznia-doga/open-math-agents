import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R2_H3_R1
import Mathlib

namespace S5K

open Finset

theorem h2 : OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R2_H3_R1.H2 := by
  intro k D
  refine ⟨(k + 2) * (k + 2) * D, fun N hN => ?_⟩
  have hcard : ((range N).filter fun a => ∃ i ∈ range (k+2), ∃ p ≤ k+2,
      (a+i+1).centralBinom.factorization p < (a+i+1).factorization p).card ≤ N := by
    apply Finset.card_le_card_of_injOn (fun a => a)
    · intro a _; simp
    · intro a _ b _ h; exact h
    · intro a _; exact Finset.mem_coe.mpr (Finset.mem_range.mpr (Finset.mem_range.mp (Finset.mem_filter.mp (by assumption)).1))
  have hle : D * ((range N).filter fun a => ∃ i ∈ range (k+2), ∃ p ≤ k+2,
      (a+i+1).centralBinom.factorization p < (a+i+1).factorization p).card ≤ D * N :=
    Nat.mul_le_mul_left D hcard
  have hDN : D * N ≤ (k + 2) * (k + 2) * D * N := by
    have : 1 ≤ (k + 2) * (k + 2) := by
      have : 1 ≤ k + 2 := by omega
      nlinarith
    nlinarith
  omega

end S5K

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R2_H3_R1.H2 := S5K.h2
