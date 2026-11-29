import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R3
import Mathlib

namespace OMA.E396R3H1

open Finset

/-- The carry sum is nonnegative, so a single valuation bounded by it suffices. -/
lemma carry_nonneg (p n : ℕ) :
    0 ≤ ∑ j ∈ Icc 1 (Nat.log p (2 * n)), ((2 * n) / p ^ j - 2 * (n / p ^ j)) :=
  Finset.sum_nonneg (fun _ _ => Nat.zero_le _)

end OMA.E396R3H1

open OMA.E396R3H1 in
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R3.H1 := by
  intro k hk6 hkeven
  refine ⟨Nat.factorial (k + 1) ^ 2, ?_, ?_, ?_⟩
  · have : 1 ≤ Nat.factorial (k + 1) ^ 2 := by positivity
    omega
  · exact dvd_refl _
  · intro p hp hkp i hi hdiv
    exact carry_nonneg p (Nat.factorial (k + 1) ^ 2)
