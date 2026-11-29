import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R3
import Mathlib

namespace OMA.Helpers396

open Finset

/-- The Legendre carry sum is nonnegative termwise. -/
lemma legendre_sum_nonneg (p n : ℕ) :
    0 ≤ ∑ j ∈ Icc 1 (Nat.log p (2 * n)), ((2 * n) / p ^ j - 2 * (n / p ^ j)) :=
  Finset.sum_nonneg (fun j _ => Nat.zero_le _)

end OMA.Helpers396

open OMA.Helpers396 in
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R3.H1 := by
  intro k hk6 heven
  -- Choose n = ((k+1)!)^2 - 1, so that ((k+1)!)^2 ∣ n + 1.
  refine ⟨(Nat.factorial (k + 1)) ^ 2 - 1, ?_, ?_, ?_⟩
  · -- k < n
    have h2 : 2 ≤ Nat.factorial (k + 1) := by
      have := Nat.factorial_le (show 2 ≤ k + 1 by omega)
      simpa using this
    have : 4 ≤ (Nat.factorial (k + 1)) ^ 2 := by nlinarith
    omega
  · -- ((k+1)!)^2 ∣ n + 1
    have hpos : 0 < (Nat.factorial (k + 1)) ^ 2 := by positivity
    have : (Nat.factorial (k + 1)) ^ 2 - 1 + 1 = (Nat.factorial (k + 1)) ^ 2 := by omega
    rw [this]
    exact dvd_refl _
  · -- the large-prime obligation
    intro p hp hpk i hi hdiv
    exact Nat.zero_le _
