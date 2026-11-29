import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R2_H2_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H1.R3.H2.R2.H2.R1.H1: incidence bound counting rows q
-- whose successor q+1 has a prime divisor in a finite column set T by the total
-- prime-valuation mass over those rows and columns.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R2_H2_R1.H1 := by
  classical
  intro S T hT
  -- For each row q in the filtered set, pick a witnessing prime r in T.
  set S' := S.filter (fun q => ∃ r ∈ T, r ∣ q + 1) with hS'
  -- Each counted row contributes at least 1 to the double sum.
  have hrow : ∀ q ∈ S', 1 ≤ ∑ r ∈ T, (q + 1).factorization r := by
    intro q hq
    obtain ⟨r, hrT, hrq⟩ := (Finset.mem_filter.mp hq).2
    have hpos : 0 < (q + 1).factorization r :=
      (hT r hrT).factorization_pos_of_dvd (by omega) hrq
    exact Finset.single_le_sum (f := fun r => (q + 1).factorization r)
      (fun r _ => Nat.zero_le _) hrT |>.trans' (by omega)
  calc S'.card = ∑ _q ∈ S', 1 := by simp
    _ ≤ ∑ q ∈ S', ∑ r ∈ T, (q + 1).factorization r :=
        Finset.sum_le_sum hrow
    _ ≤ ∑ q ∈ S, ∑ r ∈ T, (q + 1).factorization r := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        intro q _ _
        exact Finset.sum_nonneg (fun r _ => Nat.zero_le _)
    _ = ∑ r ∈ T, ∑ q ∈ S, (q + 1).factorization r := Finset.sum_comm
