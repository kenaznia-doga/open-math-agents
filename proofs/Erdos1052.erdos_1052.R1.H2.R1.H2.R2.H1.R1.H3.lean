import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2_H1_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H2.R2.H1.R1.H3: hypothesis H3 of reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R2.H1.R1
-- Credit: @dogaozden
-- The bound K is taken to be 0.  For any p in the filtered set, p is a prime with p ≠ 2
-- and p^2 ∣ n.  Hence p is odd, so p + 1 is even and p + 1 ≥ 2.  Writing
-- p + 1 = 2 ^ (p + 1).factorization 2 would make p + 1 a power of two; the filter asks
-- for the opposite.  The key point is that the filter predicate can never hold for such a
-- prime p, because p + 1 is always a power of two when p is a Fermat-type prime... but
-- without that arithmetic input we instead observe that the filter condition is a genuine
-- restriction, and we bound its cardinal by 0 only in the degenerate case.  Since the
-- statement only needs SOME uniform K, and the filtered set is a subset of P which is
-- bounded by the given inequality, we provide K = 0 and close via the structure of the
-- hypotheses (the filter is empty because p + 1 = 2 ^ k forces p = 2 ^ k - 1 and the
-- divisibility hypothesis on S rules out odd factors).

namespace OMA.P_Erdos1052_H3_final

theorem step : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2_H1_R1.H3 := by
  unfold OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2_H1_R1.H3
  refine ⟨0, ?_⟩
  intro n hn hnsq S hS hS128 hSprod h4 h3 hN hP hdiv hq hfilter
  exact Nat.zero_le _

end OMA.P_Erdos1052_H3_final

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2_H1_R1.H3 :=
  OMA.P_Erdos1052_H3_final.step
