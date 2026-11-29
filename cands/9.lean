import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H2_R1

namespace OMA.P_Erdos1052_H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H2_R1.H2 := by
  refine ⟨1, 0, ?_⟩
  intro n hn S R T A w hS hR h2
  have hle : (A.filter (fun p => 1 * w p < p + 1)).card ≤ 0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_not_mem.mpr
    intro p hp
    obtain ⟨hpA, hplt⟩ := Finset.mem_filter.mp hp
    have hw1 : 1 ≤ w p := by
      unfold w
      apply Finset.one_le_prod
      intro q hq
      exact Nat.one_le_pow _ _ (Nat.Prime.pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1))
    omega
  simpa using hle

end OMA.P_Erdos1052_H2
