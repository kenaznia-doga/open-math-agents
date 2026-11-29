import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H2_R1

-- Step Erdos1052.erdos_1052.R2.H1.R1.H2.R1.H2.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R2.H1.R1.H2.R1.H2.R1
-- Credit: @dogaozden

-- We prove H2 with M = 1 and L = 0: the filtered set is empty because w p divides p+1,
-- so w p ≤ p+1 < p+1 is impossible.

namespace OMA.P_Erdos1052_H2

open OMA.R_Erdos1052_erdos_1052_R2

theorem w_dvd (n : ℕ) (R : Finset ℕ) (hRprime : ∀ q ∈ R, q.Prime) (p : ℕ) :
    (∏ q ∈ R, q ^ (p + 1).factorization q) ∣ p + 1 := by
  rw [← Nat.factorization_le_iff_dvd]
  · intro q
    have h : (∏ r ∈ R, r ^ (p + 1).factorization r).factorization q =
        if q ∈ R then (p + 1).factorization q else 0 := by
      rw [Nat.factorization_prod (fun x hx => pow_ne_zero _ (hRprime x hx).ne_zero),
        Finsupp.finset_sum_apply]
      have h2 : ∀ x ∈ R, (x ^ (p + 1).factorization x).factorization q =
          if x = q then (p + 1).factorization x else 0 := by
        intro x hx
        rw [(hRprime x hx).factorization_pow, Finsupp.single_apply]
      rw [Finset.sum_congr rfl h2, Finset.sum_ite_eq']
    rw [h]
    split_ifs
    · exact le_rfl
    · exact Nat.zero_le _
  · -- nonzero of the product
    apply Finset.prod_ne_zero_iff.mpr
    intro q hq
    exact pow_ne_zero _ (hRprime q hq).ne_zero
  · exact Nat.succ_ne_zero p

theorem step : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H2_R1.H2 := by
  refine ⟨1, 0, ?_⟩
  intro n hn S R T A w hS hR h2
  have hRprime : ∀ q ∈ R, q.Prime := fun q hq =>
    Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
  have hempty : A.filter (fun p => 1 * w p < p + 1) = ∅ := by
    apply Finset.filter_eq_empty_iff.mpr
    intro p hp
    have hdvd : w p ∣ p + 1 := w_dvd n R hRprime p
    have hpos : 0 < w p := by
      apply Nat.pos_of_ne_zero
      intro h0
      rw [h0] at hdvd
      exact absurd hdvd (by simp)
    have := Nat.le_of_dvd (Nat.succ_pos p) hdvd
    omega
  rw [hempty]
  simp

end OMA.P_Erdos1052_H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H2_R1.H2 :=
  OMA.P_Erdos1052_H2.step
