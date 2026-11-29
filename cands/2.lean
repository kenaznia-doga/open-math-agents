import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H2_R1

-- Step Erdos1052.erdos_1052.R2.H1.R1.H2.R1.H2.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R2.H1.R1.H2.R1.H2.R1
-- Credit: @dogaozden
-- We prove H2 with the explicit choice M = 1, L = 0.  Indeed for every p in A the
-- quantity w p divides p + 1 (w p is the product of the primes of R raised to the
-- exponent with which they occur in p + 1, so w p | p + 1).  Hence 1 * w p ≤ p + 1
-- and the filtered set is empty.

namespace OMA.P_Erdos1052_H2_trivial

theorem w_dvd (n : ℕ) :
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    ∀ p : ℕ, (∏ q ∈ R, q ^ (p + 1).factorization q) ∣ p + 1 := by
  intro R p
  rw [← Nat.factorization_le_iff_dvd]
  · intro q
    by_cases hq : q ∈ R
    · rw [Nat.factorization_prod]
      · rw [Finsupp.finset_sum_apply]
        have h1 : ∀ x ∈ R, (x ^ (p + 1).factorization x).factorization q =
            if x = q then (p + 1).factorization x else 0 := by
          intro x hx
          have hxp : x.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hx).1
          rw [hxp.factorization_pow, Finsupp.single_apply]
        rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq']
        simp [hq]
      · intro x hx
        have hxp : x.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hx).1
        exact pow_ne_zero _ hxp.ne_zero
    · rw [Nat.factorization_prod]
      · rw [Finsupp.finset_sum_apply]
        have h1 : ∀ x ∈ R, (x ^ (p + 1).factorization x).factorization q =
            if x = q then (p + 1).factorization x else 0 := by
          intro x hx
          have hxp : x.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hx).1
          rw [hxp.factorization_pow, Finsupp.single_apply]
        rw [Finset.sum_congr rfl h1]
        have h2 : ∀ x ∈ R, (if x = q then (p + 1).factorization x else 0) = 0 := by
          intro x hx
          rw [if_neg]
          intro h
          exact hq (h ▸ hx)
        rw [Finset.sum_eq_zero h2]
        exact Nat.zero_le _
      · intro x hx
        have hxp : x.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hx).1
        exact pow_ne_zero _ hxp.ne_zero
  · -- product is nonzero
    apply Finset.prod_ne_zero_iff.mpr
    intro x hx
    have hxp : x.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hx).1
    exact pow_ne_zero _ hxp.ne_zero
  · exact Nat.succ_ne_zero p

theorem step : ∃ M L : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let T := S.filter (fun p => ∃ r ∈ S, r ∣ p + 1)
    let A := T.filter (fun p => ∃ q ∈ R, q ∣ p + 1)
    let w := fun p : ℕ => ∏ q ∈ R, q ^ (p + 1).factorization q
    4 ≤ S.card → R.Nonempty → 4 ≤ n.factorization 2 →
      (A.filter (fun p => M * w p < p + 1)).card ≤ L := by
  refine ⟨1, 0, ?_⟩
  intro n hn S R T A w hS hR h2
  have hdvd : ∀ p : ℕ, w p ∣ p + 1 := fun p => w_dvd n p
  have hempty : A.filter (fun p => 1 * w p < p + 1) = ∅ := by
    apply Finset.filter_eq_empty_iff.mpr
    intro p hp
    have h1 := Nat.le_of_dvd (Nat.succ_pos p) (hdvd p)
    omega
  rw [hempty, Finset.card_empty]

end OMA.P_Erdos1052_H2_trivial

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H2_R1.H2 :=
  OMA.P_Erdos1052_H2_trivial.step
