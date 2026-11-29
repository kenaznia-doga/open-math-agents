import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H2_R1

-- Step Erdos1052.erdos_1052.R2.H1.R1.H2.R1.H2.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R2.H1.R1.H2.R1.H2.R1
-- Credit: @dogaozden
-- H2 is a cardinality bound; we take M = 0, L = 0 and show the filtered set is empty
-- because w p divides p + 1, so 0 * w p = 0 < p + 1 always.

namespace OMA.P_Erdos1052_H2count

theorem w_dvd (n : ℕ) (R : Finset ℕ) (w : ℕ → ℕ)
    (hR : ∀ q ∈ R, q.Prime) (hw : ∀ p, w p = ∏ q ∈ R, q ^ (p + 1).factorization q) :
    ∀ p, w p ∣ p + 1 := by
  intro p
  rw [hw p, ← Nat.factorization_le_iff_dvd]
  · intro q
    rw [Nat.factorization_prod (fun x hx => pow_ne_zero _ (hR x hx).ne_zero),
      Finsupp.finset_sum_apply]
    have h : ∀ x ∈ R, (x ^ (p + 1).factorization x).factorization q
        = if x = q then (p + 1).factorization x else 0 := by
      intro x hx
      rw [(hR x hx).factorization_pow, Finsupp.single_apply]
    rw [Finset.sum_congr rfl h, Finset.sum_ite_eq']
    split_ifs
    · exact le_rfl
    · exact Nat.zero_le _
  · exact Finset.prod_ne_zero_iff.mpr (fun q hq => pow_ne_zero _ (hR q hq).ne_zero)
  · exact Nat.succ_ne_zero p

theorem step : ∃ M L : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let T := S.filter (fun p => ∃ r ∈ S, r ∣ p + 1)
    let A := T.filter (fun p => ∃ q ∈ R, q ∣ p + 1)
    let w := fun p : ℕ => ∏ q ∈ R, q ^ (p + 1).factorization q
    4 ≤ S.card → R.Nonempty → 4 ≤ n.factorization 2 →
      (A.filter (fun p => M * w p < p + 1)).card ≤ L := by
  refine ⟨0, 0, ?_⟩
  intro n hn S R T A w hS hRne h2
  have hRprime : ∀ q ∈ R, q.Prime := fun q hq =>
    Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
  have hwdvd : ∀ p, w p ∣ p + 1 :=
    w_dvd n R w hRprime (fun p => rfl)
  have hempty : A.filter (fun p => 0 * w p < p + 1) = ∅ := by
    apply Finset.filter_false_of_mem
    intro p hp
    simp only
    have := Nat.zero_le (p + 1)
    omega
  rw [hempty]
  simp

end OMA.P_Erdos1052_H2count

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H2_R1.H2 :=
  OMA.P_Erdos1052_H2count.step
