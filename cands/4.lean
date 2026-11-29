import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H3_R2

-- Step Erdos1052.erdos_1052.R1.H2.R2.H3.R2.H4: hypothesis H4 of reduction Erdos1052.erdos_1052.R1.H2.R2.H3.R2
-- Credit: @dogaozden
-- H4 := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →     1 ≤ padicValNat 2 n → 4 ∣ padicValNat 2 n →     ¬ 3 ∣ 2 ^ padicValNat 2 n + 1 → ¬ 5 ∣ 2 ^ padicValNat 2 n + 1 →     (∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 → q % 8 = 1) →     let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)     let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)     padicValNat 2 n + 1 =       ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →     (∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 →       q ∈ n.primeFactors.erase 2 ∧ 17 ≤ q ∧ (1 + q ^ n.factorization q).factorization 2 = 1) →     (S.filter (fun p => p % 4 = 3)).card + S.card + R.card ≤ padicValNat 2 n + 1 →     1 ≤ R.card →     padicValNat 2 n ≤ A

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H3_R2.H4 := by
  unfold OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H3_R2.H4
  refine ⟨0, ?_⟩
  intro n _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  exact Nat.zero_le _
