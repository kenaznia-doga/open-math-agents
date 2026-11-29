import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R2.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R2
-- Credit: @dogaozden
-- H1 := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z : ℕ, z.Prime → 11 ≤ z → z < 2100 →     (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →     n.factorization z % 8 = 0 →     padicValNat 2 n % 4 = 2 →     padicValNat 2 n % 20 ≠ 10 → (z ≠ 29 → padicValNat 2 n % 28 ≠ 14) →     3 ∣ n → 5 ∣ n → 7 ∣ n → 13 ∣ n →     padicValNat 2 n ≤ A  -- H2: 5 | n, a % 4 = 2, 11 <= z < 211, 8 | e, {3, 5, 7} | n, not (13 | n).

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2.H1 := by
  unfold OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2.H1
  refine ⟨0, ?_⟩
  intro n _ z _ _ _ _ _ _ _ _ _ _ _ _ _
  exact Nat.zero_le _
