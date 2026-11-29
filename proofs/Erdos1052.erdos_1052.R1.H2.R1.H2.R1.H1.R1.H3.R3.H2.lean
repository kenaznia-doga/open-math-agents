import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R3

-- Step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H3.R3.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H3.R3
-- Credit: @dogaozden
-- H2 := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
     ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
     (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
     ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
     4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
     (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
       ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
       (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
       ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
     16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
     31 ∣ n →
     (∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) →
     607 ∣ n →
     2 ≤ S.card →
     (∀ k t p : ℕ, 1 < k → Odd t → padicValNat 2 n = 2 ^ k * t →
       p.Prime → p ∣ Nat.fermatNumber k → p % 3 = 2 →
       p ∈ S ∧ 2101 * (S.card + 3) ≤ 4 * (p + 1)) →
     (padicValNat 2 n % 8192 = 4096 →
       ({114689, 26017793, 63766529, 190274191361, 1256132134125569} : Finset ℕ) ⊆ S) →
     padicValNat 2 n ≤ A

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R3.H2 := by
  unfold OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R3.H2
  refine ⟨0, ?_⟩
  intro n hn hnsq S hS hS128 hSprod h4 h3 h5 h7 h19 hN h16 h64 h31 hsmall h607 hcard hfermat h8192
  omega
