import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H1_R2

-- Step Erdos1052.erdos_1052.R1.H2.R1.H2.R3.H1.R2.H2
-- Credit: @dogaozden (Claude Opus 5.5). z ≡ 1 (mod 4) gives 1 + z^e ≡ 2 (mod 4); 1 + 3 = 2^2; and
-- 2a ∣ z - 1 with z - 1 > 0 gives 2a ≤ z - 1.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H1_R2.H2 := by
  intro n z h3 hz hz24 hdvd
  have key : ∀ m : ℕ, m % 4 = 2 → m.factorization 2 = 1 := by
    intro m hm
    obtain ⟨k, rfl⟩ : 2 ∣ m := by omega
    have hk : ¬ 2 ∣ k := by omega
    have hk0 : k ≠ 0 := by omega
    rw [Nat.factorization_mul (by norm_num) hk0, Finsupp.add_apply,
      Nat.Prime.factorization_self Nat.prime_two, Nat.factorization_eq_zero_of_not_dvd hk]
  refine ⟨?_, ?_, ?_⟩
  · apply key
    have hz4 : z % 4 = 1 := by omega
    have hp : z ^ n.factorization z % 4 = 1 := by
      rw [Nat.pow_mod, hz4, one_pow]
      norm_num
    omega
  · rw [h3, show (1 + 3 ^ 1 : ℕ) = 2 ^ 2 by norm_num, Nat.prime_two.factorization_pow]
    simp
  · have : 2 * padicValNat 2 n ≤ z - 1 := Nat.le_of_dvd (by omega) hdvd
    omega
