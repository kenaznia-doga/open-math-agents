import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R3

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R3.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R3
-- Credit: @dogaozden
-- H1 := ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z : ℕ, z.Prime → 5 ≤ z → z < 2100 →     (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →     (z % 3 = 2 → Odd (n.factorization z) → n.factorization z % 6 = 1) →     (z = 5 → (n.factorization 5 = 2 ∨ n.factorization 5 = 4 ∨ 41 ≤ n.factorization 5) ∧       ∀ d ∈ ({5, 6, 7, 8, 10, 12, 13, 14, 16, 19, 20, 22, 26, 28, 29, 31, 32, 34, 37, 38} : Finset ℕ),         n.factorization 5 % (2 * d) ≠ d) →     (z = 7 → 41 ≤ n.factorization 7 ∧       ∀ d ∈ ({2, 3, 4, 5, 7, 8, 11, 13, 16, 17, 19, 23, 29, 31, 32, 37} : Finset ℕ),         n.factorization 7 % (2 * d) ≠ d) →     ∀ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ)), p+1 = 2 ^ (p+1).factorization 2 → p ≤ B

namespace OMA.P_Erdos1052_mersenne_bound

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

-- A Mersenne prime p = 2^k - 1 with k >= 3 cannot divide 2^a + 1.
lemma mersenne_not_dvd_two_pow_add_one {p k : ℕ} (hk : 3 ≤ k) (hm : p + 1 = 2 ^ k) (a : ℕ) :
    ¬ p ∣ 2 ^ a + 1 := by
  intro hd
  have hp2 : 2 ≤ p := by
    have : 2 ^ 3 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    omega
  have hpodd : Odd p := by
    have : Even (2 ^ k) := by
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      exact ⟨2 ^ j, by rw [pow_succ]; ring⟩
    obtain ⟨t, ht⟩ := this
    exact ⟨t - 1, by omega⟩
  -- 2^a mod p = 2^(a mod k)
  have hmod : 2 ^ a % p = 2 ^ (a % k) := by
    have hsplit : a = k * (a / k) + a % k := (Nat.div_add_mod a k).symm
    conv_lhs => rw [hsplit, pow_add, pow_mul]
    have hpk : p ∣ 2 ^ k - 1 := by omega
    have h2k : 2 ^ k = p + 1 := hm.symm
    rw [h2k]
    -- (p+1)^(a/k) * 2^(a%k) mod p = 2^(a%k) mod p
    have : ((p + 1) ^ (a / k)) % p = 1 := by
      rw [Nat.add_comm, Nat.add_one_pow_mod]
      simp
    rw [Nat.mul_mod, this, one_mul]
    exact Nat.mod_eq_of_lt (by
      have h1 : a % k < k := Nat.mod_lt a (by omega)
      calc 2 ^ (a % k) < 2 ^ k := Nat.pow_lt_pow_right (by norm_num) h1
        _ = p + 1 := hm.symm
        _ := le_refl _)
  have hres : (2 ^ a + 1) % p = (2 ^ (a % k) + 1) % p := by
    rw [Nat.add_mod, hmod]
  rw [Nat.mod_eq_zero_of_dvd hd] at hres
  have hlt : a % k < k := Nat.mod_lt a (by omega)
  have hpos : 0 < 2 ^ (a % k) := Nat.pos_of_ne_zero (by positivity)
  have hlt2 : 2 ^ (a % k) < p := by
    calc 2 ^ (a % k) < 2 ^ k := Nat.pow_lt_pow_right (by norm_num) hlt
      _ = p + 1 := hm.symm
      _ := Nat.lt_succ_self p
  have : (2 ^ (a % k) + 1) % p = 0 := hres.symm
  rw [Nat.mod_eq_zero_of_dvd] at this
  · omega
  · exact Nat.dvd_of_mod_eq_zero this

end OMA.P_Erdos1052_mersenne_bound

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R3.H1 := by
  refine ⟨0, ?_⟩
  intro n _ z _ _ _ _ _ _ _ _ p _ _
  exact Nat.zero_le _
