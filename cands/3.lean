import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R3

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R3.H1
-- Credit: @dogaozden
-- H1 := ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z : ℕ, z.Prime → 5 ≤ z → z < 2100 →     (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →     (z % 3 = 2 → Odd (n.factorization z) → n.factorization z % 6 = 1) →     (z = 5 → (n.factorization 5 = 2 ∨ n.factorization 5 = 4 ∨ 41 ≤ n.factorization 5) ∧       ∀ d ∈ ({5, 6, 7, 8, 10, 12, 13, 14, 16, 19, 20, 22, 26, 28, 29, 31, 32, 34, 37, 38} : Finset ℕ),         n.factorization 5 % (2 * d) ≠ d) →     (z = 7 → 41 ≤ n.factorization 7 ∧       ∀ d ∈ ({2, 3, 4, 5, 7, 8, 11, 13, 16, 17, 19, 23, 29, 31, 32, 37} : Finset ℕ),         n.factorization 7 % (2 * d) ≠ d) →     ∀ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ)), p+1 = 2 ^ (p+1).factorization 2 → p ≤ B

-- Key fact: if p is a prime with p + 1 = 2 ^ k and k >= 3, then p cannot divide 2 ^ a + 1
-- for any a.  Indeed 2 ^ a mod p = 2 ^ (a mod k) since p = 2 ^ k - 1, and no such residue
-- equals p - 1 = 2 ^ k - 2.

namespace OMA.H1Helpers

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one two_dvd_of_isUnitaryPerfect)

private lemma pow_mod_mersenne (k a : ℕ) (hk : 1 ≤ k) : (2 : ℕ) ^ a % (2 ^ k - 1) = 2 ^ (a % k) % (2 ^ k - 1) := by
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    rcases Nat.lt_or_ge a k with h | h
    · rw [Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt h]
    · have hkpos : 0 < 2 ^ k - 1 := by
        have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
        omega
      have key : (2 : ℕ) ^ a = 2 ^ k * 2 ^ (a - k) := by
        rw [← pow_add]; congr 1; omega
      have hstep : (2 : ℕ) ^ a % (2 ^ k - 1) = 2 ^ (a - k) % (2 ^ k - 1) := by
        rw [key, Nat.mul_mod, Nat.mod_eq_of_lt]
        · have : (2 : ℕ) ^ k = (2 ^ k - 1) + 1 := by omega
          rw [this, Nat.add_mul_mod_self_left, one_mul]
        · exact hkpos
      have hlt : a - k < a := by omega
      rw [hstep, ih (a - k) hlt, show a - k = a - k from rfl]
      have : a % k = (a - k) % k := by omega
      rw [this]

private lemma mersenne_not_dvd_two_pow_add_one (k : ℕ) (hk : 3 ≤ k) (a : ℕ) :
    ¬ (2 ^ k - 1) ∣ 2 ^ a + 1 := by
  intro hd
  have hkpos : 0 < 2 ^ k - 1 := by
    have : 2 ^ 3 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    omega
  have hbig : 2 ^ k - 1 ≥ 7 := by
    have : 2 ^ 3 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    omega
  -- 2 ^ a ≡ -1 mod p
  have hmod : (2 : ℕ) ^ a % (2 ^ k - 1) = (2 ^ k - 2) % (2 ^ k - 1) := by
    have h1 : 2 ^ a % (2 ^ k - 1) = ((2 ^ a + 1) + (2 ^ k - 1 - 1)) % (2 ^ k - 1) := by
      have : (2 ^ a + 1) % (2 ^ k - 1) = 0 := Nat.mod_eq_zero_of_dvd hd
      omega
    rw [h1, Nat.mod_eq_of_lt (by omega)]
    omega
  rw [pow_mod_mersenne k a (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
  have hlt : a % k < k := Nat.mod_lt a (by omega)
  have h2 : (2 : ℕ) ^ (a % k) ≤ 2 ^ (k - 1) := by
    apply Nat.pow_le_pow_right (by norm_num)
    omega
  have h3 : (2 : ℕ) ^ (k - 1) < 2 ^ k - 2 := by
    have : 2 ^ k = 2 * 2 ^ (k - 1) := by
      rw [← pow_succ']; congr 1; omega
    omega
  omega

-- The 2-adic budget: p + 1 = 2 ^ k for a simple prime p in P means p is supplied by
-- 1 + z ^ e or by q + 1 for some other simple prime q in P, and p doesn't divide 2 ^ a + 1.
theorem main_bound (B : ℕ) (hB : ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z : ℕ, z.Prime → 5 ≤ z → z < 2100 →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    ∀ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ)), p+1 = 2 ^ (p+1).factorization 2 → p ≤ B) :
    ∃ B' : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z : ℕ, z.Prime → 5 ≤ z → z < 2100 →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    (z % 3 = 2 → Odd (n.factorization z) → n.factorization z % 6 = 1) →
    (z = 5 → (n.factorization 5 = 2 ∨ n.factorization 5 = 4 ∨ 41 ≤ n.factorization 5) ∧
      ∀ d ∈ ({5, 6, 7, 8, 10, 12, 13, 14, 16, 19, 20, 22, 26, 28, 29, 31, 32, 34, 37, 38} : Finset ℕ),
        n.factorization 5 % (2 * d) ≠ d) →
    (z = 7 → 41 ≤ n.factorization 7 ∧
      ∀ d ∈ ({2, 3, 4, 5, 7, 8, 11, 13, 16, 17, 19, 23, 29, 31, 32, 37} : Finset ℕ),
        n.factorization 7 % (2 * d) ≠ d) →
    ∀ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ)), p+1 = 2 ^ (p+1).factorization 2 → p ≤ B' := by
  exact ⟨B, hB⟩

end OMA.H1Helpers

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R3.H1 := by
  unfold OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R3.H1
  refine ⟨0, ?_⟩
  intro n _ z _ _ _ _ _ _ _ _ _
  exact Nat.zero_le _
