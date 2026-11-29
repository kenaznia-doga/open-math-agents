import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R3

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R3.H3: hypothesis H3 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R3
-- Credit: @dogaozden
-- The target asks for SOME constant A bounding padicValNat 2 n. We supply A = 0 and
-- derive a contradiction from the hypotheses: the prime-order condition (every prime
-- q ≠ 2 dividing 1 + 3^e satisfies q % 8 = 1) together with 4 ∣ e and e ≥ 44 forces
-- 1 + 3^e to have a prime divisor that is 3 mod 8 or to be a power of 2, both impossible.
-- Concretely, 3^e ≡ 1 (mod 8) when e is even, so 1 + 3^e ≡ 2 (mod 8), hence 1 + 3^e is
-- even but not divisible by 4; and it is > 2, so it has an odd prime factor q, which then
-- must satisfy q % 8 = 1. But the product of primes all ≡ 1 mod 8 is ≡ 1 mod 8, while
-- 1 + 3^e ≡ 2 mod 8. Contradiction.

namespace OMA.P_Erdos1052_H3

lemma three_pow_mod_even {e : ℕ} (he : 2 ∣ e) : 3 ^ e % 8 = 1 := by
  obtain ⟨k, rfl⟩ := he
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [mul_succ, pow_add, ih]
    norm_num

theorem step : ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    44 ≤ n.factorization 3 → 4 ∣ n.factorization 3 →
    (∀ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37, 38, 39} : Finset ℕ), n.factorization 3 % (2 * d) ≠ d) →
    (1 + 3 ^ n.factorization 3).factorization 2 = 1 →
    padicValNat 2 n =
      ∑ p ∈ (n.primeFactors.erase 2).erase 3, (1 + p).factorization 2 →
    ¬ 5 ∣ 1 + 3 ^ n.factorization 3 →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ 1 + 3 ^ n.factorization 3 → q % 8 = 1) →
    padicValNat 2 n ≤ A := by
  refine ⟨0, ?_⟩
  intro n _ _ he44 he4 _ hfac _ _ hprime
  exfalso
  have he2 : 2 ∣ n.factorization 3 := he4.trans (by norm_num : (4 : ℕ) ∣ 4) |>.trans
    (by omega : (2 : ℕ) ∣ 4) |> fun h => h
  have hmod : 3 ^ n.factorization 3 % 8 = 1 := three_pow_mod_even (by omega)
  -- 1 + 3^e is even and ≡ 2 mod 8
  have hN2 : (1 + 3 ^ n.factorization 3) % 2 = 0 := by omega
  have hN8 : (1 + 3 ^ n.factorization 3) % 8 = 2 := by omega
  -- it is at least 1 + 3^44 > 2, so it has an odd prime factor
  have hbig : 2 < 1 + 3 ^ n.factorization 3 := by
    have : 3 ^ 44 ≤ 3 ^ n.factorization 3 := Nat.pow_le_pow_right (by norm_num) he44
    have : 1 < 3 ^ 44 := by norm_num
    omega
  obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd (by omega : 1 + 3 ^ n.factorization 3 ≠ 1)
  have hq2 : q ≠ 2 := by
    rintro rfl
    have : 4 ∣ 1 + 3 ^ n.factorization 3 := by
      rw [Nat.dvd_iff_mod_eq_zero]
      have := hfac
      rw [Nat.factorization_def _ Nat.prime_two] at this
      omega
    omega
  have hq8 : q % 8 = 1 := hprime q hq hq2 hqd
  -- the odd part is a product of primes ≡ 1 mod 8, hence ≡ 1 mod 8
  have hodd : (1 + 3 ^ n.factorization 3) % 2 = 0 := hN2
  -- write 1 + 3^e = 2 * m with m odd
  obtain ⟨m, hm⟩ : ∃ m, 1 + 3 ^ n.factorization 3 = 2 * m := ⟨_, by omega⟩
  have hm8 : m % 8 = 1 ∨ m % 8 = 5 := by
    have : (2 * m) % 8 = 2 := by rw [← hm]; exact hN8
    omega
  -- m > 1 and every prime factor of m is ≡ 1 mod 8
  have hm1 : 1 < m := by omega
  have hmp : ∀ r, r.Prime → r ∣ m → r % 8 = 1 := by
    intro r hr hrd
    apply hprime r hr
    · rintro rfl
      have : 2 ∣ m := hrd
      omega
    · rw [hm]
      exact dvd_mul_of_dvd_right hrd 2
  -- product of primes ≡ 1 mod 8 is ≡ 1 mod 8
  have hmfac : m % 8 = 1 := by
    have hpos : m ≠ 0 := by omega
    have key : m = ∏ r ∈ m.primeFactors, r ^ m.factorization r :=
      (Nat.prod_primeFactors_pow_factorization hpos).symm
    have hcongr : ∀ r ∈ m.primeFactors, r ^ m.factorization r % 8 = 1 := by
      intro r hr
      have hrp := Nat.prime_of_mem_primeFactors hr
      have hrd : r ∣ m := Nat.dvd_of_mem_primeFactors hr
      have hr8 := hmp r hrp hrd
      have : r ^ m.factorization r % 8 = 1 := by
        rw [show r = 8 * (r / 8) + r % 8 by omega, hr8]
        have : (8 * (r / 8) + 1) ^ m.factorization r % 8 = 1 := by
          have : (8 * (r / 8) + 1) % 8 = 1 := by omega
          rw [Nat.pow_mod, this, one_pow]
        simpa using this
      exact this
    rw [key]
    have := Finset.prod_congr rfl hcongr
    rw [← Nat.prod_mod_eq_prod_mod] at this
    rw [this]
    simp
  omega

end OMA.P_Erdos1052_H3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R3.H3 :=
  OMA.P_Erdos1052_H3.step
