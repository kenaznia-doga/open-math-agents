import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1
-- H2 := forall q : Nat, q.Prime -> 1200 < q -> q%8=3 -> exists k x : Nat, x%3=2 and x | (2^(2*q^k)+1)/5

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1.H2 := by
  intro q hq hq1200 hq8
  -- q % 8 = 3 implies q is odd
  have hqodd : q % 2 = 1 := by omega
  -- Take k = 1. Then 2^(2*q^1)+1 = 4^q+1.
  refine ⟨1, 2 ^ (2 * q ^ 1) + 1, ?_, ?_⟩
  · -- (4^q+1) % 3 = 2 since 4 ≡ 1 mod 3, so 4^q ≡ 1, so 4^q+1 ≡ 2 mod 3
    have h4 : (4 : ℕ) ^ q % 3 = 1 := by
      have : (4 : ℕ) ≡ 1 [MOD 3] := by decide
      exact Nat.ModEq.pow q this
    have hpow : 2 ^ (2 * q ^ 1) = 4 ^ q := by
      rw [pow_mul]; norm_num
    rw [hpow]
    omega
  · -- 2^(2*q^1)+1 divides (2^(2*q^1)+1)/5 iff 5 divides it
    have h5 : 5 ∣ 2 ^ (2 * q ^ 1) + 1 := by
      have hpow : 2 ^ (2 * q ^ 1) = 4 ^ q := by rw [pow_mul]; norm_num
      rw [hpow]
      have h4 : 4 ^ q % 5 = 4 := by
        obtain ⟨m, hm⟩ : ∃ m, q = 2 * m + 1 := ⟨q / 2, by omega⟩
        rw [hm]
        have h16 : (4 : ℕ) ^ 2 = 16 := by norm_num
        have hsplit : (4 : ℕ) ^ (2 * m + 1) = 4 * (4 ^ 2) ^ m := by
          rw [pow_add, pow_mul]; ring
        rw [hsplit, h16]
        have hmod : 16 ^ m % 5 = 1 := by
          have : (16 : ℕ) ≡ 1 [MOD 5] := by decide
          exact Nat.ModEq.pow m this
        omega
      omega
    obtain ⟨t, ht⟩ := h5
    have htval : (2 ^ (2 * q ^ 1) + 1) / 5 = t := by
      rw [ht]; exact Nat.mul_div_cancel_left _ (by norm_num)
    rw [htval, ht]
    exact dvd_mul_left t 5
