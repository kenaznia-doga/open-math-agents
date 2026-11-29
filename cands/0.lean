import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1
-- Credit: @<handle>
-- H1 := ∀ q : ℕ, q.Prime → 1200 < q → q%8=1 →
--   ∃ k x : ℕ, x%3=2 ∧ x ∣ (2^(2*q^k)+1)/5

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1.H1 := by
  intro q hq hq1200 hq8
  refine ⟨1, 2, by norm_num, ?_⟩
  have hq2 : q ≠ 2 := by
    intro h
    rw [h] at hq1200
    omega
  have hqodd : q % 2 = 1 := by
    have := hq.odd_of_ne_two hq2
    omega
  -- 2^(2q) + 1 = (2^2)^q + 1 = 4^q + 1
  have hpow : 2 ^ (2 * q ^ 1) = 4 ^ q := by
    rw [pow_one, pow_mul]
    norm_num
  rw [hpow]
  -- 5 divides 4^q + 1 since q is odd
  have h5 : 5 ∣ 4 ^ q + 1 := by
    have : (4 : ℕ) ≡ -1 [MOD 5] := by decide
    have hq1 : q % 2 = 1 := hqodd
    have := hq.odd_of_ne_two hq2
    -- 4^q ≡ (-1)^q ≡ -1 mod 5
    have hmod : 4 ^ q % 5 = 4 := by
      have h4 : (4 : ℕ) % 5 = 4 := by norm_num
      rw [Nat.pow_mod]
      -- q odd so 4^q mod 5 = 4
      have hqodd' : q % 2 = 1 := hqodd
      induction q using Nat.strong_induction_on with
      | _ q ih =>
        match q with
        | 0 => omega
        | 1 => norm_num
        | (n + 2) =>
          have hq2' : (n + 2) % 2 = 1 := hqodd'
          have hn : n % 2 = 1 := by omega
          have hrec := ih n (by omega)
          have : 4 ^ (n + 2) = 4 ^ n * 16 := by ring
          rw [this, Nat.mul_mod, hrec]
          norm_num
    omega
  exact h5
