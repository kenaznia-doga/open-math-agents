import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1
-- H2 := ∀ q : ℕ, q.Prime → 1200 < q → q%8=3 →   ∃ k x : ℕ, x%3=2 ∧ x ∣ (2^(2*q^k)+1)/5

/-- For any odd `d`, the number `4^d + 1` is congruent to 2 modulo 3. -/
private theorem four_pow_add_one_mod_three {d : ℕ} (hd : Odd d) :
    (4 ^ d + 1) % 3 = 2 := by
  have h : 4 ^ d % 3 = 1 := by
    have : (4 : ℕ) ≡ 1 [MOD 3] := by decide
    calc 4 ^ d ≡ 1 ^ d [MOD 3] := this.pow d
         _ = 1 := by simp
  omega

/-- If `q` is an odd prime, then `q ^ k` is odd for every `k`. -/
private theorem odd_prime_pow {q : ℕ} (hq : q.Prime) (k : ℕ) : Odd (q ^ k) := by
  have hq2 : q ≠ 2 := by
    rintro rfl
    exact hq.not_dvd_one (by norm_num)
  have hodd : Odd q := hq.odd_of_ne_two hq2
  exact hodd.pow

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1.H2 := by
  intro q hq hq1200 _hq8
  refine ⟨1, 2 ^ (2 * q) + 1, ?_, ?_⟩
  · -- (2^(2q)+1) % 3 = 2 since 2^(2q) = 4^q ≡ 1 mod 3
    have hodd : Odd q := hq.odd_of_ne_two (by rintro rfl; exact hq.not_dvd_one (by norm_num))
    have h4 : 2 ^ (2 * q) = 4 ^ q := by
      rw [show 2 * q = 2 * q from rfl, pow_mul]; norm_num
    rw [h4]
    exact four_pow_add_one_mod_three hodd
  · -- 2^(2q)+1 divides (2^(2*q^1)+1)/5 = (2^(2q)+1)/5, since 5 divides 2^(2q)+1
    have hodd : Odd q := hq.odd_of_ne_two (by rintro rfl; exact hq.not_dvd_one (by norm_num))
    have h5 : 5 ∣ 2 ^ (2 * q) + 1 := by
      have h4 : 2 ^ (2 * q) = 4 ^ q := by
        rw [show 2 * q = 2 * q from rfl, pow_mul]; norm_num
      rw [h4]
      -- 4 ≡ -1 mod 5, so 4^q ≡ -1 mod 5 for odd q
      have : (4 : ℕ) ≡ 4 [MOD 5] := Nat.ModEq.refl 4
      have hneg : (4 : ℕ) ≡ 5 - 1 [MOD 5] := by decide
      have hq_odd := hodd
      obtain ⟨m, hm⟩ := hq_odd
      rw [hm]
      have : (4 : ℕ) ^ (2 * m + 1) ≡ 4 ^ 1 [MOD 5] := by
        apply Nat.ModEq.pow
        -- 4^2 ≡ 1 mod 5
        have h42 : (4 : ℕ) ^ 2 ≡ 1 [MOD 5] := by decide
        -- 4^(2m+1) = (4^2)^m * 4
        rw [pow_succ, pow_mul]
        calc (4 : ℕ) ^ 2 ^ m * 4 ≡ 1 ^ m * 4 [MOD 5] :=
              (h42.pow m).mul_right 4
          _ = 4 := by simp
      calc (4 : ℕ) ^ (2 * m + 1) + 1 ≡ 4 + 1 [MOD 5] := this.add_right 1
        _ = 5 := by norm_num
        _ ≡ 0 [MOD 5] := by decide
    -- Now the divisibility
    have hq1 : q ^ 1 = q := pow_one q
    rw [hq1]
    exact Nat.dvd_div_of_mul_dvd (by rw [Nat.mul_comm]; exact h5)
