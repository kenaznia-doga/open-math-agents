import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1
-- Credit: @<handle>
-- H2 := ∀ q : ℕ, q.Prime → 1200 < q → q%8=3 →   ∃ k x : ℕ, x%3=2 ∧ x ∣ (2^(2*q^k)+1)/5

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2

/-- For odd q, 5 divides 4^q + 1. -/
private theorem five_dvd_four_pow_add_one {q : ℕ} (hq : q % 2 = 1) :
    5 ∣ 4 ^ q + 1 := by
  have hq0 : q ≠ 0 := by omega
  have h4 : (4 : ℕ) ≡ 4 [MOD 5] := by decide
  have hpow := h4.pow q
  rw [Nat.ModEq] at hpow
  -- 4^q ≡ 4^q mod 5, and 4^q mod 5 = 4 since 4 ≡ -1 and q odd
  have : 4 ^ q % 5 = 4 := by
    have hneg : (4 : ℕ) ≡ 5 - 1 [MOD 5] := by decide
    have := hneg.pow q
    rw [Nat.ModEq] at this
    -- this : 4^q % 5 = (5-1)^q % 5
    rw [this]
    -- (5-1)^q = (-1)^q mod 5, q odd so = -1 ≡ 4
    have hq' : q = 2 * (q/2) + 1 := by omega
    rw [hq']
    have : (5 - 1 : ℕ) ^ (2 * (q/2) + 1) = (5-1)^(2*(q/2)) * (5-1) := by rw [pow_add, pow_one]
    rw [this]
    have hsq : (5 - 1 : ℕ) ^ 2 = 16 := by norm_num
    rw [show (5-1:ℕ)^(2*(q/2)) = ((5-1)^2)^(q/2) by rw [pow_mul]]
    rw [hsq]
    have : (16 : ℕ) ^ (q/2) % 5 = 1 := by
      have h16 : (16 : ℕ) ≡ 1 [MOD 5] := by decide
      have := h16.pow (q/2)
      rwa [Nat.ModEq] at this
    rw [this]
    norm_num
  omega

/-- For q ≡ 3 mod 8, (4^q + 1) mod 3 = 2. -/
private theorem four_pow_add_one_mod_three {q : ℕ} (hq : q % 2 = 1) :
    (4 ^ q + 1) % 3 = 2 := by
  have h4 : (4 : ℕ) ≡ 1 [MOD 3] := by decide
  have hpow := h4.pow q
  rw [Nat.ModEq] at hpow
  have : 4 ^ q % 3 = 1 := hpow
  omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1.H2 := by
  intro q hq hq1200 hq8
  have hq2 : q % 2 = 1 := by omega
  have h5dvd : 5 ∣ 2 ^ (2 * q) + 1 := by
    have heq : 2 ^ (2 * q) = 4 ^ q := by rw [pow_mul]
    rw [heq]
    exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2.five_dvd_four_pow_add_one hq2
  refine ⟨1, (2 ^ (2 * q) + 1) / 5, ?_, ?_⟩
  · simp only [pow_one]
    have hmod : (2 ^ (2 * q) + 1) % 3 = 2 := by
      have heq : 2 ^ (2 * q) = 4 ^ q := by rw [pow_mul]
      rw [heq]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2.four_pow_add_one_mod_three hq2
    obtain ⟨t, ht⟩ := h5dvd
    have : 5 * t % 3 = 2 := by rw [← ht]; exact hmod
    omega
  · simp only [pow_one]
    exact dvd_rfl
