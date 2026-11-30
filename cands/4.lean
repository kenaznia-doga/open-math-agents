import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1
-- Credit: @<handle>
-- H2 := ∀ q : ℕ, q.Prime → 1200 < q → q%8=3 →   ∃ k x : ℕ, x%3=2 ∧ x ∣ (2^(2*q^k)+1)/5

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1

/-- For q with q % 8 = 3, we have 4^q ≡ 4 (mod 5), so 4^q + 1 ≡ 0 (mod 5). -/
private theorem five_dvd {q : ℕ} (hq : q % 8 = 3) : 5 ∣ 2 ^ (2 * q) + 1 := by
  have hq4 : q % 4 = 3 := by omega
  have h4q : 2 ^ (2 * q) = 4 ^ q := by rw [pow_mul]
  rw [h4q]
  have hmod : (4 : ℕ) ^ q % 5 = 4 := by
    have h1 : (4 : ℕ) ≡ 4 [MOD 5] := Nat.ModEq.refl 4
    have h2 : (4 : ℕ) ^ q ≡ 4 ^ q [MOD 5] := Nat.ModEq.refl _
    have hcycle : (4 : ℕ) ^ q % 5 = 4 ^ (q % 4) % 5 := by
      rw [Nat.pow_mod]
      -- 4 ≡ -1 mod 5 so 4^k ≡ (-1)^k
      have : (4 : ℕ) % 5 = 4 := by norm_num
      rw [this]
      -- 4^q mod 5: use period 2 since 4^2 = 16 ≡ 1
      have h4sq : (4 : ℕ) ^ 2 % 5 = 1 := by norm_num
      have hq2 : q % 2 = 1 := by omega
      rw [show q = 2 * (q/2) + q % 2 from by omega]
      rw [pow_add, pow_mul, Nat.mul_mod, h4sq]
      simp [hq2]
    rw [hcycle]
    rw [show q % 4 = 3 from hq4]
    norm_num
  omega

/-- For q with q % 8 = 3, (4^q+1)/5 ≡ 2 (mod 3). -/
private theorem quotient_mod_three {q : ℕ} (hq : q % 8 = 3) :
    ((2 ^ (2 * q) + 1) / 5) % 3 = 2 := by
  have hq2 : q % 2 = 1 := by omega
  -- 4^q mod 3: 4 ≡ 1 mod 3, so 4^q ≡ 1 mod 3, thus 4^q + 1 ≡ 2 mod 3
  have hmod : (2 ^ (2 * q) + 1) % 3 = 2 := by
    have h4q : 2 ^ (2 * q) = 4 ^ q := by rw [pow_mul]
    rw [h4q]
    have : (4 : ℕ) ^ q % 3 = 1 := by
      have h4 : (4 : ℕ) % 3 = 1 := by norm_num
      rw [Nat.pow_mod, h4]
      simp
    omega
  have h5 := five_dvd hq
  obtain ⟨t, ht⟩ := h5
  have htmod : (5 * t) % 3 = 2 := by rw [← ht]; exact hmod
  have ht3 : t % 3 = 1 := by omega
  rw [ht]
  rw [Nat.mul_div_cancel_left _ (by norm_num : 0 < 5)]
  exact ht3

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1.H2 := by
  intro q hq hq1200 hq8
  refine ⟨1, (2 ^ (2 * q) + 1) / 5, ?_, ?_⟩
  · exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2.quotient_mod_three hq8
  · simp only [pow_one]
    exact dvd_rfl
