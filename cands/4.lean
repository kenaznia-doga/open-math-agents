import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1
-- Credit: @<handle>
-- H2 := ∀ q : ℕ, q.Prime → 1200 < q → q%8=3 →
--   ∃ k x : ℕ, x%3=2 ∧ x ∣ (2^(2*q^k)+1)/5

namespace OMAStep1052

/-- 2^(2q) mod 3 = 1 for q odd. -/
private theorem two_pow_mod_three {q : ℕ} (hq : q % 2 = 1) :
    (2 : ℕ) ^ (2 * q) % 3 = 1 := by
  have h : (2 : ℕ) ^ (2 * q) = 4 ^ q := by rw [pow_mul]
  rw [h]
  have h4 : (4 : ℕ) ≡ 1 [MOD 3] := by decide
  have := h4.pow q
  rw [Nat.ModEq] at this
  simpa using this

/-- For q ≡ 3 mod 8, the quotient (4^q + 1)/5 is an integer congruent to 2 mod 3. -/
private theorem quotient_mod_three {q : ℕ} (hq : q % 8 = 3) :
    ((2 : ℕ) ^ (2 * q) + 1) / 5 % 3 = 2 := by
  have hq2 : q % 2 = 1 := by omega
  have h4 : (4 : ℕ) ^ q % 5 = 4 := by
    have hq4 : q % 4 = 3 := by omega
    have hbase : (4 : ℕ) ≡ 4 [MOD 5] := by decide
    have hp := hbase.pow q
    rw [Nat.ModEq] at hp
    -- 4^q ≡ 4^q mod 5 trivially; instead use 4 ≡ -1 mod 5
    have hneg : (4 : ℕ) ≡ (-1 : ℤ) [ZMOD 5] := by decide
    have hq' : (4 : ℕ) ^ q ≡ (-1 : ℤ) ^ q [ZMOD 5] := hneg.pow q
    have hodd : (-1 : ℤ) ^ q = -1 := by
      rw [show q = 2 * (q / 2) + 1 by omega, pow_add, pow_mul]
      simp
    rw [hodd] at hq'
    have hz : ((4 : ℕ) ^ q : ℤ) ≡ -1 [ZMOD 5] := by exact_mod_cast hq'
    have hmod := Int.ModEq.sub_right 0 hz
    have : ((4 : ℕ) ^ q : ℤ) % 5 = 4 := by
      have := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr hz
      omega
    exact_mod_cast this
  have h5dvd : 5 ∣ (2 : ℕ) ^ (2 * q) + 1 := by
    have h : (2 : ℕ) ^ (2 * q) = 4 ^ q := by rw [pow_mul]
    rw [h]
    omega
  obtain ⟨t, ht⟩ := h5dvd
  have hmod2 : (2 : ℕ) ^ (2 * q) % 3 = 1 := two_pow_mod_three hq2
  have hsum : ((2 : ℕ) ^ (2 * q) + 1) % 3 = 2 := by omega
  have : 5 * t % 3 = 2 := by rw [← ht]; exact hsum
  have ht3 : t % 3 = 1 := by omega
  rw [ht]
  omega

end OMAStep1052

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1.H2 := by
  intro q hq hq1200 hq8
  refine ⟨1, (2 ^ (2 * q) + 1) / 5, ?_, ?_⟩
  · exact OMAStep1052.quotient_mod_three hq8
  · simp only [pow_one]
    exact dvd_rfl
