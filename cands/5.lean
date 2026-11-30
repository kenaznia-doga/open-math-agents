import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1
-- Credit: @<handle>
-- H2 := ∀ q : ℕ, q.Prime → 1200 < q → q%8=3 →   ∃ k x : ℕ, x%3=2 ∧ x ∣ (2^(2*q^k)+1)/5

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2

/-- For q congruent to 3 mod 8, 2^(2*q) is congruent to 1 mod 3. -/
private theorem two_pow_mod_three {q : ℕ} :
    (2 ^ (2 * q)) % 3 = 1 := by
  have h : 2 ^ (2 * q) = 4 ^ q := by rw [pow_mul]
  rw [h]
  have h4 : (4 : ℕ) ≡ 1 [MOD 3] := by decide
  have hp := h4.pow q
  rw [Nat.ModEq] at hp
  simpa using hp

/-- For q congruent to 3 mod 8, 5 divides 2^(2*q) + 1. -/
private theorem five_dvd {q : ℕ} (hq : q % 8 = 3) :
    5 ∣ 2 ^ (2 * q) + 1 := by
  have h : 2 ^ (2 * q) = 4 ^ q := by rw [pow_mul]
  rw [h]
  have hq4 : q % 4 = 3 := by omega
  obtain ⟨s, hs⟩ : ∃ s, q = 4 * s + 3 := ⟨q / 4, by omega⟩
  rw [hs]
  have h4 : (4 : ℕ) ≡ 4 [MOD 5] := by decide
  have hp : (4 : ℕ) ^ (4 * s + 3) ≡ 4 ^ (4 * s + 3) [MOD 5] := Nat.ModEq.refl _
  have hcycle : (4 : ℕ) ^ (4 * s + 3) ≡ 4 ^ 3 [MOD 5] := by
    have h4p : (4 : ℕ) ^ 4 ≡ 1 [MOD 5] := by decide
    have h1 : (4 : ℕ) ^ (4 * s) ≡ 1 [MOD 5] := by
      rw [pow_mul]
      exact h4p.pow s
    have h2 : (4 : ℕ) ^ (4 * s + 3) = 4 ^ (4 * s) * 4 ^ 3 := by rw [pow_add]
    rw [h2]
    exact h1.mul (Nat.ModEq.refl _)
  have hval : (4 : ℕ) ^ 3 % 5 = 4 := by norm_num
  rw [Nat.ModEq] at hcycle
  rw [hcycle, hval]
  norm_num

/-- The quotient (4^q + 1)/5 is congruent to 2 mod 3 when q is 3 mod 8. -/
private theorem quotient_mod_three {q : ℕ} (hq : q % 8 = 3) :
    ((2 ^ (2 * q) + 1) / 5) % 3 = 2 := by
  have h5 := five_dvd hq
  have hmod : (2 ^ (2 * q) + 1) % 3 = 2 := by
    have h := two_pow_mod_three (q := q)
    omega
  obtain ⟨t, ht⟩ := h5
  have hsum : 5 * t = 2 ^ (2 * q) + 1 := ht.symm
  have : (5 * t) % 3 = 2 := by rw [hsum]; exact hmod
  have ht3 : t % 3 = 1 := by omega
  rw [← ht]
  omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1.H2 := by
  intro q hq hq1200 hq8
  refine ⟨1, (2 ^ (2 * q) + 1) / 5, ?_, ?_⟩
  · exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2.quotient_mod_three hq8
  · simp only [pow_one]
    exact dvd_rfl
