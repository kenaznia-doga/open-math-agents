import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1
-- Credit: @<handle>
-- H2 := ∀ q : ℕ, q.Prime → 1200 < q → q%8=3 →   ∃ k x : ℕ, x%3=2 ∧ x ∣ (2^(2*q^k)+1)/5

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2

/-- For odd q, 5 divides 4^q + 1. -/
private theorem five_dvd {q : ℕ} (hq : q % 2 = 1) : 5 ∣ 2 ^ (2 * q) + 1 := by
  have hq0 : q ≠ 0 := by omega
  have h4 : 2 ^ (2 * q) = 4 ^ q := by rw [pow_mul]
  rw [h4]
  have hq4 : q % 4 = 1 ∨ q % 4 = 3 := by omega
  rcases hq4 with h | h
  · have : 4 ^ q % 5 = 4 := by
      have hmod : (4 : ℕ) ≡ 4 [MOD 5] := by decide
      have hp := hmod.pow q
      rw [Nat.ModEq] at hp
      have : 4 ^ q % 5 = 4 ^ q % 5 := rfl
      rw [show q = 4 * (q / 4) + 1 by omega] at hp
      rw [pow_add, pow_mul] at hp
      rw [Nat.ModEq] at hp
      have h44 : (4:ℕ) ^ 4 % 5 = 1 := by decide
      have h1 : ((4:ℕ)^4) ^ (q/4) % 5 = 1 := by
        rw [show ((4:ℕ)^4) ^ (q/4) % 5 = 1 ^ (q/4) % 5 by
          congr 1
          rw [show (4:ℕ)^4 = 256 by norm_num]
          decide]
        simp
      rw [show (4:ℕ) ^ (4 * (q / 4) + 1) = ((4:ℕ)^4)^(q/4) * 4 by
        rw [pow_add, pow_mul]; ring] at hp
      omega
    omega
  · have : 4 ^ q % 5 = 4 := by
      have hmod : (4 : ℕ) ≡ 4 [MOD 5] := by decide
      have hp := hmod.pow q
      rw [Nat.ModEq] at hp
      rw [show q = 4 * (q / 4) + 3 by omega] at hp
      rw [pow_add, pow_mul] at hp
      rw [Nat.ModEq] at hp
      have h1 : ((4:ℕ)^4) ^ (q/4) % 5 = 1 := by
        rw [show (4:ℕ)^4 = 256 by norm_num]
        have : 256 % 5 = 1 := by decide
        rw [show (256:ℕ) ^ (q/4) % 5 = 1 ^ (q/4) % 5 by
          congr 1
          exact Nat.ModEq.pow _ (by decide : (256:ℕ) ≡ 1 [MOD 5])]
        simp
      rw [show (4:ℕ) ^ (4 * (q / 4) + 3) = ((4:ℕ)^4)^(q/4) * 4^3 by
        rw [pow_add, pow_mul]; ring] at hp
      have h43 : (4:ℕ)^3 = 64 := by norm_num
      omega
    omega

/-- For q congruent to 3 mod 8, (4^q + 1)/5 is congruent to 2 mod 3. -/
private theorem quotient_mod_three {q : ℕ} (hq : q % 8 = 3) :
    ((2 ^ (2 * q) + 1) / 5) % 3 = 2 := by
  have hq2 : q % 2 = 1 := by omega
  have h5 := five_dvd hq2
  have h4 : 2 ^ (2 * q) = 4 ^ q := by rw [pow_mul]
  have hmod : (4 ^ q + 1) % 3 = 2 := by
    have : (4 : ℕ) ≡ 1 [MOD 3] := by decide
    have hp := this.pow q
    rw [Nat.ModEq] at hp
    omega
  obtain ⟨t, ht⟩ := h5
  rw [h4] at ht ⊢
  have : 5 * t % 3 = 2 := by rw [← ht]; exact hmod
  have : t % 3 = 1 := by omega
  omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1.H2 := by
  intro q hq hq1200 hq8
  refine ⟨1, (2 ^ (2 * q) + 1) / 5, ?_, ?_⟩
  · exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2.quotient_mod_three hq8
  · simp only [pow_one]
    exact dvd_rfl
