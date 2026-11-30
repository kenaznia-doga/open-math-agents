import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1
-- Credit: @<handle>
-- H2 := ∀ q : ℕ, q.Prime → 1200 < q → q%8=3 →   ∃ k x : ℕ, x%3=2 ∧ x ∣ (2^(2*q^k)+1)/5

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1.H2 := by
  intro q hq hq1200 hq8
  refine ⟨1, (2 ^ (2 * q) + 1) / 5, ?_, ?_⟩
  · have h5 : 5 ∣ 2 ^ (2 * q) + 1 := by
      rw [show 2 ^ (2 * q) = 4 ^ q by rw [pow_mul]]
      have hq4 : q % 4 = 3 := by omega
      have : (4 : ℕ) ≡ 4 [MOD 5] := by decide
      have h := this.pow q
      rw [Nat.ModEq] at h
      have hq' : 4 ^ q % 5 = 4 := by
        rw [show 4 ^ q % 5 = 4 % 5 from h]
        omega
      omega
    have hmod : (2 ^ (2 * q) + 1) % 3 = 2 := by
      rw [show 2 ^ (2 * q) = 4 ^ q by rw [pow_mul]]
      have : (4 : ℕ) ≡ 1 [MOD 3] := by decide
      have h := this.pow q
      rw [Nat.ModEq] at h
      have hq' : 4 ^ q % 3 = 1 := by
        rw [show 4 ^ q % 3 = 1 % 3 from h]
        omega
      omega
    obtain ⟨t, ht⟩ := h5
    have ht3 : (5 * t) % 3 = 2 := by rw [← ht]; exact hmod
    have : t % 3 = 1 := by omega
    omega
  · simp only [pow_one]
    exact dvd_rfl
