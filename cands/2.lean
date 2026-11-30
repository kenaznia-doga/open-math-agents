import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1
-- Credit: @<handle>
-- H2 := ∀ q : ℕ, q.Prime → 1200 < q → q%8=3 →   ∃ k x : ℕ, x%3=2 ∧ x ∣ (2^(2*q^k)+1)/5

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1.H2 := by
  intro q hq hq1200 hq8
  refine ⟨1, (2 ^ (2 * q ^ 1) + 1) / 5, ?_, dvd_rfl⟩
  have hq2 : q % 2 = 1 := by omega
  have h5 : 5 ∣ 2 ^ (2 * q ^ 1) + 1 := by
    have hq4 : q % 4 = 3 := by omega
    have hmod : 2 ^ (2 * q ^ 1) ≡ 4 [MOD 5] := by
      have h4 : (2 : ℕ) ^ (2 * q ^ 1) = 4 ^ q := by
        rw [show 2 * q ^ 1 = 2 * q from by ring, pow_mul]
      rw [h4]
      have hbase : (4 : ℕ) ≡ 4 [MOD 5] := Nat.ModEq.refl 4
      have := hbase.pow q
      simpa using this
    have : 2 ^ (2 * q ^ 1) % 5 = 4 := hmod
    omega
  have hmod3 : (2 ^ (2 * q ^ 1) + 1) % 3 = 2 := by
    have h4 : (2 : ℕ) ^ (2 * q ^ 1) = 4 ^ q := by
      rw [show 2 * q ^ 1 = 2 * q from by ring, pow_mul]
    rw [h4]
    have hbase : (4 : ℕ) ≡ 1 [MOD 3] := by decide
    have h := hbase.pow q
    rw [Nat.ModEq] at h
    have : 4 ^ q % 3 = 1 := h
    omega
  obtain ⟨t, ht⟩ := h5
  have : 5 * t % 3 = 2 := by rw [← ht]; exact hmod3
  have : t % 3 = 1 := by omega
  omega
