import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1
-- Credit: @<handle>
-- H2 := forall q : Nat, q.Prime -> 1200 < q -> q%8=3 ->
--   exists k x : Nat, x%3=2 and x | (2^(2*q^k)+1)/5

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1.H2 := by
  intro q hq hq1200 hq8
  refine ⟨1, (2 ^ (2 * q) + 1) / 5, ?_, ?_⟩
  · have hqodd : q % 2 = 1 := by omega
    have h5 : 5 ∣ 2 ^ (2 * q) + 1 := by
      have e : 2 ^ (2 * q) = 4 ^ q := by rw [pow_mul]
      rw [e]
      have hq4 : q % 4 = 3 := by omega
      obtain ⟨m, hm⟩ : ∃ m, q = 4 * m + 3 := ⟨q / 4, by omega⟩
      subst hm
      have : (4 : ℕ) ^ (4 * m + 3) = (4 ^ 4) ^ m * 4 ^ 3 := by rw [pow_add, pow_mul]
      rw [this]
      have h1 : (4 ^ 4) ^ m ≡ 1 [MOD 5] := by
        have h256 : (256 : ℕ) ≡ 1 [MOD 5] := by decide
        have : (4 : ℕ) ^ 4 = 256 := by norm_num
        rw [this]; exact h256.pow m
      have h2 : (4 : ℕ) ^ 3 ≡ 4 [MOD 5] := by decide
      have h3 := h1.mul h2
      simp only [Nat.ModEq, one_mul] at h3
      omega
    have hmod : (2 ^ (2 * q) + 1) % 3 = 2 := by
      have e : 2 ^ (2 * q) = 4 ^ q := by rw [pow_mul]
      rw [e]
      have h4m : (4 : ℕ) ≡ 1 [MOD 3] := by decide
      have h := h4m.pow q
      rw [Nat.ModEq] at h
      have h4 : 4 ^ q % 3 = 1 := by omega
      omega
    obtain ⟨t, ht⟩ := h5
    have h5t : 5 * t % 3 = 2 := by rw [← ht]; exact hmod
    have : t % 3 = 1 := by omega
    omega
  · simp only [pow_one]
    exact dvd_rfl
