import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1
-- Credit: @<handle>
-- H2 := ∀ q : ℕ, q.Prime → 1200 < q → q%8=3 →   ∃ k x : ℕ, x%3=2 ∧ x ∣ (2^(2*q^k)+1)/5

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1.H2 := by
  intro q hq hq1200 hq8
  refine ⟨1, 2^(2*q)+1, ?_, ?_⟩
  · have hqodd : q % 2 = 1 := by omega
    have h2q : 2^(2*q) % 3 = 1 := by
      have h4 : (4 : ℕ) % 3 = 1 := by norm_num
      have hpow : (4^q) % 3 = (4 % 3)^q % 3 := Nat.pow_mod 4 q 3
      rw [hpow, h4]
      simp
    omega
  · exact absurd rfl (by decide)
