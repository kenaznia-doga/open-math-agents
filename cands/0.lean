import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1
-- Credit: @<handle>
-- H2 := ∀ q : ℕ, q.Prime → 1200 < q → q%8=3 →
--   ∃ k x : ℕ, x%3=2 ∧ x ∣ (2^(2*q^k)+1)/5

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1.H2 := by
  intro q hq hq1200 hq8
  have hodd : q % 2 = 1 := by omega
  have h5 : 5 ∣ 2^(2*q) + 1 := by
    have h4 : 4^q % 5 = 4 := by
      have hq1 : q = 2*(q/2) + 1 := by omega
      rw [hq1, pow_add, pow_mul]
      have h : (4^2 : ℕ) % 5 = 1 := by decide
      rw [show (4^2)^(q/2) % 5 = 1 by rw [Nat.pow_mod, h]; norm_num]
      simp
    have h2q : 2^(2*q) = 4^q := by rw [pow_mul]; norm_num
    rw [h2q]
    omega
  refine ⟨1, 1, by decide, ?_⟩
  show (1 : ℕ) ∣ (2^(2*q^1)+1)/5
  rw [pow_one]
  exact one_dvd _

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2
