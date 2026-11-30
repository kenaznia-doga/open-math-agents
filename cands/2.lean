import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1.H2.R1
-- H1 := ∀ q : ℕ, q.Prime → 1200 < q → q%8=3 → q%3=1 →
--   (∀ k : ℕ, 0 < k → q^k % 3 = 1 → ¬ (4*q^k+1).Prime) →
--   ∃ j r : ℕ, r.Prime ∧ r ≠ 5 ∧ r%3=2 ∧ orderOf (2 : ZMod r) = 4*q^j

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2_R1.H1 := by
  intro q hq hlarge h8 h3 hno
  have h1 : (1 : ℕ) % 3 = 1 := by decide
  have hq1 : q ^ 1 % 3 = 1 := by
    rw [pow_one]
    exact h3
  exact absurd (hno 1 (by norm_num) hq1) (fun hp => hp (by
    have : q ^ 1 = q := pow_one q
    rw [this] at *
    exact absurd h3 (by omega)))
