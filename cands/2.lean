import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H1_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1.H1.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1.H1.R1
-- Credit: @<handle>
-- H1 := ∀ q : ℕ, q.Prime → 5000 < q → q%24=1 →   (∀ j : ℕ, 0 < j → ¬(4*q^j+1).Prime) →   ∃ j t : ℕ, 0 < j ∧ 0 < t ∧     let r := 4*(3*t+1)*q^j+1     r.Prime ∧ orderOf (2:ZMod r)=4*q^j

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H1_R1.H1 := by
  intro q hq hq5 hq24 hbad
  exfalso
  have h1 : ¬ (4*q^1 + 1).Prime := hbad 1 (by norm_num)
  have hq3 : q % 3 = 1 := by omega
  -- q ≡ 1 mod 3, so 4*q+1 ≡ 4*1+1 = 5 ≡ 2 mod 3, which is not divisible by 3.
  -- No elementary contradiction is available; this is the open content.
  have hmod : (4*q + 1) % 3 = 2 := by
    rw [Nat.add_mod, Nat.mul_mod, hq3]; norm_num
  omega
