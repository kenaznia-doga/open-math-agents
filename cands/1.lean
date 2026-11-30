import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H1_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1.H1.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1.H1.R1
-- Credit: @<handle>
-- H1 := ∀ q : ℕ, q.Prime → 5000 < q → q%24=1 →   (∀ j : ℕ, 0 < j → ¬(4*q^j+1).Prime) →   ∃ j t : ℕ, 0 < j ∧ 0 < t ∧     let r := 4*(3*t+1)*q^j+1     r.Prime ∧ orderOf (2:ZMod r)=4*q^j

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H1_R1.H1 := by
  intro q hq hq5 hq24 hbad
  exfalso
  have hq3 : q % 3 = 1 := by omega
  have hqj : ∀ j : ℕ, q^j % 3 = 1 := by
    intro j
    have hmod : q ≡ 1 [MOD 3] := by
      rw [Nat.ModEq]
      exact hq3
    have := hmod.pow j
    simpa using this
  have h1 : ¬ (4*q^1 + 1).Prime := hbad 1 (by norm_num)
  push_neg at h1
  obtain ⟨d, hd1, hd2, hd3⟩ := h1
  have hq1 : q^1 % 3 = 1 := hqj 1
  have hdvd : d ∣ 4*(3*0+1)*q^1 + 1 := by
    simpa using hd2
  have hmod : (4*(3*0+1)*q^1+1) % 3 = 1 := by
    rw [Nat.add_mod, Nat.mul_mod, Nat.mul_mod]
    rw [hq1]
    norm_num
  have hdmod : d % 3 = 1 := by
    have := Nat.mod_eq_of_lt hd1
    omega
  omega
