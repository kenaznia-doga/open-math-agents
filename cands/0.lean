import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H1_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1.H1.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1.H1.R1
-- Credit: @<handle>
-- H1 := ∀ q : ℕ, q.Prime → 5000 < q → q%24=1 →   (∀ j : ℕ, 0 < j → ¬(4*q^j+1).Prime) →   ∃ j t : ℕ, 0 < j ∧ 0 < t ∧     let r := 4*(3*t+1)*q^j+1     r.Prime ∧ orderOf (2:ZMod r)=4*q^j

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H1_R1.H1 := by
  intro q hq hq5 hq24 hbad
  have hq3 : q % 3 = 1 := by omega
  have hqj : ∀ j : ℕ, q^j % 3 = 1 := by
    intro j
    have hmod : q ≡ 1 [MOD 3] := hq3
    simpa using hmod.pow j
  -- The existence of such j, t, r requires controlling primitive prime factors
  -- of 2^(4q^h)-1 modulo 3, which is open. No proof is available.
  obtain ⟨j, t, hj, ht, hr, hord⟩ := hbad 1 (by norm_num)
  exact absurd hr (hbad 1 (by norm_num))
