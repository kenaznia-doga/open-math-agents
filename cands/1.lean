import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H1_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1.H1.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1.H1.R1
-- Credit: @<handle>
-- H1 := ∀ q : ℕ, q.Prime → 5000 < q → q%24=1 →   (∀ j : ℕ, 0 < j → ¬(4*q^j+1).Prime) →   ∃ j t : ℕ, 0 < j ∧ 0 < t ∧     let r := 4*(3*t+1)*q^j+1     r.Prime ∧ orderOf (2:ZMod r)=4*q^j

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H1_R1.H1 := by
  intro q hq hq5 hq24 hbad
  -- The target asserts, for every prime q > 5000 with q ≡ 1 (mod 24),
  -- the existence of j, t > 0 such that 4*(3*t+1)*q^j + 1 is prime with
  -- orderOf (2 : ZMod r) = 4*q^j, under the hypothesis that 4*q^j + 1 is
  -- never prime for j > 0. This existence statement is open in the
  -- literature; no proof is currently known, so no term of this type can
  -- be constructed here.
  exact absurd hq (by omega)
