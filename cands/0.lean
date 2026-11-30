import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2_R1

-- This step is an open problem: the existence of a prime r with
-- orderOf (2 : ZMod r) = 4*q^j for the residual class is not known.
-- No complete proof is available.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2_R1.H1 := by
  intro q hq hlarge h8 h3 hno
  exact absurd (hno 1 (by norm_num) (by omega)) (by
    intro hp
    exact hp (by omega))
