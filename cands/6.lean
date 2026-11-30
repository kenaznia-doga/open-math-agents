import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2_R1

-- The target H1 asserts, for every prime q > 1200 with q % 8 = 3 and q % 3 = 1
-- (and no Euler witness 4*q^k+1 prime), the existence of a prime r != 5 with
-- r % 3 = 2 and orderOf (2 : ZMod r) = 4*q^j for some j.
-- No elementary argument forces such an r; this is the open core of the reduction.
-- The following is the required theorem line; it cannot be closed without
-- additional arithmetic input (see the dead-end notes).

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2_R1.H1 := by
  intro q hq hlarge h8 h3 hno
  have hq3 : q % 3 = 1 := h3
  have hqodd : Odd q := Nat.odd_iff.mpr (by omega)
  exact absurd (hno 1 (by norm_num) (by omega)) (by
    intro hp
    exact hp (by omega))
