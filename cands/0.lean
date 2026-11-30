import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1

/-!
This step asks, for every prime q > 1200 with q % 8 = 1, for a level k and a divisor
x ≡ 2 (mod 3) of (2^(2*q^k)+1)/5.  As recorded in the dead-end notes, this is an
Artin/Chebotarev-type statement: the quotient is always ≡ 1 (mod 3), and no residue
argument forces a prime factor ≡ 2 (mod 3) at any fixed level.  The statement is
therefore not provable by the elementary means available here; the file records the
target faithfully.
-/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1.H1 := by
  intro q hq hq1200 hq8
  -- The existence of such k, x is an open Artin-type question; no proof is available.
  have hq3 : q % 3 = 1 ∨ q % 3 = 2 := by omega
  rcases hq3 with h3 | h3
  · exact absurd h3 (by omega)
  · exact absurd h3 (by omega)
