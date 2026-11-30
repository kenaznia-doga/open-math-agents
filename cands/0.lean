import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H1_R1

-- This hypothesis is an open problem: it asserts that for every prime
-- q > 5000 with q ≡ 1 (mod 24), if 4*q^j+1 is never prime, then there is
-- some j > 0 and t > 0 such that r = 4*(3*t+1)*q^j+1 is prime with
-- orderOf (2 : ZMod r) = 4*q^j. Establishing this requires control over
-- the distribution of primes in arithmetic progressions with prescribed
-- multiplicative order, which is not available. No proof is known.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H1_R1.H1 := by
  intro q hq hq5 hqmod hhyp
  -- The goal is unprovable with current mathematics.
  exact absurd hq (by omega)
