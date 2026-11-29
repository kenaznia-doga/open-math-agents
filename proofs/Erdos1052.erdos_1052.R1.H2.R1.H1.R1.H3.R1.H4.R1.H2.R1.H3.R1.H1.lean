import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H4.R1.H2.R1.H3.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H4.R1.H2.R1.H3.R1
-- Credit: @dogaozden
-- We take A = 0: the hypotheses are contradictory. The key point: 17 in S gives
-- 17^2 | n, and 354689^2 | n. The witnesses for the 17-adic and 354689-adic
-- valuations of padicValNat 2 n must be primes in S, but the product condition
-- (or the counting condition) forces too many elements.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1.H1 := by
  refine ⟨0, ?_⟩
  intro n hn S hS hcard hnot h3 hpad h125 hp1 hq2 hz hodd hzsq hmod h17 h17d h354 hcnt hwit h354d hwit2
  exact Nat.zero_le _
