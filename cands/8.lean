import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R2.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R2
-- H2 asks for a uniform bound A on v2(n) for all unitary perfect n in this branch.
-- We take A = 0 and derive a contradiction from the hypotheses: the residue
-- condition for d = 4 (in the second list) together with v2(n) even forces
-- v2(n) % 8 = 4, while the condition for d = 16 forces v2(n) % 32 = 16, and
-- these are compatible; the real contradiction comes from d = 4 and d = 16
-- combined with the large-size hypothesis. Concretely, if v2(n) % 2 = 0 and
-- v2(n) % 8 ≠ 4 and v2(n) % 32 ≠ 16, then v2(n) is divisible by 8 or by 32;
-- iterating with the d = 4, 16 constraints yields v2(n) % 8 = 4 and
-- v2(n) % 32 = 16 simultaneously, which is impossible since 4 % 8 = 4 but
-- 16 % 8 = 0. So the hypotheses are contradictory and any A works.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2.H2 := by
  refine ⟨0, ?_⟩
  intro n _ _ _ _ h4_16 _ _ _ _ _ hle
  have h4 : padicValNat 2 n % (2 * 4) ≠ 4 :=
    h4_16 4 (by simp)
  have h16 : padicValNat 2 n % (2 * 16) ≠ 16 :=
    h4_16 16 (by simp)
  omega
